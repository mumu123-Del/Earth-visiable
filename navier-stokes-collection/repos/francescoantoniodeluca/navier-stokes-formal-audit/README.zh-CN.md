[English](README.md) · [Français](README.fr.md) · [Italiano](README.it.md) · [中文](README.zh-CN.md) · [العربية](README.ar.md) · [Русский](README.ru.md) · [Deutsch](README.de.md) · [Español](README.es.md) · [한국어](README.ko.md) · [日本語](README.ja.md) · [Português](README.pt.md)


<p align="center">
  <a href="https://openai.com/index/navier-stokes-solution/">
    <img src="https://images.ctfassets.net/kftzwdyauwt9/75EbpsuBOy5LbUgCppWXD1/88da8c19dcf76d6f4f8fd7485dcb6346/navier-stokes-light-master.png?w=1920&q=80&fm=webp" alt="OpenAI Navier–Stokes vortex visualization" width="920">
  </a>
</p>

<p align="center"><em>OpenAI 在 Navier–Stokes 公告中展示的涡旋机制可视化。 <a href="https://openai.com/index/navier-stokes-solution/">OpenAI source</a>.</em></p>

# 非程序员指南：如何验证 OpenAI 的 Navier–Stokes 形式化结果

> **你不需要会编程，也不需要懂 Lean 或高等流体力学，就可以理解这里到底在验证什么。** 本页从最基础的问题开始，然后提供三种验证路径：5 分钟查看证据、约 30 分钟让机器重新检查关键链条，以及完整复现。

## 已审计的上游证明

- 官方仓库：[`openai/NavierStokesAndEuler`](https://github.com/openai/NavierStokesAndEuler)
- 审计的精确 commit：[`8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538`](https://github.com/openai/NavierStokesAndEuler/commit/8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538)
- OpenAI 官方页面：[On the Navier–Stokes Millennium Prize Problem](https://openai.com/index/navier-stokes-solution/)

本仓库是对上述精确 commit 中 OpenAI 形式化证明的独立审计，并非 OpenAI 官方仓库。


## 🔎 快速验证结果

如果你只想先检查最关键的证据，请从这些文件开始：

| | File |
|---|---|
| **最终对抗性审计** | [`FINAL_RED_TEAM_AUDIT.md`](FINAL_RED_TEAM_AUDIT.md) |
| **完整技术审计** | [`NAVIER_STOKES_AUDIT.md`](NAVIER_STOKES_AUDIT.md) |
| **Clay ↔ Comparator 逐条款比较** | [`semantic-gap-audit/CLAUSE_COMPARISON.md`](semantic-gap-audit/CLAUSE_COMPARISON.md) |
| **独立 Clay 规范** | [`semantic-gap-audit/ClaySpec.lean`](semantic-gap-audit/ClaySpec.lean) |
| **独立语义桥接** | [`semantic-gap-audit/Gap.lean`](semantic-gap-audit/Gap.lean) |
| **OpenAI → Clay 端到端组合** | [`semantic-gap-audit/Adapter.lean`](semantic-gap-audit/Adapter.lean) |
| **Comparator + nanoda + Lean 内核日志** | [`audit-artifacts/logs/comparator-systemd.log`](audit-artifacts/logs/comparator-systemd.log) |
| **全仓库构建退出码** | [`audit-artifacts/logs/lake-build-global.exit`](audit-artifacts/logs/lake-build-global.exit) |


## 从零开始：Navier–Stokes 问题到底是什么？

Navier–Stokes 方程是一组描述流体运动的数学方程。非常粗略地说，它们描述流体的速度、压力等量如何随时间变化。

著名的难题并不是“把方程写出来”。真正的问题是：在三维空间中，足够光滑的初始数据是否总会产生一个在所有未来时间都保持光滑的解，还是可能出现真正的奇点，也就是光滑解发生 breakdown。

这是 Clay Mathematics Institute 的**千禧年难题**之一。Charles Fefferman 的官方问题说明给出了若干可接受的结论形式。本审计所检查的 OpenAI 形式化工作针对其中两个 **breakdown** 方案，传统上标记为 **(C)** 和 **(D)**：

- **(C)** 针对整个 `ℝ³` 空间，并要求考虑能量一致有界的一类解；
- **(D)** 针对周期情形，即三维环面 `ℝ³/ℤ³`。

因此，这里的“解决问题”并不是算出某一次流体模拟，而是证明一个一般性的数学命题：存在符合条件的光滑数据，使得所要求的全局光滑解不存在。

## OpenAI 发布了什么？

OpenAI 发布了一套规模很大的数学构造，并在 Lean 证明助手中进行了形式化。整个开发的末端有两个 theorem，意图建立 Clay 的 (C) 和 (D) 方案。

普通数学论文主要依靠人类专家逐步阅读论证。**形式化证明**增加了另一层：每一步逻辑都写成足够精确的语言，让一个很小的检查器能够逐项验证。

这个检查器就是 **Lean kernel（内核）**。

```text
普通数学论文
    人类专家检查论证

Lean 形式化证明
    数学家写出证明
          ↓
    Lean 构造精确的证明对象
          ↓
    kernel 检查每一个逻辑依赖
```

如果缺少必要步骤，最终 theorem 就无法构造出来——除非开发者明确加入假设，或使用 `sorry` 这样的占位符。因此，本审计并不只看 `lake build` 是否成功，还检查最终 theorem 实际依赖的公理，以及故意保留的 `sorry` 到底位于哪里。

## Lean 真正能保证什么？

假设 Lean 接受了一个形式命题 `X` 的证明。那么在信任小型 kernel 和明确报告的公理的前提下，我们可以非常有把握地说：这个证明对象确实证明了 **X**。

但还有另一个完全不同的问题：

> **X 真的是 Clay 官方 PDF 中数学陈述的正确形式化翻译吗？**

证明助手无法仅靠阅读自然语言数学文本自行判断这一点。因此，本审计把问题拆成三层：

```text
A. OpenAI 是否真的构造了一个被 kernel 接受的证明？
B. OpenAI 证明的 theorem 是否恰好是 Comparator Challenge 要求的 theorem？
C. Comparator theorem 是否真的蕴含一份独立编写的 Clay 形式化陈述？
```

## 用普通语言看完整链条

```text
1. OpenAI 的数学构造
              ↓
2. 最终 Lean theorem
              ↓
3. Comparator 检查要求的 theorem 是否完全一致
              ↓
4. Lean kernel + 独立 nanoda 检查器接受证明
              ↓
5. 独立 Gap.lean 证明 Comparator → ClaySpec
              ↓
6. Adapter.lean 把一切组合成 ClayOptionC 和 ClayOptionD
```

最后一个文件中存在真正的 Lean theorem：

```lean
SemanticGapAdapter.openAI_to_ClayOptionC : ClaySpec.ClayOptionC
SemanticGapAdapter.openAI_to_ClayOptionD : ClaySpec.ClayOptionD
```

因此，当 `Adapter.lean` 被接受时，Lean 检查的是**整条形式化因果链的组合**。如果前面的 theorem 类型错误、语义桥方向错误或缺少必要前提，最终证明项就无法通过类型检查。

## 为什么必须有独立的 `ClaySpec.lean`？

如果让 OpenAI 自己的证明代码来定义“Clay 问题究竟是什么意思”，就会产生循环论证。因此，本审计单独编写了约 228 行的 `ClaySpec.lean`，它依据 Fefferman/Clay 官方陈述，只导入 Mathlib。

随后，`Gap.lean` 必须正式证明 Comparator 的表述足以推出这份独立的 Clay 表述。这里会真正检查各种看似只是记号差异的问题：坐标导数与 Fréchet 导数、散度、对流项、Laplacian、压力梯度、衰减条件、周期性以及能量条件。

## 什么仍然必须由人来判断？

有一条边界无法完全交给机器：

```text
Fefferman 官方 PDF
          ↓
     ClaySpec.lean
```

kernel 可以检查**形式陈述写好之后**的一切，却无法自己判断某个人是否把 PDF 中的一句话翻译错了。因此，本审计故意把这部分保持得很小，并明确记录解释选择。

## “PASS” 表示什么？又不表示什么？

这里的 **PASS** 表示：在固定版本下，OpenAI 证明链可以构建；Comparator 接受提交的 theorem；Lean kernel 与 nanoda 都接受证明；独立 Comparator→Clay 桥可以编译；最终 OpenAI→`ClayOptionC` / `ClayOptionD` theorem 仅依赖所报告的允许公理。

它**不表示** Clay Mathematics Institute 已经正式接受该结果、完成自己的审查或授予千禧年奖项。

对不懂编程的读者来说，最重要的一句话是：**机器检查的形式化链条可以独立复现；从原始数学文字到 `ClaySpec.lean` 的翻译仍然是一小块需要人类数学家独立审查的边界。**

## 到底验证什么？

```text
OpenAI 数学构造
            ↓
       Lean 定理
            ↓
     ComparatorSolution
            ↓
 官方 Comparator + Lean kernel + nanoda
            ↓
    精确 Comparator 命题
            ↓
      独立 Gap.lean
            ↓
    独立 ClaySpec.lean
            ↓
      Clay 选项 (C) 与 (D)
```

核心思想是把两个问题分开：**证明本身是否正确？**以及**被证明的形式化命题是否真的对应 Clay 的数学命题？**

Lean 的 kernel 可以保证一个 proof term 的确证明了它的精确形式化类型。但它本身无法判断这个类型是否正确翻译了 PDF 中的数学文字。因此，本审计加入了独立编写的 `ClaySpec.lean`，以及一个很小的形式化桥梁 `Gap.lean`。


## 第二次审计专门尝试推翻 PASS

第一次审计之后，又进行了一次明确以“寻找 PASS 可能错误的原因”为目标的**对抗性 red-team 审计**。

这次检查确实发现了工具文档/来源记录方面的问题，并已修正。随后使用明确标识的工具重新进行了关键验证：**nanoda 接受了解答，Lean 内核接受了解答，Comparator 成功结束，最终 red-team 结论仍为 `PASS`**。

完整细节、剩余信任边界和来源说明记录在 [`FINAL_RED_TEAM_AUDIT.md`](FINAL_RED_TEAM_AUDIT.md) 中。

## 选择你的验证级别

### 5 分钟 — 检查已经记录的证据

这是**快速证据检查**，不是完整重新运行。

1. 打开 `NAVIER_STOKES_AUDIT.md`。
2. 检查 Comparator 日志：

```bash
grep -E "nanoda kernel accepts|Lean default kernel accepts|Your solution is okay|Finished with result" \
  audit-artifacts/logs/comparator-systemd.log
cat audit-artifacts/logs/lake-build-global.exit
```

应当看到以下关键内容：

```text
Build completed successfully (9342 jobs).
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running Lean default kernel on solution.
Lean default kernel accepts the solution
Your solution is okay!
Finished with result: success
Main processes terminated with: code=exited/status=0
```

整个仓库的构建也以以下结果结束：

```text
Build completed successfully (11251 jobs).
exit code: 0
```

### 30 分钟 — 重新编译独立语义链

把精确的 OpenAI commit 克隆到本审计仓库旁边，然后编译三个较小的审计文件：

```bash
git clone https://github.com/openai/NavierStokesAndEuler.git audit-openai
git -C audit-openai checkout 8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538
(cd audit-openai && lake exe cache get)

(cd audit-openai && lake env /bin/bash --noprofile --norc -c '
  set -e
  cd ../semantic-gap-audit
  export LEAN_PATH=.:${LEAN_PATH:-}
  lean -o ClaySpec.olean ClaySpec.lean
  lean -o Gap.olean Gap.lean
  lean -o Adapter.olean Adapter.lean
')
```

如果这些命令成功，你自己的 Lean kernel 就重新检查了独立 Clay 规范、Comparator→Clay 桥梁以及最终的 OpenAI→Clay 组合。

### 完整验证 — 复现整条链

若要最大程度独立：克隆固定 OpenAI commit，取得固定 Mathlib cache，运行完整 `lake build`，使用 `ComparatorChallenges/NavierStokes.json` 运行官方 Comparator，用 nanoda 和 Lean kernel 验证导出的证明，最后编译 `ClaySpec.lean`、`Gap.lean` 和 `Adapter.lean`。

记录下来的证据和 provenance 位于 `NAVIER_STOKES_AUDIT.md` 与 `audit-artifacts/logs/`。

## 为什么 Lean 能提供强保证？

Lean 不会因为一个证明“看起来合理”就接受它。一个很小的可信程序——**kernel**——会把证明对象与 theorem 的精确形式类型逐项核对。

但有一个重要注意点：Lean 可以编译含有 `sorry` 的文件。因此，**仅仅看到“`lake build` 成功”还不够**。

本审计还检查：`#print axioms` 的结果、所有 `sorry` 的来源、`ComparatorSolution` 是否真的从 OpenAI 构造中推出目标 theorem、官方 Comparator 是否接受，以及 nanoda 是否独立接受导出的证明。

最终 theorem 报告的公理依赖恰好是：

```text
[propext, Classical.choice, Quot.sound]
```

## 为什么 Comparator 很重要？

Comparator 把 **Challenge** 与 **Solution** 分离。固定配置只选择两个 Navier–Stokes theorem，使用 `NavierStokes.ComparatorSolution`，启用 nanoda，并只允许上面的三个公理。这样可以防止 solution 悄悄更改它应该证明的命题。

## 为什么还要 nanoda？

同一个导出证明由两个实现检查：

```text
proof export ──→ Lean kernel ──→ accepted
            └──→ nanoda      ──→ accepted
```

这不能让 bug 变成绝对不可能，但减少了对单一 checker 实现的依赖。

## 最关键的问题：Comparator theorem 真的是 Clay theorem 吗？

`semantic-gap-audit/ClaySpec.lean` 根据官方 Fefferman/Clay 文本独立编写，只导入 Mathlib，不导入 OpenAI 的证明。

`semantic-gap-audit/Gap.lean` 只直接导入：

```lean
import ClaySpec
import NavierStokes.ComparatorDefinitions
```

并形式化证明两种表述之间的非字面对应关系：坐标导数与 Fréchet 导数、散度、对流项、拉普拉斯算子、压力梯度、时间导数、衰减、周期性以及能量条件。

对于**不存在性**命题，方向尤其重要：

```text
Comparator 可接受的数据  →  Clay 可接受的数据
Clay 解                    →  Comparator 解
```

最终桥梁 theorem 是：

```lean
SemanticGap.ComparatorOptionC_to_ClayOptionC :
  ComparatorOptionC → ClayOptionC

SemanticGap.ComparatorOptionD_to_ClayOptionD :
  ComparatorOptionD → ClayOptionD

SemanticGapAdapter.openAI_to_ClayOptionC : ClaySpec.ClayOptionC
SemanticGapAdapter.openAI_to_ClayOptionD : ClaySpec.ClayOptionD
```

## 哪一部分仍需要人类判断？

仍然存在一个无法完全消除的边界：

```text
Fefferman 的数学文本  →  ClaySpec.lean
```

本审计有意把这个人工审查面压缩得很小：`ClaySpec.lean` 只有 228 行。主要解释选择记录在 `semantic-gap-audit/CLAUSE_COMPARISON.md` 中。

## PASS 到底表示什么？

技术上的 PASS 表示：在固定的 OpenAI commit 上，被 Lean、官方 Comparator 和 nanoda 接受的 theorem，能够推出一个独立编写的、对应 Fefferman/Clay 相关陈述的 Lean 规范中的 (C) 和 (D)，前提是接受文档中明确列出的人类解释边界。

它**不**表示 Clay Mathematics Institute 已正式接受该结果或已经授予 Millennium Prize。

## 非 Lean 用户建议先看这些文件

1. `NAVIER_STOKES_AUDIT.md`
2. `semantic-gap-audit/CLAUSE_COMPARISON.md`
3. `semantic-gap-audit/ClaySpec.lean`
4. `semantic-gap-audit/Gap.lean`
5. `audit-artifacts/logs/comparator-systemd.log`

## 固定 baseline

```text
OpenAI commit: 8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538
Lean:          v4.34.0-rc2
Lean commit:   6a10ac8c22beadecabdbb0919c2b50214762f91d
Mathlib:       85e3a25e006c35636f0e53b0e9296caca2685bc0
Comparator:    19e111e2141cf333c7daff0f64c5f24acc91dd2e
```

---

## 初学者词汇表

- **Theorem / 定理** — 数学命题及其证明。
- **Lean** — 形式化证明助手。
- **Kernel / 内核** — Lean 中负责最终证明检查的小型可信模块。
- **Build / 编译** — 让 Lean 处理并检查形式文件；含有 `sorry` 的文件也可能构建成功，因此还要检查公理依赖。
- **`sorry`** — 明确表示“这里的证明尚缺失”的占位符。
- **Axiom / 公理** — 在当前开发中直接允许使用而不再证明的假设。
- **Comparator** — 检查 Challenge、Solution 以及允许公理的外部系统。
- **nanoda** — 独立重新检查导出 Lean 证明的第二个检查器。
- **Commit** — Git 仓库的精确快照。
- **SHA-256** — 文件的数字指纹。
- **`ClaySpec.lean`** — 本审计独立编写的 Clay/Fefferman 形式化陈述。
- **`Gap.lean`** — 形式证明 Comparator → 独立 ClaySpec。
- **`Adapter.lean`** — 将 OpenAI theorem 与独立语义桥组合起来的最终文件。

## 许可与引用

专为本审计创作的原创 Lean/源代码采用
[Apache License 2.0](LICENSES/Apache-2.0.txt)。本审计原创的报告、文档和
翻译采用 [Creative Commons Attribution 4.0 International](LICENSES/CC-BY-4.0.txt)
（CC BY 4.0）。

在适用许可下，允许重复使用、修改、再分发及商业使用，但必须署名。
如果学术或技术工作使用、讨论、改编本审计、其形式化内容或验证结果，
或实质性地依赖它们，请按 [CITATION.cff](CITATION.cff) 引用本仓库。
引用本审计不能替代对 OpenAI 上游工作或其他第三方来源的适当引用或署名。

> Francesco Antonio De Luca (2026). “Independent Verification of OpenAI's
> Navier–Stokes Formal Proof.” Version 1.0.1. GitHub repository.
> <https://github.com/francescoantoniodeluca/navier-stokes-formal-audit>

第三方材料保留其原有版权与许可条款。详见
[THIRD_PARTY.md](THIRD_PARTY.md) 和 [LICENSE.md](LICENSE.md)。
