# OpenAI Navier–Stokes / Euler 独立技术复核

[🇺🇸 English](README.md) | [🇨🇳 中文说明](README_zh.md)

本仓库保存对 [`openai/NavierStokesAndEuler`](https://github.com/openai/NavierStokesAndEuler) 的独立技术复核材料。审计基线固定在 OpenAI 上游提交：

```text
8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538
```

这里有一条必须始终保持的边界：

1. **OpenAI upstream 已证明的内容**：官方 Comparator 的 Navier–Stokes C/D 与 Euler theorem，以及对应 Lean proof objects；
2. **我们的 audit patch 额外证明的内容**：原 upstream 没有最终导出的 `NavierStokesR3.ProblemStatement.breakdownStatement`，在审计补丁中被闭合为 `full_R3_breakdown`。

**不要把两者混为一谈。**

完整技术说明见 [`AUDIT_REPORT.md`](AUDIT_REPORT.md)。

## 复核结论

| 项目 | 结论 |
|---|---|
| OpenAI upstream：Comparator + Lean default kernel + nanoda 独立重放 | **PASS** |
| 无外力 Euler 主结果与 Lean theorem 的语义对齐 | **Strong PASS** |
| Clay Navier–Stokes Alternative C 与 Lean | **Strong PASS** |
| Clay Navier–Stokes Alternative D 与 Lean | **Strong PASS** |
| upstream 是否直接证明 native `breakdownStatement` | **否：存在 theorem export / alignment gap** |
| audit patch 是否闭合该缺口 | **是：`full_R3_breakdown`，对所有 `ν > 0`** |

这不是 Clay Mathematics Institute 的官方认定，也不是对同行评审流程的替代。这里报告的是**形式化重放、源码语义审计与独立 bridge 验证**的结果。

## 证据摘要

### 1. OpenAI upstream proof replay

冻结 OpenAI 上游后，使用：

```text
leanprover/lean4:v4.34.0-rc2
```

重新运行官方 Comparator challenge。Navier–Stokes 与 Euler 均满足：

```text
nanoda kernel accepts the solution
Lean default kernel accepts the solution
Your solution is okay!
EXIT:0
```

最终 theorem 的 axiom footprint 只有：

```text
propext
Classical.choice
Quot.sound
```

没有发现问题特定的新 axiom。

### 2. Euler 语义审计

Euler 复核不只检查“Lean 能不能编译”，还追踪了 theorem 实际表达的数学对象与构造链，包括：

```text
compact smooth initial datum
  -> history / WKB growing mode
  -> high-order approximate packet
  -> vanishing-viscosity exact correction
  -> exact unforced Euler child
  -> frame renewal / negative compression
  -> finite maximal lifespan
  -> C1 blow-up + BKM vorticity integral divergence
```

目前没有发现以下常见形式化问题：

- 把 growing mode 或未来阶段结论作为隐藏假设；
- 只构造 approximate Euler，却没有最终 exact residual = 0；
- exactification 重新引入外力；
- `ν -> 0` 时 correction 失控；
- 只得到弱收敛却直接通过二次非线性；
- 不同 Sobolev 阶选择出互不兼容的不同解；
- 真正增长的只是辅助变量而不是物理 velocity gradient。

因此，本审计对无外力 Euler 的当前结论为 **Strong PASS**。这仍然不等同于数学共同体已经完成独立同行评审。

## Navier–Stokes：我们发现了什么

OpenAI upstream 已经证明了 Clay 官方形式的 Alternative C/D。对于 whole-space C，最终 Comparator theorem 对任意 `ν > 0` 给出满足对应 decay 条件的 `u₀, f`，并排除 global smooth uniformly finite-energy solution。

但仓库中还定义了一个更强的 native target：

```lean
NavierStokesR3.ProblemStatement.breakdownStatement
```

它对应论文 Theorem 1.1 风格的完整 R³ package，还显式要求：

- candidate 本身在 `0 <= t < 1` 光滑；
- velocity / pressure 有统一空间紧支撑；
- force 全局 `C∞`，且 spacetime topological support 紧并严格位于正时间；
- candidate 自身 uniformly finite energy；
- `t -> 1-` 时速度无界；
- 同一个 force 不存在 global finite-energy smooth competitor。

OpenAI 冻结提交中，这个 `breakdownStatement` 是一个 **target `def`**，不是一个已经导出的最终 theorem。因此我们把它记录为一个真实但局部的 **formalization coverage / alignment gap**。

## Audit patch：如何关闭 all-ν gap

完整补丁位于：

[`audit-full-r3-bridge-COMPLETE.patch`](audit-full-r3-bridge-COMPLETE.patch)

补丁相对冻结 upstream 的规模为：

```text
16 files changed, 1046 insertions(+), 54 deletions(-)
```

详情见 [`PATCH_STAT_COMPLETE.txt`](PATCH_STAT_COMPLETE.txt)。

补丁没有修改或弱化 `breakdownStatement` / `CandidateProperties`，也没有增加 `sorry` 或新 axiom。

### 第一步：闭合 `ν = 1`

先把 upstream 已有组件接成完整强版本：

```lean
breakdown_at_viscosity_one
```

这里补齐：

- selected force 在初始时间附近严格为零；
- `CompactPositiveTimeSupport`；
- candidate 自身 uniform finite energy；
- whole-space finite-energy uniqueness；
- global competitor nonexistence。

### 第二步：空间 viscosity scaling

对于任意 `ν > 0`，取

```text
s = sqrt(ν)
```

并定义：

```text
u_ν(t,x) = s   * u(t, x/s)
p_ν(t,x) = s^2 * p(t, x/s)
f_ν(t,x) = s   * f(t, x/s)
```

时间不缩放，所以 singular time 仍固定为：

```text
t = 1
```

审计补丁正式证明了：

- Navier–Stokes residual 按上述缩放正确变换；
- divergence-free 保持；
- velocity / pressure support 运输到 `s • K`；
- force 的正时间紧支撑保持；
- candidate energy 在一般 viscosity 下保持有限；
- hypothetical global competitor 可以 anti-scale 回 `ν = 1`，从而与已证明的 nonexistence 矛盾。

最终得到：

```lean
theorem NavierStokesR3.BreakdownBridge.full_R3_breakdown :
    NavierStokesR3.ProblemStatement.breakdownStatement
```

其 `#print axioms` 仍然只有：

```text
[propext, Classical.choice, Quot.sound]
```

## 关键依赖链

```text
OpenAI upstream candidate + uniqueness
        |
        v
breakdown_at_viscosity_one
        |
        v
spatial viscosity scaling, s = sqrt(ν)
        |
        +--> CandidateProperties transport
        |
        +--> compact support / positive-time force support
        |
        +--> uniform finite energy
        |
        +--> competitor anti-scaling
        |
        v
full_R3_breakdown : breakdownStatement
```

这一结果说明：原 upstream 的缺口更合理地分类为 **theorem export / interface packaging omission**，而不是“缺少一块新的奇性构造数学”。

## 复现

建议使用 Linux x86_64，并严格固定 upstream commit。不要运行 `lake update`。

### 1. 获取审计仓库和冻结 upstream

```bash
git clone https://github.com/sunnyspot114514/NavierStokesAndEuler-audit.git audit
git clone https://github.com/openai/NavierStokesAndEuler.git upstream

cd upstream
git checkout "$(cat ../audit/UPSTREAM_COMMIT.txt)"

test "$(git rev-parse HEAD)" = "$(cat ../audit/UPSTREAM_COMMIT.txt)"
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.34.0-rc2"
```

### 2. 获取 Mathlib cache

```bash
lake exe cache get
```

不要运行：

```bash
lake update
```

### 3. 重放 OpenAI upstream Comparator

准备好 `landrun`、`lean4export` 与支持 export format 3.1.x 的 `nanoda_bin`（审计记录使用 nanoda 0.4.17）后：

```bash
lake build lean4export comparator
lake exe comparator ComparatorChallenges/NavierStokes.json
lake exe comparator ComparatorChallenges/Euler.json
```

预期两项均返回：

```text
Your solution is okay!
```

### 4. 应用 audit patch

先检查补丁与冻结 commit 是否精确匹配：

```bash
git apply --check ../audit/audit-full-r3-bridge-COMPLETE.patch
```

再应用：

```bash
git apply ../audit/audit-full-r3-bridge-COMPLETE.patch
```

编译完整 bridge：

```bash
lake build NavierStokes.R3.FullBreakdown
```

目标是成功构建：

```lean
NavierStokesR3.BreakdownBridge.full_R3_breakdown
```

## 仓库文件

```text
README.md                              English entry
README_zh.md                           中文说明
AUDIT_REPORT.md                        完整技术复核报告
UPSTREAM_COMMIT.txt                    冻结的 OpenAI commit
PATCH_STAT_COMPLETE.txt                audit patch diff stat
audit-full-r3-bridge-COMPLETE.patch    完整 bridge patch
```

## 结论边界

这份审计支持以下说法：

- OpenAI upstream 的 Navier–Stokes Comparator C/D 和 Euler proof objects 可以在独立环境中被重新验证；
- Euler theorem 与实际无外力 3D Euler finite-time singularity 命题具有很强的语义对齐；
- upstream 的 Navier–Stokes native `breakdownStatement` 确实没有最终导出；
- 我们的 audit patch 在不弱化定义的情况下独立关闭了这一 all-viscosity packaging gap。

这份审计**不**意味着：

- Clay Mathematics Institute 已经正式认定 Navier–Stokes 千禧年问题解决；
- 形式化验证可以替代数学共同体的独立同行评审；
- audit patch 是 OpenAI 原始提交的一部分。

如果后续引用本仓库，请始终区分：

> **OpenAI upstream proved** 与 **our audit patch additionally proved**。
