# 仓库合集布局与顶层配置总结

生成时间：2027-01-01 · 路径：`/home/user/navier-stokes-repos/`

## 1. 合集总览

- **51 个仓库**，按 `owner/repo` 组织，共 **9454 个文件 / 555 MB**
- 其中 3 个保留 `.git`（官方 + 两个无外力结果仓库），其余为源码快照
- 顶层辅助文件：`MANIFEST.md`（清单）、`repos.txt`、`_meta.jsonl`、`_uniq.jsonl`、`clone_status.txt`、`clone_errors.log`

分类（按用途）：
- **官方 / 原始结果**：`openai/NavierStokesAndEuler`、`tristanbuckmaster/navier-stokes`、`mcoiculescu/EulerBlowupPublic`
- **独立审计 / 复算**：`francescoantoniodeluca/navier-stokes-formal-audit`、`xaviercallens/OpenAI-NSE-Epistemic-Audit`、`rayman813/navierstokes-lean-independent-rebuild`、`swarm-ai-research/navier-stokes-lean-check`、`sunnyspot114514/NavierStokesAndEuler-audit`、`dominicgravel10-png/navier-stokes-audit`、`bp-purana52127/openai-navier-stokes-critique` 等
- **复述 / 简化证明**：Lei-Ren 相关仓库（论文已下载）、`apullin/navier-stokes-euler-compact`、`cadamcat/navier-stokes-breakdown-lean4`
- **讲解 / 可视化**：`pmocz/euler-blowup-viz`、`vikramlingam/Navier-Stokes`、`arjun-krishna1/mts-navier-stokes`、`az9713/openai-navier-stokes-results`、`neoskyz/navier-stokes-exposition`、`slitvinov/ns`、`KokunoYumeto/*`
- **其他形式化**：`hol-light-family/Navier_Stokes`（HOL Light）

## 2. 官方仓库 `openai/NavierStokesAndEuler` 顶层配置

**项目元数据**
- `name = "NavierStokesAndEuler"`，版本 `0.1.0`
- Lean 工具链：`leanprover/lean4:v4.34.0-rc2`
- 依赖：`mathlib`（`leanprover-community/mathlib4` @ `v4.34.0-rc2`）、`Comparator`（`leanprover/comparator` @ `v4.34.0-rc2`）
- 许可证：Apache-2.0（`LICENSE`）

**三个 library（`lakefile.toml` 的 `defaultTargets`）**
| lib | 内容 |
|-----|------|
| `NavierStokes` | Navier–Stokes 形式化（`NavierStokes/` 下 **708** 个 `.lean`） |
| `Euler` | 无外力 Euler 形式化（`Euler/` 下 **1839** 个 `.lean`，`autoImplicit=false`、`warningAsError=true`） |
| `ComparatorChallenges` | 独立校验用的“挑战”语句与配置 |

**顶层入口文件**：`NavierStokes.lean`、`Euler.lean`、`README.md`、`formalization.yaml`、`lake-manifest.json`、`lakefile.toml`、`lean-toolchain`

**`ComparatorChallenges/`**
- `NavierStokes.lean` + `NavierStokes.json`
- `Euler.lean` + `Euler.json`
- `README.md`（独立证明校验说明）

**`formalization.yaml`（v0.4）要点**
- 形式化对象：OpenAI 的 Navier–Stokes（有外力，任意正粘度，ℝ³ 与环面）与 Euler（无外力）论文
- 声明 **4 个主结果**，均 `sorry_count = 0`，公理仅 `propext`、`Classical.choice`、`Quot.sound`：
  1. `NavierStokes.Comparator.navier_stokes_breakdown_R3`（Clay C）
  2. `NavierStokes.Comparator.navier_stokes_breakdown_periodic`（Clay D）
  3. `Euler.euler_breakdown_R3`（无外力 Euler，ℝ³）
  4. `Euler.exists_compact_smooth_euler_singularity`（紧支光滑初值 + 有限寿命 + C¹ 无界 + BKM 积分发散）
- 依赖：DeepMind `Formal-Conjectures` 的 Navier–Stokes 陈述（作为 (C)/(D) 的独立参照）
- 自动化：`agent` 方法，模型 `GPT-6 Astra`，框架 `Codex`
- 评审状态：`self-assessed`

## 3. 两个无外力竞争仓库

- `tristanbuckmaster/navier-stokes`：`paper/`（79 页论文）+ `lean/`（`Breakdown/`、`Solution.lean`、多个 `ComparatorChallenges` 配置）+ `certificate/`（数值证书说明）
- `mcoiculescu/EulerBlowupPublic`：`manuscript/`（Euler 论文）、`formalization/`（Lean + `blueprint.md` + `paper-coverage.md`）、`frozen-manuscript/`（含 `main.tex`）

## 4. 论文库

见 `/home/user/navier-stokes-papers/PAPERS.md`（19 份 PDF + `openai/math` 的 `CONTENTS.md`/`history.md`/family 388 Lean 文档）。
