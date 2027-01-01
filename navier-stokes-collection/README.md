# Navier–Stokes 资料合集（2026-09 ~ 2027-01）

## 目录内容

| 路径 | 内容 | 规模 |
|------|------|------|
| `navier-stokes-repos/` | 53 个相关 GitHub 仓库（`owner/repo` 结构） | 555 MB / 9454 文件 |
| `navier-stokes-repos/MANIFEST.md` | 仓库清单：链接、⭐、语言、说明；含「已移除」列表 | 小 |
| `navier-stokes-papers/` | 19 份论文/预印本 PDF（含 **三维 Euler 方程专题**）+ 3 份 OpenAI `math` 仓库文档 | 约 30 MB |
| `navier-stokes-papers/PAPERS.md` | 论文清单：作者、日期、来源、本地文件名 | 小 |

## 🆕 最新消息（2026-12-31）

OpenAI 在跨年夜往 `openai/math` 仓库发布了 45 份新手稿，其中包含五篇系列
**《Robust blowup in unforced 3D Navier–Stokes》(family 388)** —— 对「无外力」Navier–Stokes
爆破的正面构造（Paper IV 为核心，声称在 ℝ³ 上、任意正粘度下稳定有限时间爆破）。
五篇 PDF 已下载到 `navier-stokes-papers/`，详见 `PAPERS.md`。

## 为什么之前看不到仓库

工作区快照有 **约 1 GB / 1 万文件** 的软上限；原先 60 个仓库为 1.5 GB / 3.2 万文件，超限被截断。
现已精简到 **555 MB / 9454 文件**，文件面板应能正常显示。

- 保留：官方 `openai/NavierStokesAndEuler`、两个无外力结果仓库（`tristanbuckmaster/navier-stokes`、
  `mcoiculescu/EulerBlowupPublic`）、主要审计/可视化/讲解类仓库。
- 移除（体量过大，可随时按链接重新克隆）：`mathlib-initiative/navier-stokes-companion`、
  `criguex/scientific-qa-evidence`、`hol-light/Navier_Stokes-doc`、`cadamcat/navier-stokes-exposition`、
  `Serenabloom/NavierStokesAndEuler`、`StreLiao125/NavierStokesAndEuler`、`banr1/tailored-NavierStokesAndEuler`、
  `emg1108/NavierStokesAndEuler`、`teddytennant/ns-euler`。
- 为控制文件数，除上述 3 个重点仓库外，其余仓库的 `.git` 目录已去掉（源码完整保留）。

## 核心仓库速览

- **官方（2026-09-08）**：`openai/NavierStokesAndEuler` — Lean 4 形式化（有外力，Clay C/D）
- **无外力竞争结果（2026-11-20）**：`tristanbuckmaster/navier-stokes`、`mcoiculescu/EulerBlowupPublic`
- **独立审计**：`francescoantoniodeluca/navier-stokes-formal-audit`、`xaviercallens/OpenAI-NSE-Epistemic-Audit`
- **HOL Light 版**：`hol-light-family/Navier_Stokes`
- **最新 OpenAI 无外力系列**：见 `navier-stokes-papers/`（仓库 `openai/math` family 388）

详见 `navier-stokes-repos/MANIFEST.md`。
