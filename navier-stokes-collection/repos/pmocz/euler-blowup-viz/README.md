# Finite-time blowup for the 3D Euler equation

Philip Mocz + Claude (2026)

Reading, visualizing and simulating the construction in [`euler.pdf`](euler.pdf)
(*Finite time blowup for the Euler equation*, OpenAI, 45 pp.).

**Theorem 1.1.** There is a `u₀ ∈ C^∞_{c,σ}(ℝ³)` — smooth, compactly supported,
divergence-free, on the whole space with **no boundary** — whose Euler solution
has `0 < T(u₀) < ∞`, with

```
limsup_{t↑T} ‖∇u(t)‖_∞ = ∞        and        ∫₀^T ‖curl u(t)‖_∞ dt = ∞.
```

This closes the gap between the two prior families of results: whole-space
constructions that start below smooth regularity (Elgindi; Córdoba–Martínez-Zoroa–Zheng;
Chen–Shkoller), and the smooth-data construction of Chen–Hou, which needs a
physical boundary.

---

## TL;DR

* The mechanism is **short-wave (WKB) instability, iterated**. A localized
  high-frequency packet on a smooth background has *tiny velocity* but *large
  gradient*; the gradient it creates is the background shear for the next
  packet, amplified harder on a shorter interval.
* Geometrically the packet is a **stack of vortex sheets** that the parent shear
  **pivots** through 90°, **crowds together**, and **exponentially accelerates**.
* The whole thing **cannot be simulated directly** — not "expensively", but
  by a margin of `10^(4×10⁶)` in resolution. What *can* be simulated is the
  mechanism, which is what this repo does.
* The blowup rate is **`‖∇u‖ ~ (T−t)^−2`**, one power past the BKM-critical
  `(T−t)^−1`. So there is **no self-similar profile** to look for — the opposite
  of what DNS-based blowup searches target.

Everything below is computed, not sketched. Numbers quoted are from the scripts
in [`sim/`](sim/), all of which run clean.

---

## 1. The mechanism

A localized packet riding on a smooth background flow obeys the
Lifschitz–Hameiri / Friedlander–Vishik equations, along a particle trajectory
(paper eq. 2.3, 4.1):

```
ṁ = −Mᵀm                                  phase normal ("ray")
v̇ = −Mv + 2m (m·Mv)/|m|²,   m·v = 0       transverse velocity
M = ∇u  along the trajectory
```

The physical velocity increment and its gradient are (eq. 2.4, 3.13):

```
w_lead     = (ℓα/k) χ₁(y) v(t,y) f_δ(k m₀·y)
∇w_lead    = α χ₁ (v ⊗ m) f'_δ(θ) + O(k^{−1/4})
```

The prefactor `ℓ/k` makes the **velocity** small; differentiating the phase
returns a factor `k`, so the **gradient** is `O(α)`. That gradient contains a
rank-one shear `h q pᵀ` — the amplifier for the next packet.

![the real fields](sim/fig_flow.png)

***The actual fields, computed from the paper's formulas.*** **(a)** the base
datum `u_B,0 = curl(−⅓ χ_B(a) a×L_B a)` of eq. (5.1): a **localized simple
shear**, exactly `L_B a` inside `r=1`, identically zero outside `r=2`, with
recirculation supplied by the cutoff. **(b)** its vorticity: uniform `(β,0,−1)`
in the core — a shear layer — plus a ring from the cutoff. **(c)** the profile
`f_δ` of eq. (3.4) at three `δ`: a spike of height `1/δ` over a floor that stays
at `−0.16` **independent of δ**. That asymmetry is what makes the leading
pressure-Hessian increment negative semidefinite where it is large while its
positive part stays summable. **(d)** the punchline: at `k=60`,
`max|w_q| = 0.0082` but `max|∂ₙw_q| = 6.67` — **ratio 813**, growing linearly
in `k`.

### One stage, in scaled variables

With `a = B_pq(t₀) ≈ 1`, `β = B_nq(t₀)/a`, `ε = √(a/h*)`, `τ = a(t−t₀)/ε`,
`x = √β τ`, and `β x_prev² ≈ 1`, substituting `m/s₀ = (P, εQ, N)` and
`v = (εU, V, εW)` in the moving frame (eq. 4.16) turns the huge shear into an
`O(1)` coefficient — that is exactly what `h ε² = a` buys. The leading system
(eq. 4.17, 4.20) collapses to a single scalar equation (eq. 4.21):

```
((1+P₀²) V′)′ = 2(1 − βP₀) V        ⟺        ((1+x⁴) V_x)_x = (2/β − 2x²) V
```

**This is the whole engine.** For `x < 1` the coefficient is the huge `2/β`, so
`V` grows like `exp(√(2/β)·x)`, giving the paper's `V(x=1) ≥ exp(b₀·x_prev)`
(eq. 4.22). For `x > 1` the `(1+x⁴)` factor shuts growth off: `V` saturates and
`|m|` grows only algebraically. **The gain per stage is exponential in the
previous stage's target**, and `x_j = j² x_{j−1}`, so gains compound factorially.

![the amplification mechanism](sim/fig_amplification.png)

***The mechanism in the `(p,n)` plane.*** The parent shear rotates the crest
normal `m` from `n` to `p`, compresses the crests (`|m| = √(1+x⁴)`), and
amplifies `|v|` exponentially. Colour is normalized per panel; the true
amplitude spans `e^{b·x_prev}`.

![animation](sim/anim_amplification.gif)

---

## 2. The 3D picture: a stack of vortex sheets

This is the part worth looking at, and the geometry only becomes obvious in 3D.

Since `∇w_lead = α χ₁ (v ⊗ m) f'_δ(θ)` is **rank one** and `f'_δ` is a spike at
`θ ≡ 0 (mod 2π)` over a bounded floor, the gradient — hence the vorticity — is
**concentrated on the planes `θ ≡ 0`**, with weak reverse shear between them.
The packet is literally a stack of vortex sheets, normal to `m/|m|` and spaced
`2πℓ/(k|m|)` apart.

Because `m` stays in the `(p,n)` plane while `v ≈ V q`, **every sheet contains
the `q` axis.** So the parent shear does something very specific:

| it does this | because |
| --- | --- |
| **pivots** the whole stack about `q` | `m` turns from `n` to `p` |
| **crowds** the sheets together | `\|m\| = √(1+x⁴)` grows |
| **accelerates** the sliding along `q` | `\|v\|` grows like `e^{b·x_prev}` |

![vortex sheets in 3D](sim/fig3d_sheets.png)

***Red slides `+q`, blue slides `−q`.*** At `x_prev = 16`: 3 sheets at spacing
`0.31ℓ` with `|v| ~ 10⁰`, becoming 19 sheets at `0.054ℓ` with `|v| ~ 10^13.5`.
A plane ∩ ball is a disk, so each sheet renders as an **exact** flat disk — no
isosurfacing, so the geometry is exact rather than sampled.

![3D animation](sim/anim3d_sheets.gif)

**[`sim/sheets3d.html`](sim/sheets3d.html)** — the same thing interactive:
drag to rotate, slider over `x`. Self-contained and offline (plotly inlined, no
external `<script src>`).

![base flow in 3D](sim/fig3d_base.png)

***(a)*** 3D streamlines of `u_B,0`, integrated with the real field: straight
shear in the core, bending as the cutoff closes them inside `r=2`.
***(b)*** a material sphere advected to `t=2.5`. This deformation **is**
`F = ∇_a X`, and `m = F^{−T} m₀` is exactly why the wave normal turns. Measured
there: singular values `σ = (2.92, 1.00, 0.34)` with **`det F = 1.000000`** —
volume preservation to 6 decimals.

![the cascade in 3D](sim/fig3d_nested.png)

***The cascade, two ways.*** **Left three:** each stage in *its own* units
`y = a/ℓ_j`, where the box is always `|y| < 1/2`. The sheet count in the box is
`k_j|m|/2π` — it depends on `k_j` **alone**, not on `ℓ_j` — so it grows stage
over stage (3 → 11 → 51 for the drawable stand-in `k`'s). **Right:** the same
stages in common physical units, where the boxes nest as `ℓ_j` shrinks and the
inner ones vanish. Those two facts together are why **no single resolution can
hold two consecutive stages**.

---

## 3. One stage, quantitatively

[`sim/stage.py`](sim/stage.py) integrates the **exact** central system — nothing
truncated — and checks the three claims of Proposition 4.1. Frozen older field,
`x_tar = 4 x_prev`, `h* = 1e24`:

| `x_prev` | `log₁₀` gain | `log(gain)/x_prev` | `a₂/a` | `β₂x_tar²` | `m·Mv > 0` | `m·v` |
| ---: | ---: | ---: | ---: | ---: | :---: | ---: |
| 4 | 5.32 | 3.0628 | 0.999921 | 1.002193 | yes | 2.6e-26 |
| 8 | 10.17 | 2.9268 | 0.999995 | 1.000139 | yes | 5.2e-26 |
| 16 | 19.58 | 2.8172 | 1.000000 | 1.000009 | yes | 1.2e-25 |
| 32 | 38.09 | 2.7411 | 1.000000 | 1.000001 | yes | 3.5e-25 |
| 64 | 74.83 | 2.6924 | 1.000000 | 1.000001 | yes | 1.6e-25 |
| 128 | 148.0 | 2.6626 | 1.000000 | 1.000122 | yes | 7.8e-25 |
| 256 | 294.1 | 2.6450 | 1.000000 | 1.031582 | yes | 4.9e-25 |

`a₂/a → 1` and `β₂x_tar² → 1` are the **frame-transfer identities** (eq. 4.10):
the target frame is a valid *activation* frame for the next stage. That is what
closes the induction of §5.7. `m·v` stays at round-off, so the projection term
in eq. (4.1) does its job.

### The smallness condition is not decoration

Eq. (4.5) demands `e* Θ⁶⁰ ≤ x_prev^{−10}`. Degrading `h*` (raising `εΘ`) breaks
the transfer:

| `h*` | `εΘ` | `log₁₀` gain | `a₂/a` | `β₂x_tar²` |
| ---: | ---: | ---: | ---: | ---: |
| 1e24 | 1e-9 | 19.576 | 1.000000 | 1.000009 |
| 1e12 | 1e-3 | 19.576 | 0.999999 | 1.000014 |
| 1e10 | 1e-2 | 19.576 | 0.999895 | 1.000580 |
| 1e8 | 1e-1 | 19.573 | 0.989623 | 1.056946 |
| 1e6 | 1e+0 | 19.400 | **0.488143** | **5.120005** |

The paper buys that margin with `h_j = exp(x_{j−1}/j⁵)` — making `ε_j`
doubly-exponentially small — and with the inherited error `|E| ≤ k_{j−1}^{−1/4}`.

---

## 4. The scale ladder, and why no DNS can reach this

```
x_{J−1} = x₀,                 x_j = j² x_{j−1}
h_{J−1} = x₀^{D₀}             log h_j     = x_{j−1}/j⁵        shear
k_{J−1} = x₀^{D_k}            log k_j     = x_{j−1}/j²        frequency
δ_{J−1} = x₀^{−(D₀+10)}       log 1/δ_j   = x_{j−1}/j³        profile concentration
r = ℓ_{J−1} = x₀^{−D₀}        log 1/ℓ_j   = x_{j−1}/j^{7/2}   localization

D₀ = 1000;   D_k ≫ (D₀+20)Q/ϑ  with ϑ = 10⁻⁶;   J ≫ Q/ϑ;   x₀ large last
```

Since `x_{j−1} = x₀((j−1)!/(J−1)!)²`, the frequency is `k_j = exp(x_{j−1}/j²)` —
**the exponential of a factorial**. With the smallest self-consistent parameters
([`sim/scales.py`](sim/scales.py) computes them: `J = 5`, `x₀ ≈ 2.41e8`):

| `j` | shear `h_j` | frequency `k_j` | `1/ℓ_j` | `t_j − t_{j−1}` |
| ---: | ---: | ---: | ---: | ---: |
| 5 | `10^33530` | `10^(4.19e6)` | `10^(3.75e5)` | `10^−4173` |
| 6 | `10^336874` | `10^(7.28e7)` | `10^(4.95e6)` | `10^(−1.67e4)` |
| 7 | `10^(5.61e6)` | `10^(1.93e9)` | `10^(1.04e8)` | `10^(−1.68e5)` |

and the whole singularity happens inside `T_∞ = 10^−4173.09 ≤ S_base = 10^−4172.31`.
**The first stage consumes essentially the entire lifespan** (`t_J/T_∞ = 1.0` to
printed precision); everything after lives in a relative interval of `~10^−330000`.

![the cascade](sim/fig_cascade.png)

***(a)*** scale nesting: same envelope, ever more oscillations, ever smaller box.
***(b)*** **the scissors** — `log₁₀` of the gradient `~h_j` climbing while
`log₁₀` of the initial increment plunges. Those two curves diverging *is* the
theorem. ***(c)*** the rate: the stages sit on `(T−t)^−2`, not the BKM-critical
`(T−t)^−1`.

### Consequence: nothing to look for with DNS

`scales.py` measures the exponent in `h_j ~ (T_∞−t_j)^{−p}` and gets
`p = 2.00252, 2.00029, 2.00002, 2.00000, …`. The reason is
`1/(T−t_j) ~ 1/dt_{j+1} = √h_j/(x_{j+1}x_j)`.

So the singularity is **one power faster than self-similar**. Each stage lives at
its own length `ℓ_j` and frequency `k_j` and occupies a vanishing fraction of the
remaining time. Every DNS-based Euler blowup search looks for approximately
self-similar behaviour; this construction is deliberately the opposite.

![diagnostics](sim/euler_blowup.png)

***Diagnostics.*** **(a)** amplification and saturation of `V(x)` for several
`β`. **(b)** reproduction of the paper's Figure 2 — the normalized ray turning
from `n` toward `p`. **(c)** the exact stage: `|m|` algebraic, `|v|`
exponential. **(d)** `log h_j` (blue) lying exactly on `2·log 1/(T_∞−t_j)`
(green) — the `(T−t)^−2` rate.

---

## 5. What is verified numerically

**Signs.** The PDF's text layer drops unicode minus signs, including in the
notation index (`m = F^{−T}m₀`, not `Fᵀm₀` — the minus is what makes
`ṁ = −Mᵀm` hold). All signs here were re-derived and then confirmed:
[`sim/amplification.py`](sim/amplification.py) integrates the full
`(P,Q,N,U,V)` system and the scalar eq. (4.21) independently and they agree to
**5.9e-15 / 3.4e-14 / 1.1e-12** for `β = 0.1 / 0.01 / 0.001`. The ray direction
`x²p − 2ε√β x q + n` quoted under Figure 2 comes out right too.

**The amplification constant.** `log V(x=1)/x_prev` = 0.893, 1.098, 1.204,
1.265, 1.307, 1.321, 1.328 for `x_prev` = 2…128 → converging to `b₀ ≈ √2`.

**The base field** ([`sim/fields.py`](sim/fields.py)): `u = L_B a` near the
origin; `max|div u| = 7.8e-9` (finite-difference floor); **exactly** odd;
`max|u| = 0` for `|a| > 2`. **The profile:** `f'_δ(0) = 1/δ` exactly,
`min f'_δ = −0.167 / −0.163 / −0.160` for `δ = 0.3 / 0.15 / 0.05` (bounded below
uniformly in `δ`, as required), mean `8e-14`, odd to `2.9e-13`.

**The ladder** ([`sim/scales.py`](sim/scales.py)): with `x₀` chosen so
`log h_J = x₀/J⁵` dominates `log h_{J−1} = D₀ log x₀`, every scale inequality the
induction needs passes — `h_j ≥ h_{j−1}²`, `ℓ_j < r`, `β x_prev² = 1`, nested
horizons, shrinking `dt_j` — and `T_∞ ≤ S_base`. The `Hᵐ` increment sums are
summable for every fixed `m`, with the expected caveat that for large `m` the
first `~√(m/b)` terms are merely finite, not small.

---

## 6. Running the code

```
sim/fields.py          the actual fields: base datum (5.1), Gevrey-2 cutoffs,
                       profile f_δ (3.4), packet increment w_lead (2.4)
sim/amplification.py   the ideal amplification ODE (4.17, 4.20, 4.21)
sim/stage.py           the EXACT one-stage system; Prop. 4.1 claims 1–3
sim/scales.py          the scale ladder (5.6–5.9), induction inequalities,
                       blowup exponent, the Hᵐ sums
sim/plots.py           → euler_blowup.png
sim/flowviz.py         → fig_flow, fig_amplification, fig_cascade, anim_amplification
sim/flowviz3d.py       → fig3d_sheets, fig3d_base, fig3d_nested, anim3d_sheets,
                         sheets3d.html
```

Needs `numpy scipy mpmath matplotlib`, plus `plotly` for the interactive HTML
only (skipped cleanly if absent).

```sh
python sim/amplification.py
python sim/stage.py
python sim/scales.py [x0]
python sim/plots.py
python sim/flowviz.py
python sim/flowviz3d.py
```

### Two conditioning tricks — both exact, nothing dropped

`h ~ 1e24` in the ODE state destroys `solve_ivp`'s error scaling, so
[`stage.py`](sim/stage.py) never forms `h`: the rank-one shear contributes
exactly `−η Q e_p` to `dz/dτ` and `−η U e_q` to `dw/dτ` with `η = h/h*`, because
`ε²h* = a`. And since `|v|` grows like `e^{b·x_prev}` (overflowing by
`x_prev ≈ 64`), the exactly-linear `w`-equation is integrated as `w = e^L ŵ`
with `|ŵ| = 1`, reading the amplification off `L`.

---

## 7. Caveats

**View window, not envelope.** In label coordinates the packet envelope is the
fixed ball `|y| < 1/2`, but in *physical* space it is `X(t, that ball)` — and the
parent shear `h q pᵀ` maps `p → q`, so the physical envelope is a sliver
enormously elongated along `q`. The ball/circle in every wave figure is therefore
a **view window** near the origin with `O(ℓ)` extent in `(p,n)`. Nothing about
the crest geometry depends on this: the normal and the spacing come from `m`
alone, which the ODE gives exactly.

**Base and packet live in orthogonal velocity components.** Near the origin the
base velocity is `L_B a ∈ span(p,n)` while every packet velocity is `v = q`. So
a `u_q` cut isolates the packets exactly and shows no base at all — worth knowing
before plotting slices.

**Zooming in reveals less, not more.** Later packets are smaller in *amplitude*
as well as in scale — that is precisely what makes the increment sum converge.
There is no self-similar spatial structure to magnify. Hence the scissors plot.

**Drawable stand-ins.** Frequency and length ratios in the nesting figures are
labelled stand-ins; the real ones are `ℓ_{j+1}/ℓ_j = exp(−x_j/j^{7/2})` and
`k_{j+1}/k_j = exp(x_j/j²)`. Likewise `β = 0.25` (i.e. `x₀ = 2`) in the base-flow
figures, where the real `x₀` is astronomical.

**`x_prev = 256` drifts.** `β₂x_tar² = 1.0316` rather than `1.0000`, because `εΘ`
has grown to `2.6e-7` and the `Θ⁶⁰` margin is eroding. Expected, and consistent
with eq. (4.5).

---

## 8. If you want to go further

Ordered by increasing cost, decreasing faithfulness:

1. **Positive-history stage.** `stage.py` implements the `t₀ = 0` prescription
   (`v(t₀) = q`). Adding the `t₀ > 0` displacement BVP of §4.2 — stationary for
   `∫(|η_t|² − Hη·η)dt` with `η(0)=0`, `η(t₀)=Y`, then `Y` chosen so
   `v_q(t₀)=1`, `v_p(t₀) ∈ [−C,0]` — would verify eq. (4.8) and the
   `e^{−b x_prev}` initial/target separation of eq. (4.12) directly. Small
   two-point BVP; cheap and worthwhile.
2. **Multi-stage chaining.** Feed `stage.py`'s output frame
   `(p₂,q₂,n₂,a₂,β₂)` in as the next stage's input and iterate 3–5 stages with
   *modest* `x_j`, tracking the compounding gain. Tests the induction's
   composition rather than one step of it.
3. **WKB packet over a real Euler DNS.** Pseudospectral 3D Euler on the base
   flow of eq. (5.1), integrating `X(t,a)` and `F = ∇_aX`, carrying `m = F^{−T}m₀`
   and `v` along trajectories. A genuinely honest simulation of *one*
   amplification, at a frequency you choose. It will show Lifschitz–Hameiri
   growth but — with the modest `β` you can afford — no cascade.
4. **A single corrected packet as an actual Euler solution.** Build `w_lead`
   plus the mean/oscillatory corrections `A_p, B_p, C_p` of §3.5 to a few orders
   in `1/k`, verify the residual scales as claimed, and evolve with a DNS. A real
   project — §3 is 19 pages — with a numerical check of Proposition 3.1's
   `O(k^{−1/4})` errors as the payoff.

**Not worth attempting:** a DNS exhibiting the actual blowup, or a search for a
self-similar profile. The first is unreachable at any resolution; the second does
not exist.
# euler-blowup-viz
