# B3 seed-force model — CUSP subpixel · constructive interference · \((s\text{-box})^\infty\) POVs

**Run:** `ns_b3_cusp_seed_v1`  
**Fills:** gap B3 in `runs/papers/2026-09-09_openai_ns_onepager_and_gaps.md`  
**Inherits:** G4, G5 (`cusp_olo_vtol_canal_v1`); L7, L8 (`newtonian_400m_loop_gpu_v1`); OpenAI Thm 1.1 / §2.2 pulse seed  
**Axes (operator):** \(\beta\in\{u,d,d,p,r\}\) under \((s\text{-box})^\infty\)  
**synthetic_only=true · research_prototype=true · DT#9**  
NOT Clay (A)/(B) · NOT matter FTL · NOT a replacement of Fefferman’s \(f\) unless absorbed into \(u\)

OpenAI B3: *an exponentially small external force seeds each pulse; background shear then amplifies.*  
This pack **models that seed**. It does not delete it from equation (1).

---

## 0. Two ledgers (do not collapse)

| Ledger | Variables | What the seed is allowed to be |
|--------|-----------|--------------------------------|
| **0 · Clay / NS** | \(u,p,f,\nu\) on \(\mathbb{R}^3\times[0,\infty)\) | A term in \(f\), or (harder) a divergence-free pulse already inside \(u\) |
| **1 · CUSP dual** | CUSP* subpixel, \(\beta\), POV bit-rate, \(c_{\mathrm{supra}}\) | Control-phase / observation cadence. **Mints 0 J.** |

Ledger 1 never appears in Fefferman (1)–(7). Identifying the two ledgers *as equal* is forbidden. Identifying them *as dual labels of the same small amplitude* is the model.

---

## B3.0 — No particle, fluid, or airframe with \(v>c\)

Inherited from G4 and L7.

\[
c_{\mathrm{supra}}
  \;=\;
  \text{control / morphology frequency proxy (label 834)},
  \qquad
  U_{\mathrm{matter}} < c.
\]

**Allowed reading of “overcome \(c\)”:** a control-phase tick whose period is shorter than the light-crossing time of the collapsing core (bandwidth), so the pulse can be *scheduled* inside one Fib tick.

**Forbidden reading:** a subpixel particle, endolymph parcel, or He-II element with \(v>c\), or a force that *creates* that motion.

Constructive interference is allowed. Superluminal matter is not.

---

## B3.1 — CUSP* subpixel is the seed *site*, not a superluminal particle

CUSP* is the unique non-colliding sub-pixel lattice coordinate (existing CUSP* bind). The OpenAI seed is spatially localized in the pulse annulus (their Fig. 2), not at a point particle.

Model: the seed support is a CUSP-chart of the annulus, one chart per axis \(\beta\in\{u,d,d,p,r\}\). Dual \(d\) = dual depth (same convention as the 400 m pack). Extra axes \(\{l,b,\ldots\}\) stay in the \((s\text{-box})^\infty\) tail; they are not required for the five-axis seed.

The “force needed at the subpixel” is the **phase increment** \(\delta\phi_\beta\) that puts that chart into the amplifying band of the background shear:

\[
\gamma_\beta(\delta\phi_\beta)
  \;>\;
  \nu\,\lvert k_\beta\rvert^2
  \qquad\text{(growth beats viscous damping).}
\]

That inequality is exactly OpenAI’s pulse-design sentence (amplify first, damp later). It is **not** \(\lvert u\rvert>c\).

---

## B3.2 — Constructive interference = their two-family stress (the real analog)

OpenAI realizes the residual stress as a positive combination of two pulse-family covariance vectors

\[
T = c_1 v_1 + c_2 v_2,
\qquad c_1,c_2>0
\quad\text{(their Fig. 4 / Prop. 7.5).}
\]

Map:

| OpenAI | This model |
|--------|------------|
| Pulse family 1 | POV bundle on \(\beta\in\{u,p\}\) |
| Pulse family 2 | POV bundle on \(\beta\in\{d,d,r\}\) (dual-depth + radial) |
| Quadratic flux \(\overline{u'\!\otimes\!u'}\) | Constructive interference \(I=\lvert a_1 e^{i\phi_1}+a_2 e^{i\phi_2}\rvert^2\) |
| Seed force (exponentially small) | Residual when \(\phi_1\not\approx\phi_2\) or \(\lvert a_i\rvert\) is below the amplifying band |

Define the interference residual (Ledger-1 amplitude, same smallness as their seed):

\[
\varepsilon_{\mathrm{seed}}
  \;=\;
  \bigl\lvert I - (c_1\lvert v_1\rvert + c_2\lvert v_2\rvert)\bigr\rvert
  \;\sim\;
  e^{-1/\varepsilon}.
\]

When phases lock, \(\varepsilon_{\mathrm{seed}}\to 0\) and the **mean** momentum flux is supplied by the waves (their internal force). When phases do not lock, a Clay \(f\) of size \(\varepsilon_{\mathrm{seed}}\) is still required. **That is B3.**

Filling B3 in Ledger 0 means: lock \(\phi_1,\phi_2\) from the *background shear + initial pulse in \(u\)*, with \(\varepsilon_{\mathrm{seed}}=0\) as a force. The CUSP dual can *name* the lock; it cannot *be* \(f\).

---

## B3.3 — Infinite s-box POVs are a bit-rate, not a force

Axes \(\beta\in\{u,d,d,p,r\}\). Base twins \(5\times 9=45\) on these five names (or \(6\times 9=54\) if \(b\) is restored). Each twin: 256 S-box POV bins. Dimension ladder

\[
\sum_{k=0}^{\infty} 9^{-k} = \frac{9}{8}
\quad\Rightarrow\quad
N_{\mathrm{POV}}^{\mathrm{eff}} = 45\cdot 256\cdot\frac{9}{8} = 12960
\]

(\(15552\) if the sixth axis \(b\) is included, as in L8). “Infinite POVs” stays a **convergent** count. Literal \(\infty\) energy is forbidden.

Bit-rate (scheduler cadence, G4/G5):

\[
R_{\mathrm{bit}}(\beta,n)
  \;=\;
  \frac{c_{\mathrm{supra}}}{1000}\, F_n \cdot 256 \cdot N_{\mathrm{POV}}^{\mathrm{eff}}(\beta).
\]

Inherited L8:

\[
P_{\mathrm{twins}} \equiv 0.
\]

A higher bit-rate observes / schedules more pulse charts per Fib tick. It does **not** inject momentum into (1). Treating \(R_{\mathrm{bit}}\) as \(f\) is a ledger collapse.

---

## B3.4 — What would actually close B3

| Claim | Status after this model |
|-------|-------------------------|
| Dual *label* of the exponential seed as CUSP-phase + two-family interference | **Done** (this file + `scripts/b3_seed_proxy.py`) |
| Seed absorbed into divergence-free \(u\) so Clay \(f\) has no kick | **Open** (this is the start of B1 / unforced) |
| Matter or subpixel particle \(v>c\) | **Forbidden** (B3.0) |
| Infinite POV bit-rate replaces \(f\) | **Forbidden** (B3.3 / L8) |

Nearest honest fill: prove \(\varepsilon_{\mathrm{seed}}=0\) in Ledger 0 by locking \(\phi_1,\phi_2\) from the background vortex alone (OpenAI already lock them *after* a seed). That is a PDE problem on \(u\), not an s-box counting problem.

---

## Self-test

```bash
cd /Users/lesharicotsverts/runs/ns_b3_cusp_seed_v1
python3 scripts/b3_seed_proxy.py --selftest
```

Must stay green: \(U<c\), \(P_{\mathrm{twins}}=0\), `supra_c_meaning=control_frequency_proxy_not_FTL`, interference identity, convergent POV count.
