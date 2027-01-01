# Independent Audit Note: OpenAI `NavierStokesAndEuler`

**Document type:** technical audit / reproduction note  
**Audience:** external technical review  
**Primary separation rule:** never conflate *OpenAI upstream proved* with *our audit patch additionally proved*.

---

## 1. Scope and verdict (executive)

| Claim | Verdict |
|-------|---------|
| Independent Comparator + Lean kernel + nanoda replay of upstream | **PASS** |
| Unforced Euler main result ↔ Lean (semantic) | **Strong PASS** |
| Clay Navier–Stokes Alternative **C** ↔ Lean | **Strong PASS** |
| Clay Navier–Stokes Alternative **D** ↔ Lean | **Strong PASS** |
| NS paper Theorem 1.1 fully packaged as one native Lean theorem on **upstream** | **Coverage / alignment gap** (target `breakdownStatement` not proved upstream) |
| Same native packaging after **our audit patch** | **Closed** as `full_R3_breakdown` (all `ν > 0`), no `sorry` |

Clay Institute still lists Navier–Stokes as **Unsolved** officially; this note does **not** assert official Clay recognition.

---

## 2. Frozen identifiers (do not rewrite)

### 2.1 OpenAI upstream baseline

| Field | Value |
|-------|-------|
| Repository | https://github.com/openai/NavierStokesAndEuler |
| **Commit (frozen)** | `8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538` |
| File with pin | `UPSTREAM_COMMIT.txt` |
| `lean-toolchain` | `leanprover/lean4:v4.34.0-rc2` |
| Lean binary (audit machine) | 4.34.0-rc2, commit `6a10ac8c22beadecabdbb0919c2b50214762f91d` |
| Suggested git label | `openai-original` @ above commit |

### 2.2 Our audit patch line

| Field | Value |
|-------|-------|
| Suggested branch | `audit/full-r3-bridge` |
| Complete patch file | `audit-full-r3-bridge-COMPLETE.patch` |
| Patch vs upstream (stat) | **16 files**, **+1046 / −54** (see `PATCH_STAT_COMPLETE.txt`) |
| Early freeze patch (incomplete) | `audit-full-r3-bridge.patch` — **obsolete**; use COMPLETE |

---

## 3. What OpenAI upstream proved (this audit)

On commit `8937a8f…` **without** our packaging theorems:

1. Official Comparator challenges:
   - `lake exe comparator ComparatorChallenges/NavierStokes.json` → exit 0, “Your solution is okay!”
   - `lake exe comparator ComparatorChallenges/Euler.json` → exit 0, “Your solution is okay!”
2. Both Lean default kernel and **nanoda** accept (record runs used nanoda **0.4.17**; packaged 0.3.2 rejects lean4export 3.1.0 NDJSON).
3. Printed axioms on final Comparator theorems: only `propext`, `Classical.choice`, `Quot.sound`.
4. Semantic alignment (audit prose): Euler singularity statement and Clay C/D comparator statements align with high confidence.

Upstream **does not** prove:

```lean
NavierStokesR3.ProblemStatement.breakdownStatement
```

That symbol is documented in-tree as a **target proposition**, not an asserted theorem.

---

## 4. What our audit patch additionally proved

Final packaging theorem:

```lean
NavierStokesR3.BreakdownBridge.full_R3_breakdown
  : NavierStokesR3.ProblemStatement.breakdownStatement
```

- **No `sorry`**
- Axioms: `[propext, Classical.choice, Quot.sound]`
- Does **not** weaken `breakdownStatement` / `CandidateProperties`
- Singular time remains `t = 1` (time unscaled under spatial viscosity scaling)

### 4.1 Theorem dependency table (assembly chain)

| Order | Module / theorem | Role |
|------:|------------------|------|
| 0 | Upstream candidate + uniqueness at ν=1 | Existing OpenAI machinery |
| 1 | `BreakdownBridge.breakdown_at_viscosity_one` | Full Thm‑1.1‑style packaging at **ν = 1** |
| 2 | `SpatialViscosityScaling.scaled_*` + `scaled_navierStokesResidual(_of_viscosity)` | Forward spatial scale `s=√ν` |
| 3 | `CompactEnergy.uniform_finite_energy_of_viscosity` | Energy at general ν (ν=1 wrappers kept) |
| 4 | `LebesgueDilation.integral_norm_sq_comp_sqrt_pow` | L² dilation `∫‖v(√ν·y)‖² = ν^{-3/2}∫‖v‖²` |
| 5 | `CompetitorAntiScaling.antiScaled_*` + `not_nonempty_global_of_antiScale` | Competitor anti-scale; nonexistence transport |
| 6 | `CandidateScaling.candidateProperties_scaled` | Forward `CandidateProperties` (support / force support / energy) |
| 7 | **`BreakdownBridge.full_R3_breakdown`** | `intro ν hν`; scale unit witnesses; contrapose globals |

Stop-loss note: parameterizing `WholeSpaceUniqueness` through pressure-recovery was **aborted** (≥10-layer functional rewrite). All-ν closure uses **competitor anti-scaling** instead.

### 4.2 New / heavily touched Lean files in COMPLETE patch

| Path | Contribution |
|------|----------------|
| `NavierStokes/R3/BreakdownBridge.lean` | ν=1 packaging |
| `NavierStokes/R3/FullBreakdown.lean` | `full_R3_breakdown` |
| `NavierStokes/R3/R3SpatialViscosityScaling.lean` | forward residual identity |
| `NavierStokes/R3/R3LebesgueDilation.lean` | L² dilation |
| `NavierStokes/R3/R3CompetitorAntiScaling.lean` | inverse scale + global nonexistence transport |
| `NavierStokes/R3/R3CandidateScaling.lean` | forward CandidateProperties transport |
| `NavierStokes/R3/CompactEnergy.lean` | ν-parameterized energy (+ ν=1 wrappers) |
| `NavierStokes/R3/LocalizedDifferenceEnergy.lean` | ν-parameterized difference energy (partial uniqueness path) |
| Witness / force early-zero threading | `CandidateFromLimits.lean`, assemblies, `R3ActualCandidate.lean`, … |

---

## 5. Reproduction commands

Assume Linux x86_64, network available for Mathlib cache, and this audit bundle checked out.

### 5.1 Toolchain

```bash
# Option A: elan
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
elan toolchain install leanprover/lean4:v4.34.0-rc2

# Option B: unpack frozen toolchain archive (if provided)
# tar --zstd -xf lean-4.34.0-rc2-linux.tar.zst -C ~/.elan/toolchains
# expect directory: leanprover--lean4---v4.34.0-rc2

export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.34.0-rc2/bin:$PATH"
lean --version   # expect 4.34.0-rc2
```

### 5.2 Upstream tree + locked deps (no `lake update`)

```bash
git clone https://github.com/openai/NavierStokesAndEuler.git
cd NavierStokesAndEuler
git checkout 8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.34.0-rc2"

# Prefer: unpack frozen .lake/packages (navierstokes-deps.tar.zst) into .lake/
# Or fetch cache only:
lake exe cache get    # DO NOT run: lake update
```

### 5.3 Comparator replay (upstream claim)

Needs on `PATH`: `landrun`, `lean4export` (from `.lake/packages/lean4export` after build), `nanoda_bin` (**≥0.4.x** recommended).

```bash
lake build lean4export comparator
lake exe comparator ComparatorChallenges/NavierStokes.json
lake exe comparator ComparatorChallenges/Euler.json
# expect EXIT 0 and "Your solution is okay!"
```

### 5.4 Apply audit patch and build packaging theorem

```bash
git apply --index audit-full-r3-bridge-COMPLETE.patch
# or: patch -p1 < audit-full-r3-bridge-COMPLETE.patch

lake build NavierStokes.R3.FullBreakdown
# expect Build completed successfully

# Optional axiom print (via a tiny Lean snippet importing the theorem):
# #print axioms NavierStokesR3.BreakdownBridge.full_R3_breakdown
```

### 5.5 Integrity pins used in this audit

| Artifact | SHA256 (as recorded during packaging) |
|----------|----------------------------------------|
| `lean-4.34.0-rc2-linux.tar.zst` | `12278e21e43a5fb3d106e7ca5a9843d70947e54545afad318e414bf3cc757054` |
| `navierstokes-deps.tar.zst` | `854a924e1fc808eccc954fa7f4edb98c4096ce437464bbc0bfbd7712c9ac0226` |
| `landrun-nanoda-linux-x86_64.zip` | `ca381b94341900020156b66f5c7125e9592dac3025e8e0b3349f24d6f2b99a06` |

(See also `SHA256SUMS.txt` if present in the bundle.)

---

## 6. Recommended report wording (copy-ready)

> OpenAI’s core mathematical results and the Clay Alternatives **C/D** formalizations pass independent Comparator + Lean + nanoda replay on commit `8937a8f…`. Separately, the upstream tree marks NS Theorem 1.1 as fully formalized while leaving native `breakdownStatement` unproved (export/alignment gap). Our audit patch independently closes that gap for all viscosities as `full_R3_breakdown`, depending only on the three standard axioms, without weakening the target statement.

---

## 7. Bundle file checklist

| File | Purpose |
|------|---------|
| `AUDIT_REPORT.md` | this note |
| `UPSTREAM_COMMIT.txt` | frozen OpenAI hash |
| `audit-full-r3-bridge-COMPLETE.patch` | full audit delta |
| `PATCH_STAT_COMPLETE.txt` | `git diff --stat` |
| `full-breakdown-RESULT.md` / `full-breakdown-axioms.log` | packaging proof record |
| `FREEZE.md` (if present) | early freeze protocol |
| Optional archives | Lean toolchain / `.lake/packages` / landrun+nanoda |

---

## 8. Non-goals / caveats

- This is **not** a Clay Institute endorsement.
- Comparator PASS on upstream ≠ upstream proof of `breakdownStatement`.
- Early patch `audit-full-r3-bridge.patch` must not be used for final reproduction.
