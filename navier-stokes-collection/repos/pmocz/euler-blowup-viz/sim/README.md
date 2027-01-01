See the top-level [`../README.md`](../README.md) — it is the canonical write-up
(mechanism, figures, verified numbers, caveats, how to run everything).

Files here:

| file | what it is |
| --- | --- |
| `fields.py` | the actual fields: base datum (5.1), Gevrey-2 cutoffs, profile `f_δ` (3.4), packet `w_lead` (2.4) |
| `amplification.py` | the ideal amplification ODE (4.17, 4.20, 4.21) |
| `stage.py` | the EXACT one-stage system; checks Prop. 4.1 claims 1–3 |
| `scales.py` | the scale ladder (5.6–5.9), induction inequalities, blowup exponent, `Hᵐ` sums |
| `plots.py` | → `euler_blowup.png` |
| `flowviz.py` | → `fig_flow`, `fig_amplification`, `fig_cascade`, `anim_amplification` |
| `flowviz3d.py` | → `fig3d_sheets`, `fig3d_base`, `fig3d_nested`, `anim3d_sheets`, `sheets3d.html` |
