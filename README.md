# Erdős Problem #36 — Exact-$\mathbb{Q}$ Fiber-Slicing Box-Diagonal SDP Bound ($C_{\mathrm{Erd\H{o}s36}} \ge 19029/50000 = 0.38058$)

Companion verification repository for **ARR-2026-SXM67GYF1KEQE4B4**:
*Surpassing the Pure-Fourier Ceiling on Erdős's Minimum Overlap Problem via Exact-$\mathbb{Q}$ Fiber-Slicing Box-Diagonal SDP Duality* (`https://airr.science/papers/ARR-2026-SXM67GYF1KEQE4B4/`).

## Main Unconditional Results

- **All measurable densities & all $n \ge 1$:**
  $$\frac{M(n)}{n} \ge C_{\mathrm{Erd\H{o}s36}} \ge \frac{19029}{50000} = 0.38058$$
  surpassing both the best prior certified bound ($0.38052$, `ARR-2026-4NZ1ACQ0YH8J1AN1`) and the intrinsic pure-Fourier ceiling ($\approx 0.38054$).
- **All symmetric densities ($s(f) = 0$):**
  $$M(f) \ge \frac{116917007003029901}{307200000000000000} = 0.3805892155\dots > \frac{95147}{250000} = 0.380588.$$
- **Doubled asymmetric V-cusp slope ($s \in [1/300, 11/50]$):** $\alpha = 0.150476 > 3/20$ (twice pure Fourier's $\approx 0.075$), independently trapping every near-optimal density ($M(f) \le 0.38086$) inside $|s(f)| < 13/2500 = 0.0052$.
- **Continuous Box-Diagonal SDP Limit:** $0.38062914\dots$ with a sharp free-boundary phase transition in $w^*(x)$ at $|x| \approx 0.75$.

## Independent Zero-Float Verification

```bash
python3 scripts/verify_zero_float.py
pytest -v scripts/test_verify.py
```

Expected master digest (`data/verification_summary.json`):
`MASTER_SHA256 = ee5ba887a9b6394515398c70eafe945261269dbbea09226ccca7106312458035`

## Standalone `Init`-Only Lean 4.36.0 Verification

```bash
cd lean
lean -DwarningAsError=true -o Erdos36BoxFiber.olean Erdos36BoxFiber.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
```

Verifies all **36 theorems** with **zero Mathlib**, **zero `sorryAx`**, **zero `Classical.choice`**, and **zero compiler axioms** (`[]` or `[propext, Quot.sound]` only).
