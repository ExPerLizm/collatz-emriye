# Collatz–Emriye v6.8 — L6 Open Problem & Closure Roadmap

This document records the exact analytic and formal gaps separating the verified **Collatz–Emriye** framework (`CollatzEmriye_L6_B.lean`, `lean/CollatzEmriye_L6_E_Bridge.lean`, `verify_l6_e_gates.py`, `index.html`) from a complete proof of the general Collatz (`3n + 1`) conjecture.

## Status Summary
- **Verified / Sealed:** Local 2-adic mechanics, Mersenne tail collapse (`L5.5`), mod-16 partition / pointwise corridor descent (`L6-B` / `L6-C` with `0 sorry` in core Lean files), zero-float / rational gate scripts (`verify_l6_e_gates.py`), and `SHA256SUMS.txt` / `LEDGER.md` integrity seals.
- **Open / Unproved:** Global `L6` closure, full exclusion of zero-measure exceptional families, general infinite-step analytic bounds on conditional transitions, and the infinite-dimensional transfer-operator bridge (`r_ess <= 1733/2000 = 0.8665`).

---

## 1. Gate `L6-E1`: Off-Corridor Growth & Drift (`Δ_2(r)`)
- **What is observed:** In finite simulation windows (`r` steps), cumulative 2-adic valuation `V_r` and phase offset `Δ_2(r) = V_r - r * log2(3)` fluctuate across regimes (`v2 = 1`, `v2 in {2,3}`, `v2 >= 4`). Finite windows with `Δ_2(r) < 0` do not establish unbounded escape.
- **Required theorem:** Prove a uniform/asymptotic bound on long-window 2-adic valuation accumulation and corridor return/stopping times so unbounded off-corridor growth is ruled out for all positive odd seeds.

## 2. Gate `L6-E2`: Conditional Ratio Chain & `(1/2)^L` Sub-Corridor Scale
- **What is observed:** The legacy fixed `(3/8)^L` escape claim is retired. Empirical and structural analysis tracks variable conditional ratios (`5/8`, `3/5`, `7/12`, `5/7`), mod-16 `{1, 9, 13}` corridor hits, and `(1/2)^L` cylinder scaling along the `v2(3x + 1) = 1` sub-corridor.
- **Required theorem:** Model coupled transition/carry chains without assuming step-by-step independence, proving that consecutive `v2 = 1` runs are bounded/interrupted so variable-ratio products cannot sustain net expansion.

## 3. Gate `L6-E3`: Truncation-to-Operator RPF Bridge (`1733/2000`), Null Families & Alpöge Bridge
- **What is observed:** Finite truncation profiles (`k = 16, 32, 64, 128, 256, 512` in `verify_l6_e_gates.py` and `index.html`) and Alpöge bridge components (`ExoticFourSphere` and the 42-file `ZilberPinkHeights` collection) provide structural and zero-float links toward the `L6` threshold.
- **Required theorem:**
  1. Establish the Ruelle–Perron–Frobenius (RPF) essential spectral radius bound `r_ess(P) <= 1733/2000 (0.8665)` on an explicit function/Banach space and bound the truncation error between finite `k`-level approximations and the infinite-dimensional operator.
  2. Explicitly exclude zero-measure arithmetic/structural families (`2^a - 1`, `2^a + 1`, `2^a - 3`, and resonant sub-families) from generating non-trivial cycles or escaping orbits.
  3. Clarify exact mathematical hypotheses whenever geometric or arithmetic-geometry bridges (`ExoticFourSphere`, `ZilberPinkHeights`) are invoked.

---

## Next Engineering & Proof Steps
1. Audit open obligations/axioms in `CollatzEmriye_L6_B.lean` and separate decidable/arithmetic lemmas from analytic assumptions.
2. Extend corridor-descent arguments in `CollatzEmriye_L6_Cantor.lean` against non-corridor transitions (`v2 = 1` and `v2 >= 4`).
3. Keep external Lean problem graphs (such as `collatzgraph`) isolated to standalone `Collatz/P/` proofs while keeping `Collatz–Emriye` seals synchronized.
