# Collatz–Emriye v6.8 — L6 Open Problem & Closure Roadmap

This document records the exact analytic and formal gaps separating the verified **Collatz–Emriye** framework (`CollatzEmriye_L6_B.lean`, `lean/CollatzEmriye_L6_E_Bridge.lean`, `lean/CollatzEmriye_L6_B_Implications.lean`, `lean/CollatzEmriye_L6_Cantor_Ext.lean`, `verify_l6_e_gates.py`, `audit_l6_modules.py`, `index.html`) from a complete proof of the general Collatz (`3n + 1`) conjecture.

## Status Summary
- **Verified / Sealed:** Local 2-adic mechanics, Mersenne tail collapse (`L5.5`), mod-16 partition / pointwise corridor descent (`L6-B` / `L6-C` with `code_sorry=0` across 9 Lean files), zero-float / rational gate scripts (`verify_l6_e_gates.py`), static audit (`audit_l6_modules.py`), and `SHA256SUMS.txt` / `LEDGER.md` integrity seals.
- **Open / Unproved:** Global `L6` closure, full exclusion of zero-measure exceptional families, general infinite-step analytic bounds on conditional transitions, and the infinite-dimensional transfer-operator bridge (`r_ess <= 1733/2000 = 0.8665`).

---

## 1. Gate `L6-E1`: Off-Corridor Growth, Return Frequency & Drift (`Δ_2(r)`)
- **What is verified locally:**
  - For `x > 1` with `x ≡ 1 (mod 4)`, `(3x + 1)/4 < x` holds strictly (`CollatzEmriye_L6_Cantor.lean`).
  - Every `m >= 2` Mersenne tail `K * 2^(m+1) + 2^m - 1` collapses in `m - 1` steps to `1 (mod 4)` with zero carry leakage (`CollatzEmriye_L5_5.lean`).
- **Exact logical gap:** Entering `1 (mod 4)` yields a single-step drop, but the resulting odd iterate can re-enter `3 (mod 4)` (`4k + 3 -> 6k + 5` climb). Showing that individual `v2 = 1` runs terminate does not by itself prove that cumulative contraction across corridor visits outweighs cumulative off-corridor expansion.
- **Required theorem:** Prove a uniform/asymptotic lower bound on long-window 2-adic valuation accumulation `V_r` (equivalently, an asymptotic lower bound on `Δ_2(r) = V_r - r * log2(3)`) across arbitrary re-entries between `3 (mod 4)` and `1 (mod 4)` so unbounded growth is ruled out for all positive odd seeds.

## 2. Gate `L6-E2`: Conditional Ratio Chain, Streak Break Regimes & `(1/2)^L` Scale
- **What is observed:**
  - The legacy fixed `(3/8)^L` escape claim is retired.
  - `verify_l6_e_gates.py` tracks variable conditional ratios (`5/8`, `3/5`, `7/12`, `5/7`), `(1/2)^L` cylinder scaling on the `v2(3x + 1) = 1` sub-corridor, `v2 = 1` streak depth counts (`ge2`, `ge3`, `ge5`), and explicit streak-exit distributions (`break_all` and `break_ge3` split by `v2 in {2,3}`, `v2 >= 4`, and `{1, 9, 13} mod 16` hits).
  - Empirical finding: Even when `streak >= 3` runs terminate with `v2 >= 4` bursts and `{1, 9, 13} mod 16` hits (e.g. `703`, `937`), finite-orbit mean valuation (`1.7419`–`1.7460`) can still yield `3 * 2^(-v2_avg) > 0.8665`. Thus, observing streak breaks does not by itself prove asymptotic contraction.
- **Required theorem:** Model coupled transition/carry chains without assuming step-by-step independence, proving an unconditional upper bound on conditional product expansion across all depths and trajectories.

## 3. Gate `L6-E3`: Truncation-to-Operator RPF Bridge (`1733/2000`), Null Families & Alpöge Bridge
- **What is observed:**
  - Finite truncation profiles (`k = 8, 16, 24, 32, 48, 64, 128, 256, 512`) and null-family stress tests (`2^a - 1`, `2^a + 1`, `2^a - 3` for `a in {5, 8, 12, 16, 20, 24}`) show that finite-orbit empirical multipliers `3 * 2^(-v2_avg)` can remain above `0.8665` even when long `v2 = 1` streaks and `v2 >= 4` bursts occur—for instance `2^24 - 1` (`16777215`, `174` steps, `max_streak=23`, `break_ge3=[23:6, ge4:5]`, `emp_mult=0.908038`, `vs_rpf=+0.041538`), `2^5 - 1` (`31`, `emp_mult=0.911942`, `vs_rpf=+0.045442`), and `2^8 + 1` (`257`, `emp_mult=0.877965`, `vs_rpf=+0.011465`), while `2^24 - 3` (`16777213`, `emp_mult=0.857152`, `vs_rpf=-0.009348`) sits just below `0.8665`.
  - Alpöge bridge components (`ExoticFourSphere` and the 42-file `ZilberPinkHeights` collection) provide structural and zero-float links toward the `L6` threshold, without replacing an analytic operator proof.
- **Required theorem:**
  1. Establish the Ruelle–Perron–Frobenius (RPF) essential spectral radius bound `r_ess(P) <= 1733/2000 (0.8665)` on an explicit function/Banach space and bound the truncation error between finite `k`-level approximations and the infinite-dimensional operator.
  2. Explicitly exclude zero-measure arithmetic/structural families (`2^a - 1`, `2^a + 1`, `2^a - 3`, and resonant sub-families) from generating non-trivial cycles or escaping orbits.
  3. Clarify exact mathematical hypotheses whenever geometric or arithmetic-geometry bridges (`ExoticFourSphere`, `ZilberPinkHeights`) are invoked.

---

## Next Engineering & Proof Steps
1. Keep `CollatzEmriye_L6_B.lean` open obligations explicit (`4` axioms) while keeping all `9` Lean files at `code_sorry=0`.
2. Isolate the exact carry-dependence invariant needed to bound `Δ_2(r)` across repeated `3 (mod 4) <-> 1 (mod 4)` transitions (`L6-E1` / `L6-E2`).
3. Keep external Lean problem graphs isolated to standalone files while maintaining synchronized `LEDGER.md` and `SHA256SUMS.txt` seals.
