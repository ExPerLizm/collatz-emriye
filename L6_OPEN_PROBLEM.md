# Collatz–Emriye v6.8 — L6 Open Problem & Closure Roadmap

This document records the exact analytic and formal gaps separating the verified **Collatz–Emriye** framework (`CollatzEmriye_L6_B.lean`, `lean/CollatzEmriye_L6_E_Bridge.lean`, `lean/CollatzEmriye_L6_B_Implications.lean`, `lean/CollatzEmriye_L6_Cantor_Ext.lean`, `verify_l6_e_gates.py`, `audit_l6_modules.py`, `index.html`) from a complete proof of the general Collatz (`3n + 1`) conjecture.

## Status Summary
- **Verified / Sealed:** Local 2-adic mechanics, Mersenne tail collapse (`L5.5`), mod-16 partition / pointwise corridor descent (`L6-B` / `L6-C`), plus the `work/` campaign layer — streak cylinder theorem ∀L, carry/re-entry chain, full LTE (both parities), Everett bijection (both directions), mod-512 sieve, capstone equivalence, Z2 streams — `code_sorry=0` across 17 Lean files; zero-float / rational gate scripts (`verify_l6_e_gates.py`), static audit (`audit_l6_modules.py`), and `SHA256SUMS.txt` / `LEDGER.md` integrity seals.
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

## 3. Gate `L6-E3`: Truncation-to-Operator RPF Bridge (`1733/2000`), Null Families & Emriye Bridge
- **What is observed:**
  - Finite truncation profiles (`k = 8, 16, 24, 32, 48, 64, 128, 256, 512`) and null-family stress tests (`2^a - 1`, `2^a + 1`, `2^a - 3` for `a in {5, 8, 12, 16, 20, 24}`) show that finite-orbit empirical multipliers `3 * 2^(-v2_avg)` can remain above `0.8665` even when long `v2 = 1` streaks and `v2 >= 4` bursts occur—for instance `2^24 - 1` (`16777215`, `174` steps, `max_streak=23`, `break_ge3=[23:6, ge4:5]`, `emp_mult=0.908038`, `vs_rpf=+0.041538`), `2^5 - 1` (`31`, `emp_mult=0.911942`, `vs_rpf=+0.045442`), and `2^8 + 1` (`257`, `emp_mult=0.877965`, `vs_rpf=+0.011465`), while `2^24 - 3` (`16777213`, `emp_mult=0.857152`, `vs_rpf=-0.009348`) sits just below `0.8665`.
  - Emriye bridge components (`ExoticFourSphere` and the `ZilberPinkHeights` collection — external references, not present in this repo; see `work/REFEREE_AUDIT.md`) provide structural and zero-float links toward the `L6` threshold, without replacing an analytic operator proof. Per the referee audit the bridge currently contributes no verified Collatz content; `lean/CollatzConditionalBridges.lean` has been rebuilt on proved `work/` lemmas only.
- **Required theorem:**
  1. Establish the Ruelle–Perron–Frobenius (RPF) essential spectral radius bound `r_ess(P) <= 1733/2000 (0.8665)` on an explicit function/Banach space and bound the truncation error between finite `k`-level approximations and the infinite-dimensional operator.
  2. Explicitly exclude zero-measure arithmetic/structural families (`2^a - 1`, `2^a + 1`, `2^a - 3`, and resonant sub-families) from generating non-trivial cycles or escaping orbits.
  3. Clarify exact mathematical hypotheses whenever geometric or arithmetic-geometry bridges (`ExoticFourSphere`, `ZilberPinkHeights`) are invoked.

---

## Next Engineering & Proof Steps
1. Keep `CollatzEmriye_L6_B.lean` open obligations explicit (`4` axioms) while keeping all `17` Lean files at `code_sorry=0`.
2. Isolate the exact carry-dependence invariant needed to bound `Δ_2(r)` across repeated `3 (mod 4) <-> 1 (mod 4)` transitions (`L6-E1` / `L6-E2`).
3. Keep external Lean problem graphs isolated to standalone files while maintaining synchronized `LEDGER.md` and `SHA256SUMS.txt` seals.

---

## 2026-12-14 — 2-Adic Streak Campaign (work/ artifacts)

### Proven (Lean 4.36.0, 0 sorry, compiled clean + exhaustive check 2^20)
- **Streak cylinder lemma** (`work/L6_streak_2adic.lean`, `work/STREAK_LEMMA.md`):
  - `v2(3x+1)=1` climb streak of length `>= L` ⟺ `x ≡ -1 (mod 2^{L+1})` (two classes mod `2^{L+2}`).
  - Exactly `L` ⟺ `x ≡ 2^{L+1}-1 (mod 2^{L+2})`; exact streak at odd `x` is `v2(x+1) - 1`.
  - Scaled identity `2^L (h^L(x) + 1) = 3^L (x + 1)` proved by general induction (`iterate_scaled`); division corollary `iterate_division` machine-checked.
  - Symbolic unbounded-`x` cylinders for `L=1..6` and exact cylinders `L=1..5` are Lean theorems; **the all-`L` equivalence `streak_iff_dvd` is also proved in Lean** (`verify_streak_2adic.py` PASS: 524288 odd seeds).
  - Exact valuation partition: `v2(3x+1) = t ⟺ x ≡ 3^{-1}(2^t - 1) (mod 2^{t+1})` (`work/E1_v2streak_analysis.md`, `work/verify_E1_v2streak.py` PASS).

### Refuted — E1 uniform form is FALSE (must be restated in a.e./density form)
- Post-streak valuation: `3 x_L + 1 = 2(3^{L+1} u - 1)` with `x+1 = 2^{L+1} u`, `u` odd ⇒ `v2 ≥ 2` but **geometric O(1), independent of L** — no forced amortization exists.
- Explicit counterexamples: `L` even, `u=1` (`x = 2^{L+1} - 1`) forces post-streak `v2 = 2`, net block multiplier `3^{L+1}/2^{L+2} → ∞` (`L=10, x=2047`: ~43× in 11 steps; `L=32`: ~3.2·10^5×). A uniform trajectory-wise `Δ_2(r) > 0` cannot hold (`work/E1_amortized_bound.md`, `work/verify_streak_discharge.py` ALL CHECKS PASSED).
- Consequence: `L6-E1` survives only as the **measure/density** version — escape set `{sup h^n(x)=∞}` has 2-adic measure zero via Borel–Cantelli over the exact `2^{-L}` streak cylinders, contingent on the Bernstein–Lagarias shift conjugacy.

### E2 resolved at the a.e. level; residual = pointwise equidistribution
- Under Haar measure, valuations `v2(3x_k+1)` are **exactly i.i.d. geometric** `P(v=j)=2^{-j}` given ANY history (`work/E2_parity_conjugacy.md`). Observed `5/8, 3/5, 7/12, 5/7` fluctuations are (a) exact arithmetic conditioning (`x≡3 mod 4 ⇒ v2=1`, corridor classes ⇒ `v2≠1`) and (b) survival bias — not true non-independence.
- Cramér LDP: `P(v̄_L < c) ≤ exp(-L·I(c))`, `I(c) = c·ln(2(c-1)/c) - ln(c-1)`; `I(log₂3) ≈ 0.0549` — recovers Terras/Tao-level "almost all" contraction.
- Remaining gap (now precise): pointwise equidistribution of `T^k(x) mod 2^j` for a specific integer seed = normality-type statement about the parity vector `Q(n)`; this is exactly the open core of Collatz divergence.

### E3 audit verdict — 0.8665 is underivable as stated; recommend replacement
- `verify_l6_spectral.py`'s truncated matrix is an ad-hoc cylinder-smeared pushforward, **not** a Galerkin truncation of a Banach-space operator; `λ₁ = 0.546920` equals i.i.d.-model pressure `1/(2^{3/2}-1)` to 4 decimals. On the natural space `L²(Z₂)` the Koopman/PF operator is **unitary, `r_ess = 1`** (Haar-preserving conjugacy) — the gate as literally stated is false on the natural space and circular on weighted ones (`work/E3_rpf_bridge_assessment.md`).
- Recommendation: drop `1733/2000`; adopt pressure `p(s) = 1/(2^{s+1}-1)` and the `3/4` a.e. multiplier, or restate E3 as the provable stochastic-surrogate theorem with `O(2^{-αk})` Hölder truncation bounds (Slipantschuk/Bandtlow–Just rigorous-numerics methodology).
- E3a cycle exclusion is **importable from literature**: Steiner 1977 (no 1-cycles), Simons–de Weger 2005 (no m-cycles, m ≤ 75), Hercher 2023 (+2026 corrigendum, m ≤ 91), Eliahou/Barina `2^71` ⇒ nontrivial cycle length > 3.55·10^11 (`work/LITERATURE_MAP.md`).
- Naming flag: `ExoticFourSphere` / `ZilberPinkHeights` / "Emriye bridge" are **project-internal** (renamed from "Alpöge" to Emriye bridge, 2026-12-14); no published external work connects to Collatz — the conjectural link must be stated explicitly.

---

## 2026-12-15 — Exact-Valuation Chain & mod-128 Sieve (work/ artifacts)

### Proven (Lean 4 core, 0 sorry)
- **`work/chain_structure.lean`** — the (*) system as a Lean object: `orbit_chain_exact` gives `2^{C_j}·u_j = 3^{A_j}·u_0 + B_j` UNCONDITIONALLY for every odd positive seed (re-encoding of the orbit, no divergence hypothesis). `exact_valuation`: `v2(3^{A_{j+1}}u_0+B_{j+1}) = C_{j+1}` exactly. `density_bound`: `3^{A_j} ≤ u_j·2^{C_j}`. `repay_dichotomy`: `v ≤ L+2` OR single exceptional class `3^{L+1}u ≡ 1 (mod 2^{L+2})`. `cylinder_unique`: `u_0` pinned to a unique class mod `2^{C_j}`. LTE odd case `v2(3^n−1)=1` for n odd.
- **`work/minimal_counterexample.lean`** — sieve now reaches **mod 512**: `minimal_mod512` (38 survivor classes; no lifts die at mod 512 — descent needs `3^o < 512`, i.e. ≤5 odd steps, all survivors take ≥6). Earlier: `minimal_mod256` (19 classes), `minimal_mod128` (13 classes).
- **`work/everett_bijection.lean`** — full bijection both directions: `everett_bijection` (length-k parity word determines `x mod 2^k`) and `everett_surj` (every word realized).
- **`work/periodicity_core.lean`** — capstone `periodEqOfDivergence_proved`: `orbitUnbounded x ↔ ¬ eventuallyPeriodic (wordBit x)`, plus trichotomy `periodic word ⟺ orbitReturns ⟺ orbitBounded`.
- **`work/z2_streams.lean`** — Z2 as compatible residue streams; `exists_z2_of_bits` (every bit sequence is a parity word of some z ∈ ℤ₂); `parityWordPrefix` + `cstepMod` well-definedness.
- **`work/p1_obligations.lean`** — quantified gates `P1 ⟺ P1' ⟺ P1''` and the exact reduction `CollatzConjecture ⟸ P1 ∧ P2`, conversely `Collatz ⟹ P1`.

### Open core (unchanged, now sharper)
- Divergence ⟺ infinite consistent (*) system on one `u_0 ∈ ℕ` ⟺ `ρ_par ∈ ℤ₂ \ ℕ` (Bernstein–Lagarias parity 2-adic irrational). All 2-adic obstructions are vacuous — every finite block word is realized; the wall is purely archimedean.
- Gates since closed: LTE even case `v2(3^n−1)=2+v2 n` (`v2_three_pow_sub_one_even`), mod-256/512 sieves, `PadicLogBound` hypothesis section (never axiom), Everett surjectivity. Remaining leads: `OnesDensityBound` (López–Stoll: divergent orbit's parity word must have ones-density exactly log₃2), `DubickasComplexity` (>1.7095·L), `ShadowHeightBound` — see `work/BL_LITERATURE_2026.md`.

---

## 2026-12-15 — Capstone + what is NOT proved (scope audit)

### Proved in Lean (`work/periodicity_core.lean`, 0 sorry)
- **`periodEqOfDivergence_proved`**: `orbitUnbounded x ↔ ¬ eventuallyPeriodic (wordBit x)` — an unbounded orbit iff the parity word is not eventually periodic. Both directions machine-checked (Everett injectivity on infinite words + core-only pigeonhole).
- Supporting: `wordBit_injective`, `word_periodic_iff_return`, `word_periodic_iff_bounded`, `iterate_word_identity`, `return_affine_identity`.

### Explicitly NOT proved (referee correction)
- `orbitUnbounded` means **values unbounded**, NOT "converges to +∞". For ℕ orbits the dichotomy is bounded (finite range ⇒ eventually periodic orbit ⇒ bounded) vs unbounded — so `orbitUnbounded` IS the correct notion of Collatz divergence. Documented in-file.
- **The bridge to the Bernstein–Lagarias Periodicity Conjecture is a literature correspondence, not a formal theorem.** BL's conjecture states `Q∞(Q_odd ∩ ℤ₂) ⊆ Q_odd` for the 2-adic parity conjugacy Q∞; our theorem is the ℕ-level reduction `unbounded ↔ non-periodic word`. Literature (Bernstein–Lagarias CJM 1996, §4) states the conjecture implies no divergent integer trajectories — i.e., our proved equivalence is the Nat-restriction of their conjecture's content. Formalizing `Q∞ : ℤ₂ → ℤ₂` itself requires p-adic infrastructure we deliberately avoid; the correspondence is cited, not claimed as Lean-proved.
- Excluding `ρ ∈ ℕ₊` remains the open core; nothing here claims progress on it.

---

## 2026-12-15 — Smallest Missing Proposition (sharpened open core)

With every proved layer combined, the entire Collatz conjecture reduces to **two** propositions:

**P1 (aperiodicity exclusion):** `∀ x : ℕ, orbitUnbounded x → False`
Equivalently: `∀ x, eventuallyPeriodic (wordBit x)` — *no positive integer has a non-eventually-periodic Collatz parity word.* This is the Nat-restriction of the Bernstein–Lagarias Periodicity Conjecture (CJM 1996, Thm 5.4 context); proved equivalent to divergence-exclusion via `periodEqOfDivergence_proved`. Cannot be attacked by density/Baker/p-adic tools (audit: structurally impossible — they bound measure or closed Diophantine systems only).

**P2 (nontrivial-cycle exclusion):** `∀ x N P, orbitReturns-style return with N,P>0 → orbit reaches 1`
Bounded orbits are eventually periodic (proved); periodic orbits on ℕ are cycles. Cycle-free is partial in literature (Steiner 1-cycles, Simons–de Weger ≤75, Hercher ≤91, Eliahou/Barina 2^71); our Lean files prove no odd 1-/2-cycles. Full cycle exclusion = separate open problem, NOT implied by P1.

**Sharpened reformulation of P1 (for attack):** a counterexample yields `u_0 ∈ ℕ` satisfying `v2(3^{A_j}u_0+B_j)=C_j` for all j with `Σ D_j → −∞` (DIVERGENCE_STRUCTURE.md). The smallest missing lemma is therefore: **the infinite exact-valuation system has no positive-integer solution with total drift −∞**. Every finite prefix is solvable (cylinder_unique); only the archimedean accumulation fails — stated as a ∀-statement over block sequences, no 2-adic obstruction exists.

No tool currently known to literature or this project breaks P1; this is the honest minimal form.
