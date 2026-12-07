# L6 Open Problem & Audit Status (TR / EN / DE / RU)

- **TR:** L1-L5 katmanlarindaki bulgular ve makine/test dogrulamalari kayit altindadir; `CollatzEmriye_L6_B.lean` saf Lean 4 cekirdeginde `0 sorry` ve `sorryAx` olmadan derlenmektedir. Ancak L6 kapanisi, `L6-E1/E2/E3` sinirlari ve RPF (`1733/2000` / `0.8665`) spektral sinirinin sonsuz boyutlu operator koprusu acik arastirma problemidir.
- **EN:** Findings across L1-L5 and machine/script verifications are recorded; `CollatzEmriye_L6_B.lean` compiles in pure Lean 4 with `0 sorry` and no `sorryAx`. However, L6 closure, the `L6-E1/E2/E3` boundaries, and the infinite-dimensional operator bridge for the RPF (`1733/2000` / `0.8665`) spectral bound remain open research problems.
- **DE:** Ergebnisse aus L1-L5 sowie Skript-/Maschinenprüfungen sind erfasst; `CollatzEmriye_L6_B.lean` kompiliert im reinen Lean-4-Kern mit `0 sorry` und ohne `sorryAx`. L6-Abschluss, die Grenzen `L6-E1/E2/E3` sowie die analytische Operatorbrücke für die RPF-Schranke (`1733/2000` / `0.8665`) bleiben offene Forschungsfragen.
- **RU:** Результаты по L1-L5 и проверки зафиксированы; `CollatzEmriye_L6_B.lean` собирается в чистом ядре Lean 4 с `0 sorry` и без `sorryAx`. Замыкание L6, границы `L6-E1/E2/E3` и переход к бесконечномерному оператору для границы RPF (`1733/2000` / `0.8665`) остаются открытыми задачами.

## Lean 4 Alignment (`CollatzEmriye_L6_B.lean`)
- **Provable core (`0 sorry`, no `sorryAx`):** `conditionalProduct_zero`, `foldRatMul_nil`, `v2EqOneMeasure_one_def`, `rpf_essential_bound_fraction_def`, `syracuse_contraction_witness_m3_v5` (`3^3 < 2^5`), and `block_energy_threshold_gap_m2_v2` (`2^(2+2) < 3^(2+1)`).
- **Explicit open boundaries:**
  - `l6_e1_no_unbounded_off_corridor_growth` (`L6-E1`)
  - `l6_e2_rigorous_conditional_upper_bound` (`L6-E2`)
  - `l6_e3_zero_measure_exceptions_excluded` (`L6-E3` Part A)
  - `l6_e3_rpf_infinite_operator_bridge` (`L6-E3` Part B — `1733/2000` / `0.8665`)

## L6-E1 Audit Note — Corridor Exit & Mod-4 Parity Analysis
- **x = 1 (mod 4):** Direct corridor entry (`3x + 1 = 4 (mod 8)` -> `v_2 >= 2`; pointwise descent `(3x + 1)/4 < x` for `x > 1` in L6-C).
- **x = 3 (mod 4):** Single step gives `T(4k + 3) = (3*(4k + 3) + 1)/2 = 6k + 5` (`v_2 = 1` on that step; `6k + 5 > 4k + 3`).
- **Open L6-E1 question (`l6_e1_no_unbounded_off_corridor_growth`):** Excluding unbounded persistence outside contraction corridors / blocks for arbitrary `n >= 1` across consecutive steps without relying solely on bounded bit-width checks or heuristic frequencies.

## L6-E2 Audit Note — Conditional Measure & Step Dependence (`3/8` Factor)
- **Arithmetic vs. conditional measure:** `mu(E_L) = (3/8)^L` is not a valid upper bound on escape cylinders; the `v_2(3x+1) = 1` (`x == 3 mod 4`) sub-corridor has exact cylinder measure `(1/2)^L` (step ratio `1/2`).
- **Dependence & 2-adic carry:** Avoiding `{1, 9, 13} (mod 16)` (`F_L`) gives exact measures `5/8, 3/8, 7/32, 5/32, 5/64, 27/512` for `L = 1..6` and conditional ratios `5/8, 3/5, 7/12, 5/7, 1/2, 27/40`, with `L = 4` (`5/7`) and `L = 6` (`27/40`) exceeding single-step `5/8`.
- **Open L6-E2 question (`l6_e2_rigorous_conditional_upper_bound`):** Proving a rigorous step-by-step conditional upper bound or accounting for exact dependence/carry terms across `L` transitions.

## L6-E3 Audit Note — Zero-Measure Sets & RPF (`1733/2000` / `0.8665`) Spectral Bridge
- **Measure-zero nuance:** A decaying cylinder bound does not imply an empty exceptional set; zero-measure or structured subsets still require explicit exclusion of non-converging orbits for all `n >= 1`.
- **RPF spectral gap vs. essential bound:** Truncated matrix second-eigenvalue estimates oscillate across depths (`k=6: 0.504147`, `k=8: 0.244191`, `k=10: 0.452347`, `k=12: 0.366346`), while `r_ess <= 1733/2000` (`0.8665`) remains an open infinite-dimensional operator bridge (`l6_e3_rpf_infinite_operator_bridge`).
- **Open L6-E3 questions:** Closing zero-measure/exceptional subsets (`l6_e3_zero_measure_exceptions_excluded`) and proving the analytical bridge from finite-depth RPF matrices to `r_ess <= 1733/2000` (`l6_e3_rpf_infinite_operator_bridge`).

## Empirical & Symbolic Audit Findings (L6-E1, L6-E2, L6-E3)
- **L6-E1 (`test_l6_e1_corridor_2.py`):** Bounded 64-bit Z3 checks confirm constructive `2^(2m+1) - 1` witnesses (`x0 = 7, 31, 127, 511` for `r = 2, 4, 6, 8`, verified exact in arbitrary-precision Python `int`). Peak excursion (`max_x/seed = 113.9630` at `seed = 27`, `streak = 5`) decouples from raw consecutive `3 (mod 4)` length (`streak = 9` at `seed = 1023`, `max_x/seed = 38.4800`).
- **L6-E2 (`test_l6_e2_conditional.py`, `test_l6_e2_mod16.py`):**
  1. Exact cylinder measure for staying in `v_2(3x+1) = 1` (`x == 3 mod 4`) for `L` steps is `(1/2)^L` (conditional ratio `1/2`), strictly larger than `(3/8)^L`.
  2. Avoiding `{1, 9, 13} mod 16` (`F_L`) yields exact rational measures `5/8, 3/8, 7/32, 5/32, 5/64, 27/512` for `L = 1..6`, with conditional ratios `5/8, 3/5, 7/12, 5/7, 1/2, 27/40` exceeding `5/8` at `L = 4` (`5/7`) and `L = 6` (`27/40`), disproving step-independence.
- **L6-E3 (`test_l6_e3_rpf_and_nullset.py`):**
  1. Zero-measure structured families (`2^a - 1`, `2^a + 1`, `2^a - 3` up to `a = 21`) converge in finite tests (peak `3994.84x` at `2097151`) but require dedicated infinite-family exclusion beyond measure arguments.
  2. Truncated odd-residue RPF/Markov second-eigenvalue estimates oscillate across depths (`k=6: 0.504147`, `k=8: 0.244191`, `k=10: 0.452347`, `k=12: 0.366346`), confirming that finite-depth margins below `0.8665` (`1733/2000`) do not substitute for an analytical finite-to-infinite operator bridge.

## L6-B Remodel & Corridor Measure Findings (`l6_b_remodel.py`)
- Mod-16 split confirmed: `x == 1 (mod 4)` classes `{1, 5, 9, 13}` yield `v_2 in {2, 3}` at rate `3/4` inside the corridor (`3/8` across all odd residues) and `v_2 >= 4` at rate `1/4`.
- Conditional corridor measure `mu(C_L)` (`1/2, 3/8, 5/16, 7/32, 5/32, 7/64` for `L=1..6`) diverges from naive `(3/4)^L`; repeated `v_2 >= 4` measure `mu(D_L)` is `1/4` at `L=1` and `0` for `L=2..6` in the `2^(L+2)` cylinder check.
- `L6-D` contraction condition `3^(m+1) < 2^(m+v2_sum)` holds on `500/2000` (`m=1`), `1500/2000` (`m=2`), `1750/2000` (`m=3`), and `2000/2000` (`m=4..6`) odd seeds in the sample window; general `n >= 1` / asymptotic closure remains open.

## L6-D True Syracuse Contraction (`3^m < 2^v_sum`) on Structured Zero-Measure Families (`test_l6_d_nullset_energy.py`)
- Corrected `3^m < 2^v_sum` aligns with `first_cur < seed` across all tested terms: on `2^a - 1` (`a = 5..21` odd), both trigger at the same step (`35` for `31`, `9` for `127`, `11` for `511`, `63` for `131071` with `peak/seed = 3994.84`).
- On `2^a + 1` (`a = 4..20` even) and `2^a - 3` (`a = 5..21` odd), `first_m(3^m < 2^v_sum) = 1` and `first_cur < seed = 1` hold on the first odd step, while subsequent excursions still reach `peak/seed = 11.97` (`257`) and `998.71` (`524285`); general `a -> inf` closure remains open.
