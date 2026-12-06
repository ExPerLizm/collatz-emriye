# L6 Open Problem & Audit Status (TR / EN / DE / RU)

- **TR:** L1-L5 katmanlarindaki bulgular ve makine/test dogrulamalari kayit altindadir; ancak L6 kapanisi ve RPF (0.8665) spektral sinirinin tam analitik turetimi acik arastirma problemidir.
- **EN:** Findings across L1-L5 and machine/script verifications are tracked; however, L6 closure and the full analytical derivation of the RPF (0.8665) spectral bound remain open research problems.
- **DE:** Ergebnisse aus L1-L5 sowie Maschinen-/Skriptprüfungen sind erfasst; L6-Abschluss und die vollständige analytische Herleitung der RPF-Schranke (0.8665) bleiben offene Forschungsfragen.
- **RU:** Результаты по L1-L5 и машинные/скриптовые проверки зафиксированы; замыкание L6 и полный аналитический вывод спектральной границы RPF (0.8665) остаются открытыми задачами.
## L6-E1 Audit Note — Corridor Exit & Mod-4 Parity Analysis
- **x = 1 (mod 4):** Direct corridor entry (`3x + 1 = 4 (mod 8)` -> `v_2 >= 2`; pointwise descent `(3x + 1)/4 < x` for `x > 1` in L6-C).
- **x = 3 (mod 4):** Single step gives `T(4k + 3) = (3*(4k + 3) + 1)/2 = 6k + 5` (`v_2 = 1` on that step; `6k + 5 > 4k + 3`).
- **Open L6-E1 question:** Excluding unbounded persistence outside contraction corridors / blocks for arbitrary `n >= 1` across consecutive steps without relying solely on bounded bit-width checks or heuristic frequencies.

## L6-E2 Audit Note — Conditional Measure & Step Dependence (`3/8` Factor)
- **Arithmetic vs. conditional measure:** `mu(E_L) = (3/8)^L` computes a geometric power; proving true contraction across `L` steps requires bounding conditional escape/contraction measures given prior cylinder states (`E_1, ..., E_{L-1}`).
- **Dependence & 2-adic carry:** Consecutive steps share residue/carry structure (`v_2` valuation and mod-16 classes), so independence or uniform `3/8` conditional bound across steps must be explicitly justified rather than assumed from single-step ratios (`{1, 9, 13} mod 16`).
- **Open L6-E2 question:** Proving a rigorous step-by-step conditional upper bound or accounting for exact dependence terms when chaining `L` transitions.

## L6-E3 Audit Note - Zero-Measure Sets & RPF (0.8665) Spectral Bridge
- **Measure-zero nuance:** A decaying cylinder bound does not imply an empty exceptional set; zero-measure or structured subsets still require explicit exclusion of non-converging orbits for all n >= 1.
- **RPF spectral gap vs. essential bound:** Truncated matrix eigenvalues at depths k = 8, 10, 12 (up to 2048 states) measure finite-depth spectral gaps, while r_ess <= 0.8665 (1733/2000) under FC-SPEC-12 remains a stated bound pending an infinite-dimensional operator proof.
- **Open L6-E3 question:** Closing zero-measure/exceptional subsets and proving the analytical bridge from finite-depth RPF matrices to the infinite-dimensional operator bound.

## L6-E Lemma and Test Framework (L6-E1, L6-E2, L6-E3)

### 1. L6-E1 - Corridor Exit and v_2 Accumulation
- **Candidate lemma (L6_E1_CorridorExit):** For odd x = 4k + 3 (k >= 0), v_2(3x + 1) = 1 and T(4k + 3) = 6k + 5. Across r steps x_0, ..., x_{r-1} with T(x_i) = (3x_i + 1) / 2^(v_i), x_r expands via 3^r * x_0 and cumulative 2-adic valuations sum(v_i).
- **Open target:** Excluding unbounded persistence outside contraction corridors/blocks for arbitrary n >= 1 without relying solely on bounded bit-width or selected-m checks.
- **Test plan:** Bounded-bit Z3/SMT search for non-corridor persistence windows and Python 2-adic/carry trajectory loggers on structured/large odd inputs.

### 2. L6-E2 - Conditional Measure and Step Dependence ((3/8)^L)
- **Candidate lemma (L6_E2_ConditionalCylinder):** For cylinder events E_L, measure expansion satisfies mu(E_L) = mu(E_1) * prod_{t=2}^{L} mu(E_t | E_{t-1}). Bounding conditional escape/contraction factors mu(E_t | E_{t-1}) <= rho_t with a controlled bound is required before treating (3/8)^L as a step-independent contraction law.
- **Open target:** Rigorous step-by-step conditional upper bounds or explicit dependence/carry error budgets across L transitions.
- **Test plan:** Exact rational (fractions.Fraction) conditional ratio tracking across depths and Z3/modular checks on consecutive-step carry coupling.

### 3. L6-E3 - Zero-Measure Sets and RPF (0.8665) Bridge
- **Candidate lemma (L6_E3_ZeroMeasure_And_RPF):** Measure zero does not imply an empty set; zero-measure or structured/sparse orbit sets require dedicated exclusion arguments alongside positive-measure contraction. Separately, connect finite-depth truncated RPF matrices P_k (depths k = 8, 10, 12 under FC-SPEC-12) to the infinite-dimensional operator bound r_ess <= 0.8665 (1733/2000) via an explicit approximation/perturbation bound.
- **Open target:** Closing zero-measure/exceptional trajectory classes for all n >= 1 and proving the analytical finite-to-infinite RPF bound bridge.
- **Test plan:** Depth-sweep tracking of |lambda_1(P_k)|, |lambda_2(P_k)|, spectral gap, and margin to 0.8665, plus targeted checks on structured/sparse arithmetic sequences.
