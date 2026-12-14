# Literature Alignment Map — Collatz-Emriye L6-E Gates

Pass date: literature-aligned against published sources (URLs included). Purpose: for each open gate in `L6_OPEN_PROBLEM.md`, give (a) the closest known results, (b) whether the gate is a known-open problem in the literature, (c) lemmas the repo can *cite as proven theorems* instead of re-deriving, and (d) red flags.

---

## Gate L6-E1 — Off-corridor growth / uniform lower bound on `Δ_2(r)`

**Exact gap (restated):** prove a uniform or asymptotic lower bound on accumulated 2-adic valuation `V_r` vs `r·log2(3)` across arbitrary re-entries between `3 (mod 4)` and `1 (mod 4)`, for *all* seeds — i.e., rule out a divergent orbit.

**Closest known results:**

1. **Tao (2019), *Almost all orbits of the Collatz map attain almost bounded values*, Forum of Math. Pi 10, e12.** https://arxiv.org/abs/1909.03562
   - Exact statement: for any function `f(n) → ∞` (however slowly, e.g. `log log log n`), `min_{k} Col^k(n) ≤ f(n)` for a set of `n` of *logarithmic density 1*. So almost all orbits eventually dip below any slowly growing threshold.
   - Method: reduce to the first-passage properties of the "Syracuse random walk" on `Z_2`; key tool is *fine-scale mixing of 2-adic structure*: the parity/valuation vector of length `m` behaves like i.i.d. Bernoulli at scales much finer than `m`, proved via a limiting-equality / stabilization argument ("almost all" in log density lets Tao average over `n mod 2^m` and `n mod 3^k` simultaneously).
   - **How close is this to E1?** Tao's result is essentially E1 "with a logarithmic-density-1 exceptional set and a `f(n)→∞` slack." The precise barrier to a uniform bound: his mixing estimates are statistical, not pointwise. The exceptional set (log density 0) can contain integers whose parity vectors conspire to keep `V_r < r·log2(3)+O(√r)` for all `r` — exactly the `3 (mod 4)` re-entry behavior E1 must kill for *every* seed. Going from log-density-1 to density-1 (natural density) is already beyond the method; going to *all* `n` requires a non-statistical argument, which is the entire difficulty of Collatz. **No published theorem gives a uniform `Δ_2(r)` bound for all seeds; E1 as stated is equivalent to (the divergence half of) Collatz itself.**

2. **Korec (1994), *A density estimate for the 3x+1 problem*, Math. Slovaca 44, 85–89.** https://dml.cz/dmlcz/133225
   - Precise statement (stronger than sometimes cited): for every real `c > log₄3 = 0.79248125…`, the set `{ y : ∃n, Tⁿ(y) < y^c }` has asymptotic density 1. (It is *not* "a positive density constant" — it is full density with a `y^c` drop.)
   - Proof rests on Terras periodicity (parity vector determined by `x mod 2^m`) + central limit count of odd steps. This is the direct published ancestor of the repo's `V_r` vs `r·log2(3)` bookkeeping: `log₄3` is exactly the mean-step contraction threshold the repo writes as `3·2^{-v2_avg} < 1`.
   - **Importable as theorem:** yes — for all density/measure arguments the repo can cite Korec's full-density bound rather than re-deriving CLT-type estimates on valuation sums.

3. **Terras (1976) / Everett (1977).** Terras, *A stopping time problem on the positive integers*, Acta Arith. 30, 241–252 (https://eudml.org/doc/205488); Everett, *Iteration of the number theoretic function f(2n)=n, f(2n+1)=3n+2*, Adv. Math. 25 (1977), 42–45.
   - Terras: (i) parity vector of length `k` is periodic with period `2^k` and each binary vector occurs for exactly one residue class mod `2^k` (the "Terras bijection"); (ii) the set `{n : σ(n) < ∞}` (finite stopping time, i.e. `∃k, T^k(n) < n`) has asymptotic density 1. Everett obtained the same density result independently with a different argument.
   - **Importable as theorem:** the parity-vector bijection and density-1 finite stopping time are fully proven and citable — the repo should cite Terras rather than treat first-return density as a new observation.

**Is E1 known-open?** Yes — a *uniform* bound for all seeds is precisely the divergence half of Collatz (Conway/Brook-field formulation: no unbounded orbit). Known-open, equivalent strength.

**Red flags for E1:**
- The empirical observation that `emp_mult > 0.8665` on finite windows (e.g. `2^24−1`) is *expected* and not evidence against convergence: Korec/Tao say the orbits still drop. A finite-window mean valuation exceeding threshold is a property of the window, not the orbit.
- Any attempt to get uniform bounds from CLT/large-deviation estimates alone is a **known dead end**: parity vectors are not independent across carries for individual seeds; large-deviation bounds only give density statements (this is exactly the Korec approach, and its ceiling is density 1, not all `n`).

---

## Gate L6-E2 — Conditional ratio chains, `(1/2)^L` cylinder scaling, dependence across streaks

**Exact gap:** model coupled transition/carry chains *without* step-independence, giving an unconditional bound on conditional product expansion at all depths.

**Closest known results:**

1. **Bernstein & Lagarias (1996), *The 3x+1 conjugacy map*, Canad. J. Math. 48(6), 1154–1169.** https://arxiv.org/abs/math/9309224
   - Main content: T extended to `Z_2` is topologically conjugate to the 2-adic shift via an explicit conjugacy map `Φ`; the map sending `x` to its infinite parity vector is a bijection `Z_2 → Z_2` (this is the rigorous infinite-depth version of the Terras bijection). They prove the conjugacy map is a homeomorphism and study its analytic continuation (a "q-series" encoding parity vectors; the 3x+1 problem becomes a statement about whether `Φ(Z_2) = Z_2` surjectivity on integers).
   - **Relevance to E2:** the repo's `(1/2)^L` cylinder scaling on `v2(3x+1)=1` sub-corridors and "conditional ratios 5/8, 3/5, 7/12, 5/7" are *finite-cylinder refinements of exactly this parity-vector bijection*. The bijection is proven; what is open is whether the *integer* points in `Z_2` map surjectively — i.e., whether the a priori possible parity-vector sequences containing a non-terminating pattern are actually realized by an integer seed. That is the analytic content of Collatz.
   - **Importable as theorem:** parity-vector ↔ `Z_2` bijection; `2^k` periodicity; conjugacy `T ~ shift`. The repo's cylinder computations should be framed as computations *inside* this known conjugacy, not as a new measure model.

2. **Lagarias (1985), *The 3x+1 problem and its generalizations*, Amer. Math. Monthly 92, 3–23**, and the volume **Lagarias (ed.), *The Ultimate Challenge: The 3x+1 Problem*, AMS 2010** (https://bookstore.ams.org/mbk-78). Surveys all measure/probabilistic approaches: Terras–Everett density, Korec, Applegate–Lagarias density bounds for the inverse tree (`n_k(a)` counts, tree-search method, Math. Comp. 64 (1995), 411–426, https://doi.org/10.1090/S0025-5718-1995-1270612-0), Crandall's heuristic, Krasikov–Lagarias difference-inequality bounds (`#{n ≤ x : orbit reaches 1} > x^{0.84}` — Krasikov & Lagarias, Math. Comp. 72 (2003), 1657–1665).
   - **Importable:** the heuristic model of the parity vector as i.i.d. Bernoulli(1/2) with expected log-drift `log(3)/2 − log(2) < 0` per odd step is the *standard* probabilistic model; the repo's conditional ratios are conditional versions of this and inherit its known limitation: dependence is introduced by carries, and no published work has converted conditional-ratio bounds into an unconditional all-seeds theorem.

**Is E2 known-open?** Yes — modeling carry dependence rigorously enough to close all seeds is open and widely regarded as the hard core. The specific `(1/2)^L` cylinder fact is elementary and already follows from Terras's bijection (the event `v2 = 1` for `L` consecutive odd steps is one residue class mod `2^L`).

**Red flags for E2:**
- Do not present the `(1/2)^L` sub-corridor measure or the variable conditional ratios as new — they are consequences of the Terras/Bernstein–Lagarias bijection. Cite them.
- Beware: conditioned-on-streak ratios being above threshold on finite windows is consistent with known large-deviation behavior; the "break distribution" cannot be upgraded to a theorem without handling the exceptional sequences — which is again the whole problem.

---

## Gate L6-E3 — RPF transfer-operator bridge (`r_ess ≤ 1733/2000`), null families, Alpöge bridge

### E3.1 — Spectral bound

**Closest known results:**

- **Mayer's transfer-operator program.** Dieter Mayer studied operator-theoretic realizations of Collatz-type dynamics in the 1990s: the relevant work is on the *Syracuse/Collatz operator acting on spaces of holomorphic functions* (D. Mayer, "Continued fractions and related transformations" (Ergodic theory, symbolic dynamics and hyperbolic spaces, Oxford UP 1991) for the Gauss-map operator `L_β f(z) = Σ (n+z)^{-2β} f(1/(n+z))`, and subsequent papers by Mayer and collaborators on a Perron–Frobenius-type operator whose eigenfunctions encode Collatz functional equations). Related: **Berg & Meinardus (1994/1995)** functional equations for the Collatz problem in the unit disk, generalized by **Siegel (2021), arXiv:2111.07882** (Collatz-type maps on rings of integers of number fields).
  - **Key published fact:** on `C(X)` (continuous functions) the transfer operator of an expanding Markov map has *essential spectral radius equal to its full spectral radius* — the whole disk is eigenvalues of infinite multiplicity (Collet & Isola, Comm. Math. Phys. 139 (1991), 551–557; https://link.springer.com/article/10.1007/BF02133349). A meaningful `r_ess` bound requires a Banach space with a *compactness/quasi-compactness* property (holomorphic `A∞` spaces à la Mayer, or `C^{r,α}` with the Gundlach–Latushkin formula `r_ess = exp sup_ν {h_ν + λ_ν − (r+α)χ_ν}`, Ergodic Theory Dyn. Syst. 23 (2003)).
  - **Importable as theorem:** quasi-compactness is only available on regularity-restricted spaces; the choice of function space *is* the theorem. The repo's `r_ess ≤ 1733/2000 = 0.8665` is currently a **fixed specification parameter, not a derived bound** — and 0.8665 has no canonical status in the literature (the natural expected value from the heuristic is `3^{1/2}/2 ≈ 0.8660`, the mean geometric step factor; `1733/2000` appears to be a rationalization of this — flag it as such in the docs).
  - For a verified-computation approach to spectral bounds on truncated transfer operators, the relevant methodology literature is rigorously-validated numerics (e.g., discretized Ulam/transfer operators with certified error bounds — Baladi-style), **not** finite-matrix eigenvalue scans: truncation eigenvalues converging does *not* follow from `|λ_2|` oscillations (`0.50→0.24→0.45→0.37`); one needs explicit regularity constants and a DFK/Lasota–Yorke-type inequality.

**Known-open?** Yes. No published work derives an essential-spectral-radius bound for a Collatz transfer operator sufficient to imply convergence; Mayer-type operators encode the problem but bounds on them are themselves unproven conjectures.

### E3.2 — Null families / cycle exclusion

**Closest known results:**

- **Steiner (1977),** *A theorem on the Syracuse problem*, Proc. 7th Manitoba Conf.: no nontrivial 1-cycles.
- **Simons (2004):** no nontrivial 2-cycles.
- **Simons & de Weger, Acta Arith. 117 (2005), 51–70** (https://doi.org/10.4064/aa117-1-3): for every `m` only finitely many m-cycles (after Brox); **no nontrivial m-cycles for m ≤ 68** (version 1.44, 2010: m ≤ 75). Full PDF: https://deweger.net/papers/[35]SidW-3n+1-ActaArith[2005].pdf
- **Hercher (2023), J. Integer Seq. 26, Art. 23.3.5** (https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher3.html): no nontrivial m-cycles for `m ≤ 91`. ⚠️ *Norfleet reported an error in Theorem 21; Hercher issued a corrigendum (June 2026, on the JIS page) repairing it — cite with the corrigendum.*
- **Eliahou (1993),** *The 3x+1 problem: new lower bounds on nontrivial cycle lengths*, Discrete Math. 118, 45–56: cycle length must be a convergent denominator `q_i` of `log₂3`; combined with the `x_min > 2^71` verification bound (Barina 2025), any nontrivial cycle has length ≥ **355,504,839,929** (per Barina's paper, J. Supercomput. 81, Art. 810, 2025; https://doi.org/10.1007/s11227-025-07337-0).
- **Sinai's work:** Ya. Sinai, *Statistical (3x+1) problem*, Comm. Pure Appl. Math. 56 (2003), 1016–1028 — ergodicity of the 2-adic extension; and Kontorovich–Sinai, *Structure theorem for (d,g,h)-maps*, Bull. Braz. Math. Soc. 33 (2002), which reduces the conjecture to checking one of finitely many "undetermined" cases after `x0` is large enough — a *conditional* closure framework, not a theorem.

**What this means for the repo's null families (`2^a−1`, `2^a+1`, `2^a−3`):**
- `2^a − 1` (Mersenne seeds): the run of `a` consecutive `v2(3x+1) ≥ 2` events is a *known, elementary* phenomenon — these are the numbers with maximal initial streaks; no literature assigns them exceptional danger, and their eventual contraction is part of Terras density.
- Excluding "zero-measure arithmetic families" from cycles: the *entire* cycle-exclusion literature (Steiner → Simons–de Weger → Hercher) works via the single equation `2^{K+L} = ∏(3 + 1/x_i)` / diophantine bounds on `Λ = (K+L)log2 − K log3` using Rhin's lower bound for `|x log2 + y log3|`. **This machinery is importable wholesale** — any claimed cycle (including one constrained to a Mersenne-like family) must satisfy these transcendence bounds. The repo should reuse the m-cycle framework rather than family-by-family stress tests.
- **Red flag:** stress-testing `2^a ± c` empirically cannot exclude cycles or divergent orbits even heuristically beyond what Korec/Tao already say; the rigorous route is diophantine (m-cycle bounds) not empirical.

### E3.3 — "Alpöge bridge" (`ExoticFourSphere`, `ZilberPinkHeights`)

**Verification result: NO published connection exists.** Levent Alpöge's publication record (arXiv author page: https://arxiv.org/a/alpoge_l_1) contains work on integral/rational points on curves, arithmetic statistics, effective Mordell (with Brian Lawrence, "Conditional algorithmic Mordell", arXiv:2408.11653), Selmer-group averages — **nothing on Collatz or Collatz-adjacent dynamical systems**. The closest genuine literature connection between arithmetic geometry and Collatz-type dynamics is Siegel's functional-equation paper (arXiv:2111.07882) and Meinardus–Berg; Zilber–Pink-style unlikely-intersection and height machinery has **not** been applied to Collatz in any refereed or arXiv source found.
- **Conclusion:** `ExoticFourSphere` and `ZilberPinkHeights` are **project-internal constructs**. This is not automatically bad, but the roadmap's requirement ("clarify exact mathematical hypotheses whenever these bridges are invoked") must be upgraded: currently the naming suggests external authority that does not exist. Recommend either (a) renaming to make internal status explicit, or (b) writing down the precise conjectural bridge (e.g., "cycles = integral points on variety X; bound via height Y") so reviewers can judge it.

---

## Cross-cutting: frontier status 2020–2025

| Result | Status |
|---|---|
| Barina (J. Supercomput. 2025) | all `n < 2^71` verified to reach 1 → any counterexample orbit/cycle has `x_min > 2^71` |
| Hercher (JIS 2023 + 2026 corrigendum) | no nontrivial m-cycles for `m ≤ 91` |
| Simons–de Weger v1.44 | no nontrivial m-cycles `m ≤ 75` |
| Tao (2019/2022) | `min orbit ≤ f(n)`, f→∞ arbitrary, log-density-1 |
| Korec (1994) | `T^k(y) < y^c`, c > log₄3, density 1 |
| Krasikov–Lagarias (2003) | `#{n≤x reaching 1} ≫ x^{0.84}` |
| Eliahou + Barina | nontrivial cycle length > 3.55·10^{11} |
| Yolcu–Aaronson–Heule (2021) | Collatz as string-rewriting; automated termination proving — alternative formal target, already cited by repo |

**Nothing between 2020–2025 changes the open status of any L6-E gate.** Tao's blog (terrytao.wordpress.com, "almost all Collatz orbits attain almost bounded values") explicitly states the method cannot reach density-1-uniform bounds.

---

## Consolidated Red-Flag List

1. **`r_ess ≤ 0.8665` is a parameter, not a theorem** — and numerically suspiciously close to `√3/2 ≈ 0.8660`, the mean heuristic step factor; if intended as the heuristic value, label it; a distinct claimed bound needs a Lasota–Yorke/DFK argument on a specified space.
2. **E1-uniform ≡ divergence-half of Collatz**: presenting it as a sub-gap risks understating equivalence. The repo's own wording is honest, but any lemma chain claiming to close E1 unconditionally *is* a Collatz proof and should be audited as one.
3. **Parity-vector/cylinder measure facts are Terras (1976) theorems** — cite, don't re-derive.
4. **Finite-window `emp_mult > 0.8665` on `2^a−1` seeds is expected** (maximal streaks); not a counter-signal.
5. **Alpöge/ZilberPink/ExoticFourSphere: internal naming; no literature basis found.** Disclose.
6. **Transfer-operator truncation:** finite `k` eigenvalue oscillation proves nothing about `r_ess` of the infinite operator; needed: explicit function space + quasi-compactness estimate (Mayer-style `A∞` spaces are the proven-compact precedent; `C(X)` provably fails — Collet–Isola).
7. **m-cycle machinery (Rhin bounds, Eliahou denominators, Hercher m≤91)** already excludes huge families of cycles; the repo's null-family program should plug into this framework for rigor.
8. Korec's constant is `log₄3 = 0.7925` on the *power* `y^c` — cite precisely; it is frequently misquoted.
