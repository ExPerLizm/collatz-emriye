# L6-E3 (Part B) — RPF Truncation-to-Operator Bridge: Assessment

**Status:** gate remains OPEN. Main finding: the matrices in `verify_l6_spectral.py` are
**not** a Galerkin/Fourier truncation of a well-defined transfer operator on a Banach
space; `r_ess <= 1733/2000 = 0.8665` is not derivable from them, is suspiciously close
to (but not equal to) `sqrt(3)/2`, and on the *natural* Banach space for the Syracuse
dynamics the essential spectral radius of the Perron–Frobenius operator is provably
**1**, not `< 1`. Details below.

---

## 1. What `verify_l6_spectral.py` actually computes

`build_truncated_rpf_matrix(k, s_param=0.5)` builds a `2^(k-1) x 2^(k-1)` real matrix `P`
on **odd residues** `x = 2i+1 mod 2^k`. For each source `x`:

- `v2 = v2(3x+1)` — **exactly determined** by `x mod 2^k` (since `3x+1 < 2^(k+2)`);
- `y_base = T(x) mod 2^k` where `T(x) = (3x+1)/2^v2` — also a **single determined
  residue**;
- then the code **artificially spreads** the mass `2^{-s·v2}` uniformly over
  `branches = 2^v2` targets `y = y_base + b·2^(k-v2)` (all residues
  `≡ y_base mod 2^(k-v2)`), each with weight `2^{-s·v2}/2^{v2}`.

So `P[target, source]` is a **column-action, weighted, cylinder-smeared pushforward**:
it is the composition `P = A_k ∘ W_s` where `W_s` is the deterministic weighted
Syracuse pushforward (weight `w(x) = 2^{-s·v2(3x+1)}` at image `T(x)`) and `A_k` is a
smearing operator that replaces each point mass by the uniform measure on a cylinder
of 2-adic radius `2^{k-v2}`. This smearing has **no limit operator** as `k → ∞`: the
number of targets `2^{v2}` and their spacing depend on `v2`, not on `k`, so for
fixed `x` the mass is spread over `2^{v2}` residues that do **not** converge to
`T(x)` — it is not a consistent finite-rank approximation of any single operator.

**What `lambda_1` means anyway.** Summing the column gives exactly `2^{-s·v2}`.
Under the i.i.d.-parity (stochastic Collatz) model `P(v2 = j) = 2^{-j}`, the expected
column mass is `E[2^{-s·v2}] = sum_{j>=1} 2^{-j}·2^{-sj} = 1/(2^{s+1} - 1)`.
At `s = 1/2`: `1/(2^{3/2} - 1) = 0.546918…` — matching the observed
`|lambda_1| = 0.546920` at `k=12` to four decimals. So `lambda_1` is effectively the
**pressure / Perron root of the i.i.d.-parity model at `s = 1/2`** — a genuine and
derivable quantity, but a *finite-Markov-model* one, not the top eigenvalue of an
RPF operator for the deterministic map.

**What `|lambda_2|` means.** Two different objects are being conflated in the ledger:

- `verify_l6_spectral.py`: `|lambda_2|` of `P` above is `~0.001–0.009` (the smearing
  makes `P` nearly low-rank); its smallness is an artifact of `A_k`, not mixing.
- `test_l6_e3_rpf_and_nullset.py`: power iteration on the *centered* subspace of the
  **unweighted** (s = 0) Syracuse transition chain on `mod 2^k` — this estimates the
  mixing rate of the deterministic residue chain. The oscillation
  `0.50 → 0.24 → 0.45 → 0.37` is exactly what one expects from a
  non-normal matrix with no uniform spectral gap: the mod-2^k residue chain is the
  discretization of a **measure-preserving bijection** (see §2), so no uniform
  `|lambda_2| < c < 1` bound can exist; the empirical values will wander.

**Verdict on step 1:** neither script constructs a truncation of a well-defined
operator on a Banach space. The `0.8665` bound cannot be extracted from them, and the
`|lambda_2|` oscillation is predictable, not pathological.

## 2. The mathematically correct operator(s)

**(A) The natural PF/Koopman operator — r_ess = 1 (provable, and bad news for the
spec).** The Syracuse map extends continuously to `T : Z_2 → Z_2` (2-adic integers).
Bernstein (1994), and Bernstein–Lagarias (1996) via the **3x+1 conjugacy map**,
showed `T` is a continuous bijection of `Z_2` conjugate to the shift on parity
sequences, hence **Haar-measure preserving and ergodic**. Its Koopman/PF operator on
`L^2(Z_2, Haar)` is therefore **unitary**: the spectrum lies on the unit circle and
`r_ess = 1`. On the canonical space there is *provably no spectral gap*. Any
`r_ess < 1` claim must come from a *weighted* operator that encodes real-magnitude
contraction `3·2^{-v2}` — which is precisely the unproved content of Collatz.

**(B) Weighted Ruelle operator (the right object for the spec).** The object the
framework is groping toward is a weighted transfer operator on observables over
`Z_2` (or on an analytic function space):

    (L_s f)(y) = sum_{x : T(x) = y} w_s(x) f(x),   w_s = 2^{-s·v2(3x+1)} (or |multiplier|^{-s})

acting e.g. on a Bergman/Hardy space or on `C^α(Z_2)`. This is the Collatz analogue
of **Mayer's operators**: Mayer's spectral theory for transfer operators on Bergman
spaces (trace-class/nuclear, Fredholm determinant connecting spectrum to periodic
data — the framework used for the Gauss/continued-fraction map and applied by Mayer
and others to Collatz-type and g-expansion maps). What the literature actually
delivers for such weighted 2-adic operators:

- compactness/trace-class on analytic function spaces is *plausible and partly
  provable* (inverse branches are contractions in the 2-adic metric — `|T'|_2`-type
  bounds are available);
- but `r_ess(L_s) < 1` at the *critical* `s` is equivalent to the pressure/Lyapunov
  statement `E_orbit[log 3 - v2·log 2] < 0` along the dynamics — for the i.i.d.
  model this is `log(3/4) < 0` and **is provable**; for the deterministic map it is
  the standing obstruction (Terras/Tao get it for *almost all* orbits, not all).

**(C) What is rigorously achievable now (option (a) of the task).** For the
**i.i.d.-parity model** the weighted operator `P_s` on cylinder functions admits the
mod-`2^k` matrices as its *exact* restriction to `k`-cylinder observables, and:

- for `f` depending on `<= k` bits, `P_{s,k} f = P_s f` exactly;
- for Hölder-α observables, `||P_s f - P_{s,k} f|| <= C·||f||_α · 2^{-αk}` —
  a clean, provable truncation bound of Nussbaumer/Bandtlow–Slipantschuk type
  (the methodology of *rigorous numerics for transfer operators* —
  Slipantschuk–Bandtlow–Just, and Wormell, gives computer-assisted spectral
  enclosures with explicit residual bounds — directly transplantable);
- the top eigenvalue is the pressure `p(s) = 1/(2^{s+1} - 1)` at the Bernoulli
  measure, and the subdominant spectrum controls mixing **of the model**, not of
  the true map.

This yields an honest theorem — *about the stochastic surrogate*. It does not close
L6-E3 for the deterministic dynamics.

## 3. Is `0.8665` derivable? No — and it should be replaced

- `1733/2000` has no natural meaning. Closest natural constants:
  `sqrt(3)/2 = sqrt(3/4) = 0.8660254…` (within `4.7×10^-4` of 0.8665 — likely a
  misread of `sqrt(3/4)`, the square root of the *geometric-mean multiplier*);
  `log 3 / log 4 = 0.7925`; `3/4 = 0.75`; the exact stochastic mean multiplier is
  `E[3·2^{-v2}] = 3·sum 2^{-2j} = 1` and the a.s. multiplier is `e^{E log} = 3/4`.
- The *correct* threshold condition is `3·2^{-v2_avg} < 1`, i.e.
  `v2_avg > log2(3) ≈ 1.585`. Any `r_ess < 1` surrogate must reproduce that.
- **Recommendation:** drop `1733/2000`. Replace the spec by the two quantities that
  are actually derivable/meaningful:
  1. pressure `p(s) = 1/(2^{s+1} - 1)` of the i.i.d.-parity weighted operator
     (matches the observed `lambda_1 = 0.5469` at `s = 1/2`);
  2. Lyapunov multiplier `3/4` for a.e. orbit w.r.t. Haar/Terras measure.
  And record explicitly: on `L^2(Z_2)` the PF operator is unitary, `r_ess = 1`
  (Bernstein–Lagarias), so an `r_ess < 1` theorem for the deterministic map on a
  natural function space is **false**; only weighted operators whose weights encode
  the open Lyapunov question can satisfy `r_ess < 1`, making the spec
  *equivalent to the open problem itself* — circular as a gate.

## 4. L6-E3 Part A — zero-measure families (`2^a ± 1`, `2^a − 3`)

**Provable now (closed-form trajectory prefixes):**

- `x = 2^a + 1` (`a >= 2`): `v2(3x+1) = v2(3·2^a + 4) = 2`, so `T(x) = 3·2^{a-2}+1`
  — immediate factor-`3/4` drop.
- `x = 2^a - 3` (`a >= 4`): `v2(3x+1) = v2(3·2^a - 8) = 3`, so `T(x) = 3·2^{a-3} - 1`
  — factor-`3/8` drop.
- `x = 2^a - 1`: `v2 = 1` for the first `a-1` steps, giving the exact climb
  `T^j(2^a - 1) = 3^j·2^{a-j} - 1` (`j <= a-1`), ending at `2·3^{a-1} - 1 ≡ 1 mod 4`,
  which then takes the L6-C corridor drop `(3x+1)/4 < x`. This is exactly the L5.5
  Mersenne-tail content, extended to the pure seed. So within `a` steps the seed's
  orbit is fully described and has left the `v2=1` regime — **but** the peak is
  `≈ 2·3^{a-1}`, and bounding the *rest* of the orbit is the full Collatz problem
  for that seed: **no unconditional exclusion of divergent orbits for these
  families is provable** (a proof for all `a` would resolve cases the conjecture
  itself leaves open). The honest statement: these families have Haar measure zero
  in `Z_2` and are covered by the Terras/Tao almost-all results *asymptotically in
  density*, not pointwise.

**Cycle exclusion — what the literature already proves (citable):**

- **Steiner (1977), "A theorem on the Syracuse problem":** no nontrivial 1-cycles
  (cycles with a single descent). Rules out the simplest cycles through structured
  seeds via the rational approximation of `log 3 / log 2`.
- **Simons & de Weger (2005), "Theoretical and computational bounds for m-cycles
  of the 3n+1-problem"** (Acta Arith.): no nontrivial `m`-cycles for `m <= 68`
  (subsequently pushed higher in Simons' extensions), plus explicit lower bounds
  `x_min > C·m^{…}` on cycle elements from Baker-type linear-forms-in-logarithms
  bounds.
- **Crandall (1978)** and **Eliahou (1993):** quantitative bounds — any nontrivial
  cycle has length `>= ~10.4·10^9` steps (Eliahou: combined with verification up to
  large bounds) and its ratio `k/m` approximates `log2(3)` to forced precision.
- **Tao (2019):** `Col_min(n) < f(n)` for almost all `n` for any `f → ∞` — covers
  the families *in the density sense only*; Tao's method explicitly does not
  exclude sparse exceptional sequences, which is exactly E3-A's residual content.
- **Bernstein–Lagarias (1996)** conjugacy: any nontrivial cycle is a periodic orbit
  of a Haar-measure-preserving bijection of `Z_2` — measure-zero, but periodic
  orbits are *not* excluded by ergodicity; only Baker-method partial results apply.
- **Lagarias' annotated bibliography** is the umbrella citation for all of the
  above.

**Honest bottom line for E3-A:** the one-step/prefix reductions for `2^a ± c` are
provable in Lean now (extend L5.5); full exclusion of divergent orbits on these
families is **not** currently provable and is essentially equivalent to Collatz on
a sparse set; cycle exclusion is citable only through the Steiner /
Simons–de Weger / Eliahou `m`-cycle machinery.

## 5. Summary of findings

| Item | Verdict |
|---|---|
| `P` in `verify_l6_spectral.py` | Ad-hoc smeared weighted pushforward; **not** an operator truncation; `lambda_1` = i.i.d.-model pressure `1/(2^{3/2}-1)` |
| Oscillating `|lambda_2|` | Expected: residue chain approximates a measure-preserving bijection, no uniform gap exists |
| `r_ess <= 0.8665` | **Not derivable**; `≈ sqrt(3)/2` but not equal; arbitrary spec constant — replace |
| Natural space `L^2(Z_2, Haar)` | PF operator is **unitary**, `r_ess = 1` — an `r_ess<1` claim there is provably false (Bernstein–Lagarias) |
| Rigorous bridge achievable | Yes, for the **stochastic surrogate**: exact cylinder restriction + `O(2^{-αk})` Hölder truncation bound + pressure `p(s)`; does not close deterministic E3 |
| Null families | Prefix reductions provable now; divergence exclusion = open (Collatz-equivalent); cycles: cite Steiner / Simons–de Weger / Eliahou |

*Prepared as an honest-assessment memo for gate L6-E3(B). No claim herein should be
read as progress toward the deterministic `r_ess < 1` bound.*
