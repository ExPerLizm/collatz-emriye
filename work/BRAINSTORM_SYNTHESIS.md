# Brainstorm Synthesis — Attack on the Open Core (2026-12-14)

Four parallel lines: Diophantine exclusion, literature transfer, combinatorial
iteration, Lean architecture. Where they converge, diverge, and what we build next.

## 1. Consensus reformulation (all four lines agree)

The divergence problem is cleanly re-encoded as:

- **Iterated exact system** (combinatorial line, verified by hand): with
  `a_j = L_j+1`, `c_j = v_j + L_{j+1}` and `A_j = Σa_i`, `C_j = Σc_i`,
  every block j forces the **exact-valuation condition**
  `v₂(3^{A_j} u₀ + B_j) = C_j`  (★)
  where `B_j = Σ_{i<j} (2^{v_i−1}−1)·2^{C_i}·3^{A_j−A_{i+1}}`.
- (★) is *necessary and sufficient* in ℤ₂: ANY sequence (a_j, v_j) is realizable
  by a unique ρ ∈ ℤ₂ (single class each stage, 3 invertible). **There is no
  2-adic obstruction** — the obstruction is archimedean: is ρ ∈ ℕ?
- Corrected insight: `ρ_seed = u₀` is trivially coherent — a finite integer.
  The right object is `ρ_par` = the Bernstein–Lagarias parity 2-adic
  (streaks = runs of 1s, gaps encode v_j + deferrals). Then
  **divergence ⟺ ρ_par irrational** ⟺ aperiodic admissible parity word —
  an *equivalent* reformulation, not a weaker one (honest accounting).

## 2. Best importable lemma (literature line)

**Everett (1977) parity-vector bijection** — for each k, residue classes mod 2^k
↔ binary words of length k; extends to continuous ℤ₂ → {0,1}^ℕ. Cheap to
formalize, no Mathlib needed (pure CRT induction). This is the theorem that
*constructs* ρ — making our cylinder-chain theorems the Lean-native form of it.

Skip Tao 2019 for formalization (measure-zero ⇒ pointwise-blind, ~50pp cost).
Steiner/Simons–de Weger machinery contributes the *shape*: `x_n = (3^{o_n}x₀+B_n)/2^{A_n}`
— which is exactly our `chain_exact` identity.

## 3. Quantitative route (Diophantine line, ranked)

1. **Baker bound per block** (Baker–Wüstholz / Laurent–Mignotte–Nesterenko,
   explicit constants): the re-entry congruence gives |3^{a_j}u_j − 2^{c_j}m|
   small ⇒ `v_j ≤ C·log(block exponents)` — a *logarithmic* cap on per-block
   compression. Importable only as an axiomatized hypothesis (formalizing
   Baker is its own project).
2. **LTE classification**: v₂(3^{L+1}u−1) = 3+v₂(k)-type formula when
   u ≡ special classes — makes the O(1)-repayment theorem exact and
   Lean-formalizable NOW (no reals needed).
3. Bit-density route: show ρ_par's digits can't terminate — correct target but
   equivalent to the conjecture itself.
4. Steiner-limit idea fails: needs a closed relation; open chains give none.

## 4. Lean build order (architecture line, all Mathlib-free)

- **T1** `v2`/`oddPart` as computable Nat functions (~150 ln)
- **T2** `BlockRecord` + `ChainRel` packaging streak/exit/carry hypotheses (~80 ln)
- **T3** `chain_of_divergence`: IsCounterexample ⇒ ∃ infinite BlockRecord chain (~300 ln) — *the payoff theorem: divergence becomes a first-order object*
- **T4** `chain_exact`: iterated exact identity = the (★) system above (~200 ln)
- **T6** repayment dichotomy: `v ≤ L+2` or u in the single exceptional class (~150 ln)
- **T5** density bound in Nat form: bounded-below ⇒ ∃C, `3^{S₃} ≤ C·2^{S₂}` (~150 ln)
- **T7** nested-cylinder coherence: seed determines (f j).entry mod 2^{k_j}, k_j→∞ (~250 ln)
- **T8** `no_counterexample_below B`: descent certificates + decide (~150 ln)

## 5. Honest bottom line

The campaign has converted "divergence" from a dynamical statement into an
explicit countable system (★) of exact valuations on one integer u₀. The
remaining gap is a single cliff: showing no positive integer satisfies (★) for
all j when the block data never repeats — equivalent to the conjecture, but now
expressed as pure 2-adic arithmetic, formalizable statement-by-statement in
core Lean. Next executable step: T1–T4, which make the (★) system a Lean object.
