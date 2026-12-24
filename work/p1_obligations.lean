/-
  P1 obligations — the minimal missing-link formalization (Q2).

  The capstone `periodEqOfDivergence_proved` (work/periodicity_core.lean)
  proves per-seed:  `orbitUnbounded x ↔ ¬ eventuallyPeriodic (wordBit x)`.

  This file packages the *quantified* open core:

    P1  :=  ∀ x, eventuallyPeriodic (wordBit x)      -- BL periodicity, ℕ-side
        ⟺  ∀ x, ¬ orbitUnbounded x                  -- no unbounded orbit
        ⟺  ∀ x, orbitBounded x                      -- every orbit bounded

  plus the cycle gate

    P2  :=  ∀ x, orbitReturns x → citer reaches 1

  and proves the reduction

    Collatz (every orbit reaches 1)  ⟸  P1 ∧ P2

  entirely from already-proved theorems.  P1 and P2 themselves remain
  OPEN — they are hypotheses-level propositions, never assumed.
-/
import work.periodicity_core

namespace CollatzEmriye

open Everett

/-! ### Quantified gates -/

/-- P1 (Bernstein–Lagarias periodicity, restricted to ℕ):
    every seed's parity word is eventually periodic. -/
def P1 : Prop := ∀ x : Nat, eventuallyPeriodic (wordBit x)

/-- Divergence-free form: no seed has an unbounded orbit. -/
def P1' : Prop := ∀ x : Nat, ¬ orbitUnbounded x

/-- Boundedness form: every orbit stays bounded. -/
def P1'' : Prop := ∀ x : Nat, orbitBounded x

/-- P2 (no nontrivial cycles): every returning orbit reaches 1. -/
def P2 : Prop := ∀ x : Nat, orbitReturns x → ∃ k, citer k x = 1

/-- The full conjecture: every orbit reaches 1. -/
def CollatzConjecture : Prop := ∀ x : Nat, ∃ k, citer k x = 1

/-! ### P1 ⟺ P1' ⟺ P1'' — all directions machine-checked -/

theorem p1_of_p1' (h : P1') : P1 := by
  intro x
  by_cases hw : eventuallyPeriodic (wordBit x)
  · exact hw
  · exact absurd (unbounded_of_word_not_periodic hw) (h x)

theorem p1'_of_p1 (h : P1) : P1' := by
  intro x hu
  exact word_not_periodic_of_unbounded hu (h x)

/-- `P1 ⟺ P1'` — the capstone lifted to the quantified level. -/
theorem p1_iff_p1' : P1 ↔ P1' := ⟨p1'_of_p1, p1_of_p1'⟩

theorem p1''_of_p1 (h : P1) : P1'' := fun x =>
  bounded_of_word_periodic (h x)

theorem p1'_of_p1'' (h : P1'') : P1' := by
  intro x hu
  obtain ⟨M, hM⟩ := h x
  obtain ⟨i, hi⟩ := hu M
  exact absurd (hM i) (Nat.not_le.mpr hi)

/-- `P1 ⟺ P1''`. -/
theorem p1_iff_p1'' : P1 ↔ P1'' := by
  refine ⟨p1''_of_p1, fun h => ?_⟩
  exact p1_of_p1' (p1'_of_p1'' h)

/-! ### Collatz ⟸ P1 ∧ P2 -/

/-- P1 alone forces every orbit to return (bounded ⇒ return,
    `return_of_bounded`). -/
theorem return_of_p1 (h : P1) : ∀ x, orbitReturns x := by
  intro x
  exact return_of_bounded (p1''_of_p1 h x)

/-- The full reduction: P1 ∧ P2 ⟹ Collatz.  P1 forces return;
    P2 turns every return into reaching 1. -/
theorem collatz_of_p1_p2 (h1 : P1) (h2 : P2) : CollatzConjecture :=
  fun x => h2 x (return_of_p1 h1 x)

/-- Conversely Collatz gives P1 directly (orbit reaching 1 has a
    periodic word) — so the reduction is exact on the P1 side. -/
theorem p1_of_collatz (h : CollatzConjecture) : P1 := by
  intro x
  obtain ⟨k, hk⟩ := h x
  exact word_periodic_of_reaches_one hk

/-- `Collatz ⟹ P1''` too: reaching 1 bounds the orbit. -/
theorem p1''_of_collatz (h : CollatzConjecture) : P1'' :=
  p1''_of_p1 (p1_of_collatz h)

/-- Sharp two-way packaging on the divergence side:
    `Collatz ⟹ P1'` (an orbit reaching 1 is bounded, hence not
    unbounded) — making `P1'` a *necessary* consequence, so nothing
    weaker than P1' can prove Collatz via this route. -/
theorem p1'_of_collatz (h : CollatzConjecture) : P1' :=
  p1'_of_p1 (p1_of_collatz h)

end CollatzEmriye
