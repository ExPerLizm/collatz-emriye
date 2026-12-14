import work.everett_bijection
import work.minimal_counterexample

/-!
Periodicity for the one-division Collatz map, using Lean core only.

Everett injectivity on all finite prefixes implies injectivity on infinite
parity words. Consequently a periodic parity tail already forces an exact
orbit return; no assumption on the sign of `2^P - 3^s` is needed.

The imported standalone source files must have their `.olean` files built
before this module is checked.
-/
namespace CollatzEmriye.Everett

def wordBit (x : Nat) : Nat → Nat := fun i => citer i x % 2

def eventuallyPeriodic (w : Nat → Nat) : Prop :=
  ∃ N P, 0 < P ∧ ∀ i, N ≤ i → w (i + P) = w i

def orbitReturns (x : Nat) : Prop :=
  ∃ N P, 0 < P ∧ citer (N + P) x = citer N x

def orbitBounded (x : Nat) : Prop := ∃ M, ∀ i, citer i x ≤ M

def orbitUnbounded (x : Nat) : Prop := ∀ B, ∃ i, B < citer i x

theorem citer_add (a b x : Nat) :
    citer (a + b) x = citer b (citer a x) := by
  induction a generalizing x with
  | zero => simp [citer]
  | succ a ih => simpa [Nat.succ_add, citer] using ih (cstep x)

theorem citer_succ_right (i x : Nat) :
    citer (i + 1) x = cstep (citer i x) := by
  simpa [citer] using citer_add i 1 x

/-- An exact return propagates to every later time. -/
theorem return_propagates {N P x : Nat}
    (h : citer (N + P) x = citer N x) (i : Nat) :
    citer (N + P + i) x = citer (N + i) x := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    simpa only [Nat.add_succ, citer_succ_right] using congrArg cstep ih

theorem word_periodic_of_return {x : Nat} (h : orbitReturns x) :
    eventuallyPeriodic (wordBit x) := by
  obtain ⟨N, P, hp, hr⟩ := h
  refine ⟨N, P, hp, ?_⟩
  intro i hi
  obtain ⟨j, rfl⟩ : ∃ j, i = N + j := ⟨i - N, by omega⟩
  have h := congrArg (fun n => n % 2) (return_propagates hr j)
  simpa [wordBit, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem word_periodic_of_eventually_periodic_orbit {x : Nat}
    (h : eventuallyPeriodic (fun i => citer i x)) :
    eventuallyPeriodic (wordBit x) := by
  obtain ⟨N, P, hp, h⟩ := h
  exact word_periodic_of_return ⟨N, P, hp, h N (Nat.le_refl N)⟩

theorem cstep_one : cstep 1 = 2 := by decide
theorem cstep_two : cstep 2 = 1 := by decide

theorem word_periodic_of_reaches_one {x k : Nat} (h : citer k x = 1) :
    eventuallyPeriodic (wordBit x) := by
  apply word_periodic_of_return
  refine ⟨k, 2, by decide, ?_⟩
  rw [citer_add, h]
  decide

/-- Compatibility with the pre-existing counterexample predicate. -/
theorem citer_eq_shortIter (k x : Nat) :
    citer k x = CollatzEmriye.Minimal.shortIter k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (cstep x)

theorem counterexample_citer {x : Nat}
    (h : CollatzEmriye.Minimal.IsCounterexample x) (k : Nat) :
    CollatzEmriye.Minimal.IsCounterexample (citer k x) := by
  rw [citer_eq_shortIter]
  exact CollatzEmriye.Minimal.counterexample_shortIter h k

/-- Powers of two eventually exceed every natural number. -/
theorem self_lt_pow2_succ (n : Nat) : n < 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

/-- Infinite parity words determine natural starting states, not just residues. -/
theorem wordBit_injective {x y : Nat} (h : ∀ i, wordBit x i = wordBit y i) :
    x = y := by
  have he := everett_bijection (x + y + 1) x y (fun i _ => h i)
  have hp := self_lt_pow2_succ (x + y)
  have hx : x < 2 ^ (x + y + 1) := by omega
  have hy : y < 2 ^ (x + y + 1) := by omega
  simpa only [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using he

/-- A periodic parity tail gives an exact orbit return with the SAME period. -/
theorem return_of_word_periodic {x : Nat}
    (h : eventuallyPeriodic (wordBit x)) : orbitReturns x := by
  obtain ⟨N, P, hp, h⟩ := h
  refine ⟨N, P, hp, wordBit_injective ?_⟩
  intro i
  have he := h (N + i) (by omega)
  simpa only [wordBit, ← citer_add, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm] using he

theorem word_periodic_iff_return (x : Nat) :
    eventuallyPeriodic (wordBit x) ↔ orbitReturns x :=
  ⟨return_of_word_periodic, word_periodic_of_return⟩

/-- A finite prefix bound; this definition avoids any finite-set library. -/
def prefixBound (x : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => max (prefixBound x k) (citer k x)

theorem le_prefixBound (x k i : Nat) (hi : i < k) :
    citer i x ≤ prefixBound x k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hik : i < k
    · exact Nat.le_trans (ih hik) (Nat.le_max_left _ _)
    · have he : i = k := by omega
      subst i
      exact Nat.le_max_right _ _

theorem bounded_of_return {x : Nat} (h : orbitReturns x) : orbitBounded x := by
  obtain ⟨N, P, hp, hr⟩ := h
  refine ⟨prefixBound x (N + P), ?_⟩
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hi : i < N + P
    · exact le_prefixBound x (N + P) i hi
    · have hsmall : i - P < i := by omega
      have hj : N ≤ i - P := by omega
      have he := return_propagates hr (i - P - N)
      have hleft : N + P + (i - P - N) = i := by omega
      have hright : N + (i - P - N) = i - P := by omega
      rw [hleft, hright] at he
      rw [he]
      exact ih (i - P) hsmall

theorem bounded_of_word_periodic {x : Nat}
    (h : eventuallyPeriodic (wordBit x)) : orbitBounded x :=
  bounded_of_return (return_of_word_periodic h)

theorem not_unbounded_of_word_periodic {x : Nat}
    (h : eventuallyPeriodic (wordBit x)) : ¬ orbitUnbounded x := by
  obtain ⟨M, hm⟩ := bounded_of_word_periodic h
  intro hu
  obtain ⟨i, hi⟩ := hu M
  exact Nat.not_lt_of_ge (hm i) hi

theorem word_not_periodic_of_unbounded {x : Nat} (h : orbitUnbounded x) :
    ¬ eventuallyPeriodic (wordBit x) := by
  intro hp
  exact not_unbounded_of_word_periodic hp h

/-- Count odd bits in a finite prefix. Inputs are normalized modulo two. -/
def oddCount (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | P + 1 => oddCount (fun i => w (i + 1)) P + w 0 % 2

/-- Constant term of the scaled affine form, depending ONLY on the word.
Reading the first bit first gives B(b::tail) = 3^s*b + 2*B(tail). -/
def wordConstant (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | P + 1 =>
    3 ^ oddCount (fun i => w (i + 1)) P * (w 0 % 2) +
      2 * wordConstant (fun i => w (i + 1)) P

def wordB (x P : Nat) : Nat := wordConstant (wordBit x) P

theorem oddCount_le (w : Nat → Nat) (P : Nat) : oddCount w P ≤ P := by
  induction P generalizing w with
  | zero => exact Nat.le_refl 0
  | succ P ih =>
    have ht := ih (fun i => w (i + 1))
    have hb := Nat.mod_lt (w 0) (by decide : 0 < 2)
    simp only [oddCount]
    omega

theorem cstep_scaled (x : Nat) :
    2 * cstep x = if x % 2 = 0 then x else 3 * x + 1 := by
  by_cases he : x % 2 = 0
  · simp only [cstep, he, ite_true]
    omega
  · simp only [cstep, he, ite_false]
    omega

/-- The general scaled-iterate identity: no periodicity or streak assumption. -/
theorem iterate_word_identity (P x : Nat) :
    2 ^ P * citer P x = 3 ^ oddCount (wordBit x) P * x + wordB x P := by
  induction P generalizing x with
  | zero => simp [citer, oddCount, wordB, wordConstant]
  | succ P ih =>
    have ht : (fun i => wordBit x (i + 1)) = wordBit (cstep x) := rfl
    have hb : wordBit x 0 % 2 = x % 2 := by simp [wordBit, citer]
    change 2 ^ (P + 1) * citer P (cstep x) = _
    rw [Nat.pow_succ]
    calc
      (2 ^ P * 2) * citer P (cstep x) =
          2 * (2 ^ P * citer P (cstep x)) := by
            simp [Nat.mul_assoc, Nat.mul_comm]
      _ = 2 * (3 ^ oddCount (wordBit (cstep x)) P * cstep x +
          wordB (cstep x) P) := by rw [ih]
      _ = 3 ^ oddCount (wordBit (cstep x)) P * (2 * cstep x) +
          2 * wordB (cstep x) P := by
            simp [Nat.mul_add, Nat.mul_left_comm]
      _ = 3 ^ oddCount (wordBit x) (P + 1) * x + wordB x (P + 1) := by
        rw [cstep_scaled]
        simp only [oddCount, wordB, wordConstant, ht, hb]
        by_cases he : x % 2 = 0
        · simp [he]
        · have ho : x % 2 = 1 := by omega
          simp [ho, Nat.pow_succ, Nat.mul_add, Nat.mul_assoc,
            Nat.add_assoc]

/-- The requested existential return identity, valid at every starting time. -/
theorem return_affine_identity (P N x : Nat) :
    ∃ c s, s ≤ P ∧
      citer P (citer N x) * 2 ^ P = 3 ^ s * citer N x + c := by
  refine ⟨wordB (citer N x) P, oddCount (wordBit (citer N x)) P,
    oddCount_le _ _, ?_⟩
  rw [Nat.mul_comm]
  exact iterate_word_identity P (citer N x)

/-- Core-only infinite pigeonhole for a bounded natural sequence.
Remove the maximum value after its last occurrence, or use two occurrences. -/
theorem bounded_sequence_repeats (M : Nat) (f : Nat → Nat)
    (hf : ∀ i, f i ≤ M) : ∃ a b, a < b ∧ f a = f b := by
  classical
  induction M generalizing f with
  | zero =>
    refine ⟨0, 1, by decide, ?_⟩
    have h0 := hf 0
    have h1 := hf 1
    omega
  | succ M ih =>
    by_cases htop : ∃ i, f i = M + 1
    · obtain ⟨i, hi⟩ := htop
      by_cases hnext : ∃ j, i < j ∧ f j = M + 1
      · obtain ⟨j, hij, hj⟩ := hnext
        exact ⟨i, j, hij, hi.trans hj.symm⟩
      · have htail : ∀ k, f (i + 1 + k) ≤ M := by
          intro k
          have hle := hf (i + 1 + k)
          have hne : f (i + 1 + k) ≠ M + 1 := by
            intro he
            exact hnext ⟨i + 1 + k, by omega, he⟩
          omega
        obtain ⟨a, b, hab, he⟩ := ih (fun k => f (i + 1 + k)) htail
        exact ⟨i + 1 + a, i + 1 + b, by omega, he⟩
    · apply ih f
      intro i
      have hle := hf i
      have hne : f i ≠ M + 1 := by
        intro he
        exact htop ⟨i, he⟩
      omega

theorem return_of_bounded {x : Nat} (h : orbitBounded x) : orbitReturns x := by
  obtain ⟨M, hm⟩ := h
  obtain ⟨a, b, hab, he⟩ := bounded_sequence_repeats M (fun i => citer i x) hm
  refine ⟨a, b - a, by omega, ?_⟩
  have hidx : a + (b - a) = b := by omega
  rw [hidx]
  exact he.symm

theorem word_periodic_iff_bounded (x : Nat) :
    eventuallyPeriodic (wordBit x) ↔ orbitBounded x :=
  ⟨bounded_of_word_periodic, fun h => word_periodic_of_return (return_of_bounded h)⟩

theorem unbounded_of_word_not_periodic {x : Nat}
    (h : ¬ eventuallyPeriodic (wordBit x)) : orbitUnbounded x := by
  intro B
  apply Classical.byContradiction
  intro hn
  have hb : orbitBounded x := by
    refine ⟨B, ?_⟩
    intro i
    have hne : ¬ B < citer i x := fun hi => hn ⟨i, hi⟩
    omega
  exact h (word_periodic_of_return (return_of_bounded hb))

/-- Capstone specification, proved below. Divergence here means unboundedness,
not convergence to infinity. No claim that every orbit reaches one is made. -/
def periodEqOfDivergence : Prop :=
  ∀ x, orbitUnbounded x ↔ ¬ eventuallyPeriodic (wordBit x)

theorem periodEqOfDivergence_proved : periodEqOfDivergence := by
  intro x
  exact ⟨word_not_periodic_of_unbounded, unbounded_of_word_not_periodic⟩

end CollatzEmriye.Everett
