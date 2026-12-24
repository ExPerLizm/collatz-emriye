/-
  Q6 (P2 direction): cycle-side consequences of the Everett parity-word
  machinery for the one-division shortcut map `cstep`.

  Pure Lean 4 core, no mathlib, no `sorry`/`axiom`/`admit`.

  Build instructions (parent agent — this agent's exec is denied):
      lake env lean -o work/everett_bijection.olean work/everett_bijection.lean
      LEAN_PATH=<repo> lake env lean work/cycle_bounds.lean

  Only `work.everett_bijection` is imported.  The parity-word constants
  (`wordBit`, `oddCount`, `wordConstant`, `wordB`) and the affine iterate
  identity are re-stated here in `CollatzEmriye.CycleBounds` so that the
  file stays self-contained (`work.periodicity_core` would additionally
  require `work/minimal_counterexample.olean`).

  Deferred (docstring notes only):
  * `cycle_small_periods` is proved for `P ≤ 3`.  `P ≤ 6` needs the
    `s ≤ 2`/`s ≤ 3` case split of `wordConstant`; `P = 4` and `P = 6` are
    genuine returns of the `{1,2}` 2-cycle, so only `P = 5` is new there.
-/
import work.everett_bijection

namespace CollatzEmriye.CycleBounds

open CollatzEmriye.Everett

/-- Parity bit of the `i`-th iterate of `x`. -/
def wordBit (x : Nat) : Nat → Nat := fun i => citer i x % 2

/-- Number of odd bits in the length-`P` prefix of `w` (inputs normalized
    modulo two inside). -/
def oddCount (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | P + 1 => oddCount (fun i => w (i + 1)) P + w 0 % 2

/-- Constant term of the scaled affine form, depending only on the word.
    `B(b :: tail) = 3^{oddCount tail} * b + 2 * B(tail)`. -/
def wordConstant (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | P + 1 =>
    3 ^ oddCount (fun i => w (i + 1)) P * (w 0 % 2) +
      2 * wordConstant (fun i => w (i + 1)) P

/-- The affine constant determined by the actual parity word of `x`. -/
def wordB (x P : Nat) : Nat := wordConstant (wordBit x) P

theorem citer_add (a b x : Nat) :
    citer (a + b) x = citer b (citer a x) := by
  induction a generalizing x with
  | zero => simp [citer]
  | succ a ih => simpa [Nat.succ_add, citer] using ih (cstep x)

theorem citer_succ_right (i x : Nat) :
    citer (i + 1) x = cstep (citer i x) := by
  simpa [citer] using citer_add i 1 x

theorem cstep_scaled (x : Nat) :
    2 * cstep x = if x % 2 = 0 then x else 3 * x + 1 := by
  by_cases he : x % 2 = 0
  · simp only [cstep, he, ite_true]
    omega
  · simp only [cstep, he, ite_false]
    omega

/-- The general scaled-iterate identity; no periodicity assumption. -/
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

/-! ### 1. Word periodicity of a cycle -/

/-- (Q6.1) An exact return `citer P x = x` makes the parity word
    `P`-periodic from index `0`. -/
theorem cycle_word_periodic {P x : Nat} (h : citer P x = x) (i : Nat) :
    citer (P + i) x % 2 = citer i x % 2 := by
  rw [citer_add, h]

/-- Every iterate of a `P`-periodic point is itself `P`-periodic. -/
theorem cycle_iterate {P x : Nat} (h : citer P x = x) (i : Nat) :
    citer P (citer i x) = citer i x := by
  rw [← citer_add, Nat.add_comm i P, citer_add, h]

/-! ### 2. The affine cycle equation -/

/-- (Q6.2) Consequence of `iterate_word_identity`: a period-`P` return
    gives `2^P * x = 3^s * x + B` with `s = oddCount (wordBit x) P` and
    `B = wordB x P`. -/
theorem cycle_affine {P x : Nat} (h : citer P x = x) :
    2 ^ P * x = 3 ^ oddCount (wordBit x) P * x + wordB x P := by
  have hid := iterate_word_identity P x
  rw [h] at hid
  exact hid

/-- Subtracted form `x * (2^P - 3^s) = B`, valid when `3^s ≤ 2^P`. -/
theorem cycle_affine_sub {P x : Nat} (h : citer P x = x)
    (hs : 3 ^ oddCount (wordBit x) P ≤ 2 ^ P) :
    x * (2 ^ P - 3 ^ oddCount (wordBit x) P) = wordB x P := by
  have h2 := cycle_affine h
  rw [Nat.mul_sub_left_distrib, Nat.mul_comm x (2 ^ P),
    Nat.mul_comm x (3 ^ oddCount (wordBit x) P)]
  omega

/-! ### 3. Denominator bound: `3^s < 2^P` on a positive cycle -/

theorem three_pow_odd (s : Nat) : 3 ^ s % 2 = 1 := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [Nat.pow_succ]
    omega

/-- `2^P` (even, `P ≥ 1`) can never equal `3^s` (odd). -/
theorem two_pow_ne_three_pow {P s : Nat} (hP : 0 < P) : 2 ^ P ≠ 3 ^ s := by
  obtain ⟨q, rfl⟩ : ∃ q, P = q + 1 := ⟨P - 1, by omega⟩
  intro h
  have hp2 : 2 ^ (q + 1) % 2 = 0 := by
    rw [Nat.pow_succ]
    omega
  have hp3 : 3 ^ s % 2 = 1 := three_pow_odd s
  rw [h] at hp2
  omega

/-- (Q6.3) On a positive `P`-cycle the denominator is positive:
    `3^s < 2^P` where `s` is the number of odd parity bits.  Hence
    `2^P ≠ 3^s`, `x * (2^P - 3^s) = B` and `x = B / (2^P - 3^s)`. -/
theorem cycle_denominator_bound {P x : Nat} (hx : 0 < x) (hP : 0 < P)
    (h : citer P x = x) :
    3 ^ oddCount (wordBit x) P < 2 ^ P := by
  have h2 := cycle_affine h
  rcases Nat.lt_or_ge (3 ^ oddCount (wordBit x) P) (2 ^ P) with hlt | hge
  · exact hlt
  · have hle : 2 ^ P ≤ 3 ^ oddCount (wordBit x) P := hge
    have hmul := Nat.mul_le_mul_right x hle
    have heq : 2 ^ P * x = 3 ^ oddCount (wordBit x) P * x := by omega
    exact absurd (Nat.eq_of_mul_eq_mul_right hx heq) (two_pow_ne_three_pow hP)

/-- The denominator divides the affine constant, with quotient `x`. -/
theorem cycle_denom_dvd {P x : Nat} (hx : 0 < x) (hP : 0 < P)
    (h : citer P x = x) :
    (2 ^ P - 3 ^ oddCount (wordBit x) P) ∣ wordB x P := by
  have hsub := cycle_affine_sub h
    (Nat.le_of_lt (cycle_denominator_bound hx hP h))
  exact ⟨x, by rw [← hsub]; exact Nat.mul_comm _ _⟩

/-- Positive-cycle formula: `x = B / (2^P - 3^s)`. -/
theorem cycle_eq_div {P x : Nat} (hx : 0 < x) (hP : 0 < P)
    (h : citer P x = x) :
    wordB x P / (2 ^ P - 3 ^ oddCount (wordBit x) P) = x := by
  have hlt := cycle_denominator_bound hx hP h
  have hsub := cycle_affine_sub h (Nat.le_of_lt hlt)
  have hd : 0 < 2 ^ P - 3 ^ oddCount (wordBit x) P := by omega
  rw [← hsub]
  exact Nat.mul_div_cancel x hd

/-! ### Auxiliary: a positive cycle has at least one odd step -/

/-- If `oddCount w P = 0`, every prefix bit is even. -/
theorem oddCount_eq_zero_bits (w : Nat → Nat) (P : Nat)
    (h : oddCount w P = 0) (i : Nat) (hi : i < P) :
    w i % 2 = 0 := by
  induction P generalizing w i with
  | zero => omega
  | succ P ih =>
    simp only [oddCount] at h
    cases i with
    | zero => omega
    | succ j =>
      exact ih (fun i => w (i + 1)) (by omega) j (by omega)

/-- If `oddCount w P = 0`, the affine constant vanishes. -/
theorem wordConstant_eq_zero (w : Nat → Nat) (P : Nat)
    (h : oddCount w P = 0) : wordConstant w P = 0 := by
  induction P generalizing w with
  | zero => rfl
  | succ P ih =>
    simp only [oddCount] at h
    have hs' : oddCount (fun i => w (i + 1)) P = 0 := by omega
    have hb : w 0 % 2 = 0 := by omega
    simp [wordConstant, hs', hb, ih _ hs']

/-- A word with `oddCount = 1` has affine constant `2^i`, where `i` is the
    position of the unique odd bit. -/
theorem wordConstant_of_oddCount_one (w : Nat → Nat) (P : Nat)
    (h : oddCount w P = 1) :
    ∃ i, i < P ∧ wordConstant w P = 2 ^ i := by
  induction P generalizing w with
  | zero => simp [oddCount] at h
  | succ P ih =>
    simp only [oddCount] at h
    by_cases hb : w 0 % 2 = 0
    · have hs' : oddCount (fun i => w (i + 1)) P = 1 := by omega
      obtain ⟨i, hi, hCi⟩ := ih _ hs'
      refine ⟨i + 1, by omega, ?_⟩
      simp only [wordConstant, hb, Nat.mul_zero, Nat.zero_add, hCi]
      rw [Nat.pow_succ, Nat.mul_comm]
    · have hs' : oddCount (fun i => w (i + 1)) P = 0 := by omega
      have hb1 : w 0 % 2 = 1 := by omega
      have hC0 := wordConstant_eq_zero _ _ hs'
      refine ⟨0, by omega, ?_⟩
      simp [wordConstant, hs', hb1, hC0]

/-- If all prefix bits are even, `P` steps just divide out `2^P`. -/
theorem citer_eq_div_pow2 {P x : Nat}
    (h : ∀ i, i < P → citer i x % 2 = 0) :
    citer P x = x / 2 ^ P := by
  induction P generalizing x with
  | zero => simp [citer]
  | succ P ih =>
    have h0 : x % 2 = 0 := h 0 (Nat.succ_pos P)
    have hcs : cstep x = x / 2 := by
      unfold cstep; rw [if_pos h0]
    rw [citer_succ, hcs]
    have htail : ∀ i, i < P → citer i (x / 2) % 2 = 0 := by
      intro i hi
      have hb := h (i + 1) (by omega)
      rw [citer_succ, hcs] at hb
      exact hb
    rw [ih htail, Nat.div_div_eq_div_mul, Nat.pow_succ,
      Nat.mul_comm (2 ^ P) 2]

/-- A positive exact return of positive period must contain an odd bit. -/
theorem cycle_odd_pos {P x : Nat} (hx : 0 < x) (hP : 0 < P)
    (h : citer P x = x) : 0 < oddCount (wordBit x) P := by
  rcases Nat.eq_zero_or_pos (oddCount (wordBit x) P) with hs0 | hpos
  · have hall : ∀ i, i < P → citer i x % 2 = 0 := by
      intro i hi
      have hb := oddCount_eq_zero_bits (wordBit x) P hs0 i hi
      have hlt : citer i x % 2 < 2 := Nat.mod_lt _ (by decide)
      have hunfold : wordBit x i % 2 = citer i x % 2 := Nat.mod_eq_of_lt hlt
      rw [hunfold] at hb
      exact hb
    have hdiv := citer_eq_div_pow2 hall
    rw [h] at hdiv
    obtain ⟨q, rfl⟩ : ∃ q, P = q + 1 := ⟨P - 1, by omega⟩
    have hle : x / 2 ^ (q + 1) ≤ x / 2 := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ q) 2, ← Nat.div_div_eq_div_mul]
      exact Nat.div_le_self _ _
    have hlt2 : x / 2 < x := Nat.div_lt_self hx (by decide)
    omega
  · exact hpos


/-! ### 4. Small periods -/

/-- Bound on the affine constant: each bit `i` contributes `2^i` times a
    power of `3`, and all powers of `3` are at most `3^s`. -/
theorem wordConstant_bound (w : Nat → Nat) (P : Nat) :
    wordConstant w P ≤ (2 ^ P - 1) * 3 ^ oddCount w P := by
  induction P generalizing w with
  | zero => simp [wordConstant, oddCount]
  | succ P ih =>
    have ht := ih (fun i => w (i + 1))
    have hb : w 0 % 2 ≤ 1 := by
      have hm := Nat.mod_lt (w 0) (show (2 : Nat) > 0 by decide)
      omega
    have hp2 : 0 < 2 ^ P := pow2_pos P
    have hpow : 2 ^ (P + 1) = 2 * 2 ^ P := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have h3 : 3 ^ oddCount (fun i => w (i + 1)) P ≤
        3 ^ (oddCount (fun i => w (i + 1)) P + w 0 % 2) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
    have hstep :
        3 ^ oddCount (fun i => w (i + 1)) P * (w 0 % 2) +
            2 * wordConstant (fun i => w (i + 1)) P ≤
          3 ^ oddCount (fun i => w (i + 1)) P * (w 0 % 2) +
            2 * ((2 ^ P - 1) * 3 ^ oddCount (fun i => w (i + 1)) P) := by
      have h2 := Nat.mul_le_mul_left 2 ht
      omega
    have he :
        3 ^ oddCount (fun i => w (i + 1)) P * (w 0 % 2) +
            2 * ((2 ^ P - 1) * 3 ^ oddCount (fun i => w (i + 1)) P) =
          3 ^ oddCount (fun i => w (i + 1)) P *
            (w 0 % 2 + 2 * (2 ^ P - 1)) := by
      rw [Nat.mul_add]
      congr 1
      rw [← Nat.mul_assoc,
        Nat.mul_comm (3 ^ oddCount (fun i => w (i + 1)) P)
          (2 * (2 ^ P - 1))]
    have hle1 : w 0 % 2 + 2 * (2 ^ P - 1) ≤ 2 ^ (P + 1) - 1 := by
      rw [hpow]
      omega
    have h4 : 3 ^ oddCount (fun i => w (i + 1)) P *
          (w 0 % 2 + 2 * (2 ^ P - 1)) ≤
        3 ^ oddCount (fun i => w (i + 1)) P * (2 ^ (P + 1) - 1) :=
      Nat.mul_le_mul_left _ hle1
    have h5 : 3 ^ oddCount (fun i => w (i + 1)) P * (2 ^ (P + 1) - 1) ≤
        (2 ^ (P + 1) - 1) *
          3 ^ (oddCount (fun i => w (i + 1)) P + w 0 % 2) :=
      Nat.le_trans (Nat.mul_le_mul_right _ h3) (Nat.le_of_eq (Nat.mul_comm _ _))
    simp only [wordConstant, oddCount]
    exact Nat.le_trans hstep (Nat.le_trans (Nat.le_of_eq he)
      (Nat.le_trans h4 h5))

/-- (Q6.4) No positive cycle of period `P ≤ 3` exists other than the
    `{1,2}` 2-cycle: period `1` and `3` are impossible outright, and any
    period-`2` return satisfies `x ∈ {1, 2}`. -/
theorem cycle_small_periods {P x : Nat} (hx : 0 < x) (hP : 0 < P)
    (hP3 : P ≤ 3) (h : citer P x = x) :
    P = 2 ∧ (x = 1 ∨ x = 2) := by
  have hs_pos := cycle_odd_pos hx hP h
  have hlt := cycle_denominator_bound hx hP h
  -- `3^s < 2^P ≤ 8` forces `s ≤ 1`; combined with `s ≥ 1` gives `s = 1`.
  have hs_le : oddCount (wordBit x) P ≤ 1 := by
    rcases Nat.lt_or_ge (oddCount (wordBit x) P) 2 with hlt2 | hge2
    · omega
    obtain ⟨t, ht⟩ : ∃ t, oddCount (wordBit x) P = t + 2 :=
      ⟨oddCount (wordBit x) P - 2, by omega⟩
    have h9 : (9 : Nat) ≤ 3 ^ oddCount (wordBit x) P := by
      rw [ht, Nat.pow_add]
      have e : (3 : Nat) ^ 2 = 9 := by decide
      rw [e]
      have h1 : 1 ≤ 3 ^ t := Nat.one_le_pow t 3 (by decide)
      calc (9 : Nat) = 1 * 9 := rfl
        _ ≤ 3 ^ t * 9 := Nat.mul_le_mul_right 9 h1
    have h8 : 2 ^ P ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hP3
    have e8 : (2 : Nat) ^ 3 = 8 := by decide
    rw [e8] at h8
    omega
  have hs : oddCount (wordBit x) P = 1 := by omega
  obtain ⟨i, hiP, hBi0⟩ := wordConstant_of_oddCount_one (wordBit x) P hs
  have hBi : wordB x P = 2 ^ i := hBi0
  have h2 := cycle_affine h
  have hPc : P = 1 ∨ P = 2 ∨ P = 3 := by omega
  rcases hPc with rfl | rfl | rfl
  · -- `s = 1` would need `3^1 < 2^1`, impossible.
    rw [hs] at hlt
    exact absurd hlt (by decide)
  · -- `4x = 3x + 2^i`, `i < 2`: `x = 2^i ∈ {1, 2}`.
    have e2 : (2 : Nat) ^ 2 = 4 := by decide
    have e3 : (3 : Nat) ^ 1 = 3 := by decide
    rw [e2, hs, e3] at h2
    have hxe : x = 2 ^ i := by omega
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact ⟨rfl, Or.inl hxe⟩
    · exact ⟨rfl, Or.inr hxe⟩
  · -- `8x = 3x + 2^i`, `i < 3`: `5x = 2^i ≤ 4` forces `x = 0`.
    have e2 : (2 : Nat) ^ 3 = 8 := by decide
    have e3 : (3 : Nat) ^ 1 = 3 := by decide
    rw [e2, hs, e3] at h2
    have hB4 : 2 ^ i ≤ 4 := by
      have hle := Nat.pow_le_pow_right (by decide : 0 < 2)
        (by omega : i ≤ 2)
      have e4 : (2 : Nat) ^ 2 = 4 := by decide
      rwa [e4] at hle
    omega

end CollatzEmriye.CycleBounds
