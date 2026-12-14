/-
  Half-map climb cylinders. Standalone Lean core only; no mathlib.
  A streak counts input states congruent to 3 modulo 4, not merely odd states.
-/
namespace CollatzEmriye.Streak2Adic

def half (x : Nat) : Nat := (3 * x + 1) / 2

def iter : Nat → Nat → Nat
  | 0, x => x
  | L + 1, x => iter L (half x)

def streak : Nat → Nat → Prop
  | 0, _ => True
  | L + 1, x => x % 4 = 3 ∧ streak L (half x)

def exactStreak (L x : Nat) : Prop := streak L x ∧ ¬ streak (L + 1) x

theorem half_scaled (x : Nat) (hx : x % 4 = 3) :
    2 * (half x + 1) = 3 * (x + 1) := by
  unfold half
  omega

-- The multiplication identity avoids all ambiguity about truncated division.
theorem iterate_scaled (L x : Nat) (hx : streak L x) :
    2 ^ L * (iter L x + 1) = 3 ^ L * (x + 1) := by
  induction L generalizing x with
  | zero => simp [iter]
  | succ L ih =>
    obtain ⟨hhead, htail⟩ := hx
    change 2 ^ (L + 1) * (iter L (half x) + 1) = _
    calc
      _ = 2 * (2 ^ L * (iter L (half x) + 1)) := by
        simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm]
      _ = 2 * (3 ^ L * (half x + 1)) := by rw [ih (half x) htail]
      _ = 3 ^ L * (2 * (half x + 1)) := by
        simp [Nat.mul_left_comm]
      _ = 3 ^ L * (3 * (x + 1)) := by rw [half_scaled x hhead]
      _ = 3 ^ (L + 1) * (x + 1) := by
        simp [Nat.pow_succ, Nat.mul_assoc]

theorem iterate_division (L x : Nat) (hx : streak L x) :
    iter L x + 1 = 3 ^ L * (x + 1) / 2 ^ L := by
  have h := iterate_scaled L x hx
  have hd : 2 ^ L ∣ 3 ^ L * (x + 1) := ⟨iter L x + 1, h.symm⟩
  have hp : 0 < 2 ^ L := Nat.pow_pos (by decide)
  have h2 : 2 ^ L * (iter L x + 1) = 2 ^ L * (3 ^ L * (x + 1) / 2 ^ L) := by
    rw [h, Nat.mul_div_cancel' hd]
  exact Nat.eq_of_mul_eq_mul_left hp h2

-- Unbounded x: these are symbolic Presburger proofs, not bounded tests.
theorem cylinder_1 (x : Nat) : streak 1 x ↔ x % 4 = 3 := by
  simp [streak]

theorem cylinder_2 (x : Nat) : streak 2 x ↔ x % 8 = 7 := by
  show (x % 4 = 3 ∧ streak 1 (half x)) ↔ _
  rw [cylinder_1]
  unfold half
  omega

theorem cylinder_3 (x : Nat) : streak 3 x ↔ x % 16 = 15 := by
  show (x % 4 = 3 ∧ streak 2 (half x)) ↔ _
  rw [cylinder_2]
  unfold half
  omega

theorem cylinder_4 (x : Nat) : streak 4 x ↔ x % 32 = 31 := by
  show (x % 4 = 3 ∧ streak 3 (half x)) ↔ _
  rw [cylinder_3]
  unfold half
  omega

theorem cylinder_5 (x : Nat) : streak 5 x ↔ x % 64 = 63 := by
  show (x % 4 = 3 ∧ streak 4 (half x)) ↔ _
  rw [cylinder_4]
  unfold half
  omega

theorem cylinder_6 (x : Nat) : streak 6 x ↔ x % 128 = 127 := by
  show (x % 4 = 3 ∧ streak 5 (half x)) ↔ _
  rw [cylinder_5]
  unfold half
  omega

theorem exact_cylinder_1 (x : Nat) : exactStreak 1 x ↔ x % 8 = 3 := by
  unfold exactStreak
  rw [cylinder_1, cylinder_2]
  omega

theorem exact_cylinder_2 (x : Nat) : exactStreak 2 x ↔ x % 16 = 7 := by
  unfold exactStreak
  rw [cylinder_2, cylinder_3]
  omega

theorem exact_cylinder_3 (x : Nat) : exactStreak 3 x ↔ x % 32 = 15 := by
  unfold exactStreak
  rw [cylinder_3, cylinder_4]
  omega

theorem exact_cylinder_4 (x : Nat) : exactStreak 4 x ↔ x % 64 = 31 := by
  unfold exactStreak
  rw [cylinder_4, cylinder_5]
  omega

theorem exact_cylinder_5 (x : Nat) : exactStreak 5 x ↔ x % 128 = 63 := by
  unfold exactStreak
  rw [cylinder_5, cylinder_6]
  omega

/-- 2^{L+1} divides 3 * w iff it divides w (coprimality of 2^{L+1} and 3). -/
theorem pow2_dvd_three_mul_iff (L w : Nat) :
    2 ^ (L + 1) ∣ 3 * w ↔ 2 ^ (L + 1) ∣ w := by
  constructor
  · intro h
    exact (Nat.Coprime.pow_left (L + 1) (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left h
  · intro h
    obtain ⟨c, hc⟩ := h
    exact ⟨3 * c, by rw [hc]; exact (Nat.mul_left_comm _ _ _).symm⟩

/-- General cylinder theorem (all L): for odd x, a v2(3x+1)=1 climb streak
    of length >= L holds iff x + 1 ≡ 0 (mod 2^{L+1}), i.e. x ≡ -1 (mod 2^{L+1}). -/
theorem streak_iff_dvd (L x : Nat) (hx : x % 2 = 1) :
    streak L x ↔ 2 ^ (L + 1) ∣ x + 1 := by
  induction L generalizing x with
  | zero =>
    constructor
    · intro _; exact ⟨(x + 1) / 2, by omega⟩
    · intro _; trivial
  | succ L ih =>
    constructor
    · rintro ⟨hhead, htail⟩
      have hodd : half x % 2 = 1 := by unfold half; omega
      obtain ⟨k, hk⟩ := (ih (half x) hodd).mp htail
      have hw : half x + 1 = 3 * ((x + 1) / 2) := by unfold half; omega
      have hdw : 2 ^ (L + 1) ∣ 3 * ((x + 1) / 2) := ⟨k, hw ▸ hk⟩
      obtain ⟨j, hj⟩ := (pow2_dvd_three_mul_iff L ((x + 1) / 2)).mp hdw
      have hx1 : x + 1 = 2 * ((x + 1) / 2) := by omega
      exact ⟨j, by
        rw [hx1, hj, Nat.pow_succ 2 (L + 1), Nat.mul_assoc, Nat.mul_left_comm]⟩
    · rintro ⟨k, hk⟩
      have hsucc : 2 ^ (L + 1) * k = 2 * (2 ^ L * k) := by
        rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm]
      have hpk : 2 ^ (L + 2) * k = 2 * (2 ^ (L + 1) * k) := by
        rw [Nat.pow_succ 2 (L + 1), Nat.mul_assoc, Nat.mul_left_comm]
      have hhead : x % 4 = 3 := by
        have hx4 : x + 1 = 4 * (2 ^ L * k) := by
          calc x + 1 = 2 ^ (L + 2) * k := hk
            _ = 2 * (2 ^ (L + 1) * k) := hpk
            _ = 2 * (2 * (2 ^ L * k)) := by rw [hsucc]
            _ = 4 * (2 ^ L * k) := by omega
        generalize 2 ^ L * k = A at hx4
        omega
      have hkpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h0 | hp
        · rw [h0] at hk; simp at hk
        · exact hp
      have hodd : half x % 2 = 1 := by
        have hh : half x = 3 * (2 ^ (L + 1) * k) - 1 := by
          have hx2 : x + 1 = 2 * (2 ^ (L + 1) * k) := by rw [← hpk, hk]
          unfold half; omega
        have hD : 0 < 2 ^ L * k :=
          Nat.mul_pos (Nat.pow_pos (by decide)) hkpos
        rw [hh, hsucc]; omega
      show x % 4 = 3 ∧ streak L (half x)
      constructor
      · exact hhead
      · apply (ih (half x) hodd).mpr
        have hh1 : half x + 1 = 3 * (2 ^ (L + 1) * k) := by
          have hx2 : x + 1 = 2 * (2 ^ (L + 1) * k) := by rw [← hpk, hk]
          unfold half; omega
        exact ⟨3 * k, hh1.trans (Nat.mul_left_comm (2 ^ (L + 1)) 3 k).symm⟩

end CollatzEmriye.Streak2Adic
