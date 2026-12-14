/-
  Everett injectivity: equal length-k parity vectors force x ≡ y (mod 2^k).
  Standalone Lean 4 core, no mathlib.
-/
namespace CollatzEmriye.Everett

/-- Shortcut Collatz map: one step always divides out a single factor of 2. -/
def cstep (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def citer : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => citer k (cstep x)

/-- The length-k parity vectors of x and y agree. -/
def parityEq (k x y : Nat) : Prop := ∀ i, i < k → citer i x % 2 = citer i y % 2

/-- 2^{L+1} divides 3*w iff it divides w (coprimality of 2^{L+1} and 3). -/
theorem pow2_dvd_three_mul_iff (L w : Nat) :
    2 ^ (L + 1) ∣ 3 * w ↔ 2 ^ (L + 1) ∣ w := by
  constructor
  · intro h
    exact (Nat.Coprime.pow_left (L + 1) (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left h
  · intro h
    obtain ⟨c, hc⟩ := h
    exact ⟨3 * c, by rw [hc]; exact (Nat.mul_left_comm _ _ _).symm⟩

/-- Equal residues give a clean divisibility of the difference. -/
theorem dvd_sub_of_mod_eq {m a b : Nat} (hab : a ≤ b) (h : a % m = b % m) :
    m ∣ b - a := by
  have hle : a / m ≤ b / m := Nat.div_le_div_right hab
  have ha : m * (a / m) + a % m = a := Nat.div_add_mod a m
  have hb : m * (b / m) + b % m = b := Nat.div_add_mod b m
  refine ⟨b / m - a / m, ?_⟩
  have hb2 : m * (b / m) = m * (a / m) + m * (b / m - a / m) := by
    have hsum : b / m - a / m + a / m = b / m := by omega
    calc m * (b / m) = m * ((b / m - a / m) + a / m) := by rw [hsum]
      _ = m * (b / m - a / m) + m * (a / m) := Nat.mul_add _ _ _
      _ = m * (a / m) + m * (b / m - a / m) := Nat.add_comm _ _
  omega

/-- Everett: the parity vector of length k determines x modulo 2^k. -/
theorem everett_bijection (k x y : Nat) (h : parityEq k x y) :
    x % 2 ^ k = y % 2 ^ k := by
  induction k generalizing x y with
  | zero => exact (Nat.mod_one x).trans (Nat.mod_one y).symm
  | succ k ih =>
    have h0 : x % 2 = y % 2 := h 0 (Nat.succ_pos k)
    have htail : parityEq k (cstep x) (cstep y) := by
      intro i hi
      exact h (i + 1) (by omega)
    have hih := ih (cstep x) (cstep y) htail
    by_cases he : x % 2 = 0
    · have hye : y % 2 = 0 := by omega
      have hxs : cstep x = x / 2 := by simp [cstep, he]
      have hys : cstep y = y / 2 := by simp [cstep, hye]
      rw [hxs, hys] at hih
      have hx2 : 2 * (x / 2) = x := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero he)
      have hy2 : 2 * (y / 2) = y := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hye)
      rcases Nat.le_total x y with hxy | hxy
      · have hab : x / 2 ≤ y / 2 := Nat.div_le_div_right hxy
        obtain ⟨t, ht⟩ := dvd_sub_of_mod_eq hab hih
        have hdif : y - x = 2 ^ (k + 1) * t := by
          have h1 : y - x = 2 * (2 ^ k * t) := by omega
          rw [h1, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k), ← Nat.pow_succ]
        have hyx : y = x + 2 ^ (k + 1) * t := by omega
        rw [hyx, Nat.add_mul_mod_self_left]
      · have hab : y / 2 ≤ x / 2 := Nat.div_le_div_right hxy
        obtain ⟨t, ht⟩ := dvd_sub_of_mod_eq hab hih.symm
        have hdif : x - y = 2 ^ (k + 1) * t := by
          have h1 : x - y = 2 * (2 ^ k * t) := by omega
          rw [h1, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k), ← Nat.pow_succ]
        have hxy2 : x = y + 2 ^ (k + 1) * t := by omega
        rw [hxy2, Nat.add_mul_mod_self_left]
    · have hne : ¬ y % 2 = 0 := by omega
      have hxs : cstep x = (3 * x + 1) / 2 := by simp [cstep, he]
      have hys : cstep y = (3 * y + 1) / 2 := by simp [cstep, hne]
      rw [hxs, hys] at hih
      have hx3 : 2 * ((3 * x + 1) / 2) = 3 * x + 1 :=
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (by omega))
      have hy3 : 2 * ((3 * y + 1) / 2) = 3 * y + 1 :=
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (by omega))
      rcases Nat.le_total x y with hxy | hxy
      · have hab : (3 * x + 1) / 2 ≤ (3 * y + 1) / 2 :=
          Nat.div_le_div_right (by omega)
        obtain ⟨t, ht⟩ := dvd_sub_of_mod_eq hab hih
        have hQ : 3 * (y - x) = 2 * (2 ^ k * t) := by omega
        have hdvd : 2 ^ (k + 1) ∣ 3 * (y - x) :=
          ⟨t, by rw [hQ, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k), ← Nat.pow_succ]⟩
        obtain ⟨s, hs⟩ := (pow2_dvd_three_mul_iff k (y - x)).mp hdvd
        have hyx : y = x + 2 ^ (k + 1) * s := by omega
        rw [hyx, Nat.add_mul_mod_self_left]
      · have hab : (3 * y + 1) / 2 ≤ (3 * x + 1) / 2 :=
          Nat.div_le_div_right (by omega)
        obtain ⟨t, ht⟩ := dvd_sub_of_mod_eq hab hih.symm
        have hQ : 3 * (x - y) = 2 * (2 ^ k * t) := by omega
        have hdvd : 2 ^ (k + 1) ∣ 3 * (x - y) :=
          ⟨t, by rw [hQ, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k), ← Nat.pow_succ]⟩
        obtain ⟨s, hs⟩ := (pow2_dvd_three_mul_iff k (x - y)).mp hdvd
        have hxy2 : x = y + 2 ^ (k + 1) * s := by omega
        rw [hxy2, Nat.add_mul_mod_self_left]

end CollatzEmriye.Everett
