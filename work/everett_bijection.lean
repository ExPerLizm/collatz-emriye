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

/-- `2 ^ k` is always positive. -/
theorem pow2_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

/-- One-step unfolding of `citer`. -/
theorem citer_succ (i x : Nat) : citer (i + 1) x = citer i (cstep x) := rfl

/-- For `i ≤ k`, `citer i (a + 2^k * t)` differs from `citer i a` by a multiple
    of `2 ^ (k - i)`. -/
theorem citer_add_pow2_mul (i k a t : Nat) (h : i ≤ k) :
    ∃ s, citer i (a + 2 ^ k * t) = citer i a + 2 ^ (k - i) * s := by
  induction i generalizing k a t with
  | zero =>
    exact ⟨t, rfl⟩
  | succ i ih =>
    cases k with
    | zero => exact absurd h (by omega)
    | succ k =>
      have hi : i ≤ k := by omega
      have hp2 : 2 ^ (k + 1) * t = 2 * (2 ^ k * t) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
      by_cases ha : a % 2 = 0
      · have hpar : (a + 2 ^ (k + 1) * t) % 2 = 0 := by
          rw [hp2, Nat.add_mul_mod_self_left]; exact ha
        have hstep : cstep (a + 2 ^ (k + 1) * t) = cstep a + 2 ^ k * t := by
          have hsb : cstep (a + 2 ^ (k + 1) * t) = (a + 2 ^ (k + 1) * t) / 2 := by
            simp [cstep, hpar]
          have hsa : cstep a = a / 2 := by simp [cstep, ha]
          rw [hsb, hsa, hp2]; omega
        obtain ⟨s, hs⟩ := ih k (cstep a) t hi
        refine ⟨s, ?_⟩
        rw [citer_succ, hstep]
        have he : k + 1 - (i + 1) = k - i := by omega
        rw [he]
        exact hs
      · have hpar : (a + 2 ^ (k + 1) * t) % 2 = 1 := by
          rw [hp2, Nat.add_mul_mod_self_left]; omega
        have hparN : ¬ (a + 2 ^ (k + 1) * t) % 2 = 0 := by omega
        have hmt : 2 ^ k * (3 * t) = 3 * (2 ^ k * t) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ k) 3, Nat.mul_assoc]
        have hstep : cstep (a + 2 ^ (k + 1) * t) = cstep a + 2 ^ k * (3 * t) := by
          have hsb : cstep (a + 2 ^ (k + 1) * t) = (3 * (a + 2 ^ (k + 1) * t) + 1) / 2 := by
            simp [cstep, hparN]
          have hsa : cstep a = (3 * a + 1) / 2 := by simp [cstep, ha]
          rw [hsb, hsa, hp2, hmt]; omega
        obtain ⟨s, hs⟩ := ih k (cstep a) (3 * t) hi
        refine ⟨s, ?_⟩
        rw [citer_succ, hstep]
        have he : k + 1 - (i + 1) = k - i := by omega
        rw [he]
        exact hs

/-- For `i < k`, adding a `2 ^ k`-multiple does not change the `i`-th parity bit. -/
theorem citer_parity_add (i k a t : Nat) (h : i < k) :
    citer i (a + 2 ^ k * t) % 2 = citer i a % 2 := by
  obtain ⟨s, hs⟩ := citer_add_pow2_mul i k a t (Nat.le_of_lt h)
  have h2 : k - i = (k - i - 1) + 1 := by omega
  have hform : (2 ^ (k - i - 1) * 2) * s = 2 * (2 ^ (k - i - 1) * s) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (k - i - 1)) 2]
  rw [hs, h2, Nat.pow_succ, hform, Nat.add_mul_mod_self_left]

/-- `3` divides `2 ^ (2j+1) + 1` (since `4 ≡ 1 mod 3`). -/
theorem dvd_three_pow2 (j : Nat) : 3 ∣ 2 ^ (2 * j + 1) + 1 := by
  induction j with
  | zero => exact ⟨1, by decide⟩
  | succ j ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨4 * w - 1, ?_⟩
    have hpow : 2 ^ (2 * (j + 1) + 1) = 4 * 2 ^ (2 * j + 1) := by
      have he : 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 := by omega
      rw [he, Nat.pow_succ, Nat.pow_succ]; omega
    rw [hpow]; omega

/-- An explicit 2-adic inverse of `3`: `3 * u = 2^k * 2^(k+1) + 1`. -/
theorem three_mul_unit (k : Nat) :
    3 * ((2 ^ (2 * k + 1) + 1) / 3) = 2 ^ k * 2 ^ (k + 1) + 1 := by
  have h := Nat.mul_div_cancel' (dvd_three_pow2 k)
  rw [h]
  have he : 2 * k + 1 = k + (k + 1) := by omega
  rw [he, Nat.pow_add]

/-- Everett surjectivity: every length-`k` parity word is realised by some
    `x < 2 ^ k`. -/
theorem everett_surj (k : Nat) (f : Nat → Nat) :
    ∃ x, x < 2 ^ k ∧ ∀ i, i < k → citer i x % 2 = f i % 2 := by
  induction k generalizing f with
  | zero =>
    refine ⟨0, by decide, ?_⟩
    intro i hi
    exact absurd hi (by omega)
  | succ k ih =>
    obtain ⟨y, hy, htail⟩ := ih (fun i => f (i + 1))
    by_cases hb : f 0 % 2 = 0
    · -- leading bit 0: take x = 2y, then cstep x = y
      have hc0 : cstep (2 * y) = y := by
        have he : (2 * y) % 2 = 0 := by omega
        have h1 : cstep (2 * y) = (2 * y) / 2 := by simp [cstep, he]
        rw [h1]; omega
      refine ⟨2 * y, ?_, ?_⟩
      · have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
        rw [hpow]; omega
      · intro i hi
        cases i with
        | zero =>
          show (2 * y) % 2 = f 0 % 2
          omega
        | succ j =>
          have hj : j < k := by omega
          rw [citer_succ, hc0]
          exact htail j hj
    · -- leading bit 1: take x = 2*(u*c)+1 where 3u ≡ 1 mod 2^(k+1) and c ≡ y-2 mod 2^k
      have hb1 : f 0 % 2 = 1 := by omega
      let u : Nat := (2 ^ (2 * k + 1) + 1) / 3
      have hu : 3 * u = 2 ^ k * 2 ^ (k + 1) + 1 := three_mul_unit k
      let c : Nat := y + 2 * 2 ^ k - 2
      have hc_def : c = y + 2 * 2 ^ k - 2 := rfl
      have hpos2 : 0 < 2 ^ k := pow2_pos k
      have hc2 : c + 2 = y + 2 * 2 ^ k := by omega
      have hkey : 3 * (u * c) + 2 = y + 2 ^ k * (2 + 2 ^ (k + 1) * c) := by
        have h1 : 3 * (u * c) + 2 = (3 * u) * c + 2 := by rw [Nat.mul_assoc]
        rw [h1, hu]
        have hdist : (2 ^ k * 2 ^ (k + 1) + 1) * c + 2 = 2 ^ k * (2 ^ (k + 1) * c) + (c + 2) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
        rw [hdist, Nat.mul_add, hc2]; omega
      let x0 : Nat := 2 * (u * c) + 1
      have hx0_def : x0 = 2 * (u * c) + 1 := rfl
      have hxs : cstep x0 = 3 * (u * c) + 2 := by
        have hne : ¬ x0 % 2 = 0 := by rw [hx0_def]; omega
        have h1 : cstep x0 = (3 * x0 + 1) / 2 := by simp [cstep, hne]
        rw [h1, hx0_def]; omega
      have hxpar : ∀ i, i < k + 1 → citer i x0 % 2 = f i % 2 := by
        intro i hi
        cases i with
        | zero =>
          show x0 % 2 = f 0 % 2
          rw [hx0_def]; omega
        | succ j =>
          have hj : j < k := by omega
          rw [citer_succ, hxs, hkey]
          exact (citer_parity_add j k y (2 + 2 ^ (k + 1) * c) hj).trans (htail j hj)
      -- reduce x0 modulo 2^(k+1); all `k+1` parity bits are preserved
      refine ⟨x0 % 2 ^ (k + 1), Nat.mod_lt _ (pow2_pos _), ?_⟩
      intro i hi
      have hpc := citer_parity_add i (k + 1) (x0 % 2 ^ (k + 1)) (x0 / 2 ^ (k + 1)) hi
      have hdec : x0 = x0 % 2 ^ (k + 1) + 2 ^ (k + 1) * (x0 / 2 ^ (k + 1)) := by
        have h := Nat.div_add_mod x0 (2 ^ (k + 1))
        omega
      rw [← hdec] at hpc
      exact hpc.symm.trans (hxpar i hi)

end CollatzEmriye.Everett
