/-
  Divergence structure: block map, carry identity, and re-entry forcing.
  Standalone Lean core only; no mathlib.

  Conventions match work/L6_streak_2adic.lean and work/STREAK_LEMMA.md:
  h(x) = (3x+1)/2 on streak inputs; a climb streak of length >= L at odd x
  holds iff 2^{L+1} | x+1; write x+1 = 2^{L+1} * u with u the odd part.

  New content:
  * exact endpoint x_L = 2 * 3^L * u - 1 (iter_eq_of_dvd);
  * the carry identity 3^{L+1} u - 2^{v-1} y = 1 linking the streak
    odd part u to the next odd state y = (3 x_L + 1) / 2^v (post_streak);
  * the re-entry forcing relation: if y itself opens a new streak of
    length >= L', i.e. y + 1 = 2^{L'+1} u', then
    2^{L'+v} u' = 3^{L+1} u + 2^{v-1} - 1 (reentry_combine),
    hence 2^{L'+v} | 3^{L+1} u + 2^{v-1} - 1 (reentry_dvd):
    each consecutive re-entry at length L' forces the previous entry's
    odd part u into ONE residue class modulo 2^{L'+v};
  * the mission's block form block(x,L,v) = 3^{L+1}(x+1)/2^{L+v} - 1
    together with its exact quotient-remainder identity
    3^{L+1}(x+1) = 2^{L+v} y + 2^{L+1} (block_identity) and
    block x L v + 1 = y (block_succ), i.e. block + 1 is the next odd
    state and the truncated division drops exactly the remainder 2^{L+1}.
-/
namespace CollatzEmriye.DivergenceStructure

def half (x : Nat) : Nat := (3 * x + 1) / 2

def iter : Nat → Nat → Nat
  | 0, x => x
  | L + 1, x => iter L (half x)

def streak : Nat → Nat → Prop
  | 0, _ => True
  | L + 1, x => x % 4 = 3 ∧ streak L (half x)

/-- The mission's block form; equals next-odd-state minus one. -/
def block (x L v : Nat) : Nat := (3 ^ (L + 1) * (x + 1)) / 2 ^ (L + v) - 1

theorem half_scaled (x : Nat) (hx : x % 4 = 3) :
    2 * (half x + 1) = 3 * (x + 1) := by
  unfold half
  omega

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

/-- 2^{L+1} divides 3 * w iff it divides w (coprimality of 2^{L+1} and 3). -/
theorem pow2_dvd_three_mul_iff (L w : Nat) :
    2 ^ (L + 1) ∣ 3 * w ↔ 2 ^ (L + 1) ∣ w := by
  constructor
  · intro h
    exact (Nat.Coprime.pow_left (L + 1) (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left h
  · intro h
    obtain ⟨c, hc⟩ := h
    exact ⟨3 * c, by rw [hc]; exact (Nat.mul_left_comm _ _ _).symm⟩

/-- General cylinder theorem (all L): streak >= L iff 2^{L+1} | x+1. -/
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

/-- The odd part of x + 1 is positive whenever x + 1 = 2^{L+1} * u. -/
theorem oddpart_pos (L x u : Nat) (hu : x + 1 = 2 ^ (L + 1) * u) : 0 < u := by
  rcases Nat.eq_zero_or_pos u with h0 | hp
  · rw [h0, Nat.mul_zero] at hu
    exact absurd hu (Nat.succ_ne_zero x)
  · exact hp

/-- Exact endpoint: an L-streak seed x = 2^{L+1} u - 1 lands on
    x_L = 2 * 3^L * u - 1. -/
theorem iter_eq_of_dvd (L x u : Nat) (hx : streak L x)
    (hu : x + 1 = 2 ^ (L + 1) * u) :
    iter L x = 2 * 3 ^ L * u - 1 := by
  have h := iterate_scaled L x hx
  rw [hu] at h
  have h2 : 3 ^ L * (2 ^ (L + 1) * u) = 2 ^ L * (2 * (3 ^ L * u)) := by
    calc 3 ^ L * (2 ^ (L + 1) * u)
        = 2 ^ (L + 1) * (3 ^ L * u) := Nat.mul_left_comm _ _ _
      _ = 2 ^ L * 2 * (3 ^ L * u) := by rw [Nat.pow_succ]
      _ = 2 ^ L * (2 * (3 ^ L * u)) := Nat.mul_assoc _ _ _
  have h3 : iter L x + 1 = 2 * (3 ^ L * u) :=
    Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide) : 0 < 2 ^ L)
      (h.trans h2)
  have h4 : iter L x + 1 - 1 = 2 * (3 ^ L * u) - 1 := congrArg (· - 1) h3
  rw [Nat.add_sub_cancel] at h4
  rw [Nat.mul_assoc]
  exact h4

/-- Doubling form of the exit: 3 x_L + 1 = 2 * (3^{L+1} u - 1), so the
    exit valuation is v = 1 + v2(3^{L+1} u - 1) >= 2. -/
theorem exit_double (L x u : Nat) (hx : streak L x)
    (hu : x + 1 = 2 ^ (L + 1) * u) :
    3 * iter L x + 1 = 2 * (3 ^ (L + 1) * u - 1) := by
  have hiter := iter_eq_of_dvd L x u hx hu
  have hu0 : 0 < u := oddpart_pos L x u hu
  have hW : 0 < 3 ^ L * u := Nat.mul_pos (Nat.pow_pos (by decide)) hu0
  have hpow2 : 3 ^ (L + 1) * u = 3 * (3 ^ L * u) := by
    rw [Nat.pow_succ, Nat.mul_comm (3 ^ L) 3, Nat.mul_assoc]
  rw [hpow2]
  generalize hw : 3 ^ L * u = w
  have hiter2 : iter L x = 2 * (3 ^ L * u) - 1 := by
    rw [Nat.mul_assoc] at hiter; exact hiter
  rw [hw] at hiter2 hW
  omega

/-- The carry identity: with y = (3 x_L + 1) / 2^v the next odd state,
    2^{v-1} * y = 3^{L+1} * u - 1, i.e. 3^{L+1} u - 2^{v-1} y = 1.
    Equivalently u ≡ 3^{-(L+1)} (mod 2^{v-1}): the prescribed-exit class. -/
theorem post_streak (L v x u y : Nat) (hx : streak L x)
    (hu : x + 1 = 2 ^ (L + 1) * u) (hv : 0 < v)
    (hdy : 2 ^ v ∣ 3 * iter L x + 1)
    (hy : y = (3 * iter L x + 1) / 2 ^ v) :
    2 ^ (v - 1) * y = 3 ^ (L + 1) * u - 1 := by
  have h2v : 2 ^ v = 2 ^ (v - 1) * 2 := by
    obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
    exact Nat.pow_succ 2 w
  have hmul : 2 ^ v * y = 3 * iter L x + 1 := by
    rw [hy]; exact Nat.mul_div_cancel' hdy
  rw [h2v, exit_double L x u hx hu, Nat.mul_assoc, Nat.mul_left_comm] at hmul
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmul

/-- Re-entry forcing: if the next odd state y itself opens a streak of
    length >= L' (y + 1 = 2^{L'+1} u'), then
    2^{L'+v} * u' = 3^{L+1} * u + 2^{v-1} - 1.
    Hence u is forced into the single class
    u ≡ -2^{v-1} 3^{-(L+1)} + 3^{-(L+1)} (mod 2^{L'+v}); concretely
    3^{L+1} u ≡ 1 - 2^{v-1} (mod 2^{L'+v}). -/
theorem reentry_combine (L v L' u u' y : Nat) (hv : 0 < v)
    (hcarry : 2 ^ (v - 1) * y = 3 ^ (L + 1) * u - 1)
    (hnext : y + 1 = 2 ^ (L' + 1) * u') (hu : 0 < u) :
    2 ^ (L' + v) * u' = 3 ^ (L + 1) * u + 2 ^ (v - 1) - 1 := by
  have h2 : 2 ^ (L' + v) = 2 ^ (v - 1) * 2 ^ (L' + 1) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hpu : 0 < 3 ^ (L + 1) * u :=
    Nat.mul_pos (Nat.pow_pos (by decide)) hu
  rw [h2, Nat.mul_assoc, ← hnext, Nat.mul_succ, hcarry]
  exact (Nat.sub_add_comm hpu).symm

/-- Divisibility form of re-entry forcing: a consecutive re-entry at
    length L' after exit v forces
    2^{L'+v} ∣ 3^{L+1} u + 2^{v-1} - 1. -/
theorem reentry_dvd (L v L' x u y : Nat) (hy : y % 2 = 1)
    (hu : x + 1 = 2 ^ (L + 1) * u) (hv : 0 < v)
    (hcarry : 2 ^ (v - 1) * y = 3 ^ (L + 1) * u - 1)
    (hstreak : streak L' y) :
    2 ^ (L' + v) ∣ 3 ^ (L + 1) * u + 2 ^ (v - 1) - 1 := by
  obtain ⟨u', hu'⟩ := (streak_iff_dvd L' y hy).mp hstreak
  exact ⟨u', (reentry_combine L v L' u u' y hv hcarry hu'
    (oddpart_pos L x u hu)).symm⟩

/-- Exact quotient-remainder form of the block multiplier:
    3^{L+1} (x+1) = 2^{L+v} * y + 2^{L+1}.
    The truncated division in `block` drops precisely the remainder
    2^{L+1} < 2^{L+v} (for v >= 2). -/
theorem block_identity (L v x u y : Nat)
    (hu : x + 1 = 2 ^ (L + 1) * u) (hv : 0 < v)
    (hcarry : 2 ^ (v - 1) * y = 3 ^ (L + 1) * u - 1) :
    3 ^ (L + 1) * (x + 1) = 2 ^ (L + v) * y + 2 ^ (L + 1) := by
  have hu0 : 0 < u := oddpart_pos L x u hu
  have hpu : 0 < 3 ^ (L + 1) * u :=
    Nat.mul_pos (Nat.pow_pos (by decide)) hu0
  have hU : 3 ^ (L + 1) * u = 2 ^ (v - 1) * y + 1 := by omega
  rw [hu, Nat.mul_left_comm (3 ^ (L + 1)) (2 ^ (L + 1)) u, hU,
      Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc (2 ^ (L + 1)) (2 ^ (v - 1)) y,
      ← Nat.pow_add, show L + 1 + (v - 1) = L + v from by omega]

/-- block x L v + 1 is exactly the next odd state y. -/
theorem block_succ (L v x u y : Nat)
    (hu : x + 1 = 2 ^ (L + 1) * u) (hv : 2 ≤ v)
    (hcarry : 2 ^ (v - 1) * y = 3 ^ (L + 1) * u - 1) (hy0 : 0 < y) :
    block x L v + 1 = y := by
  have hpos : 0 < 2 ^ (L + v) := Nat.pow_pos (by decide)
  have hlt : 2 ^ (L + 1) < 2 ^ (L + v) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have hd : 3 ^ (L + 1) * (x + 1) / 2 ^ (L + v) = y := by
    rw [block_identity L v x u y hu (by omega) hcarry, Nat.add_comm,
        Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add]
  unfold block
  rw [hd]
  omega

end CollatzEmriye.DivergenceStructure
