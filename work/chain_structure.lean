/-
  Collatz-Emriye — Chain Structure Layer (T1, T2, T4)
  Divergence as a first-order object: computable v2/oddPart, the block-chain
  relation, and the iterated exact-valuation identity

      2^{C_j} * u_j = 3^{A_j} * u_0 + B_j        (the (*) system)

  where c_i = v_i - 1 + a_{i+1}, A_j = Σa_i, C_j = Σc_i and
  B_{j+1} = 3^{a_j} B_j + 2^{C_j} (2^{v_j - 1} - 1). Pure Lean 4 core, 0 sorry.
-/

namespace CollatzEmriye.ChainStructure

/- T1: computable 2-adic valuation via fuel-bounded structural recursion. -/
def v2aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n % 2 = 0 then v2aux fuel (n / 2) + 1 else 0

def v2 (n : Nat) : Nat := v2aux n n

def oddPart (n : Nat) : Nat := n / 2 ^ v2 n

theorem v2aux_odd (fuel n : Nat) (h : n % 2 = 1) : v2aux (fuel + 1) n = 0 := by
  show (if n % 2 = 0 then v2aux fuel (n / 2) + 1 else 0) = 0
  simp [h]

theorem v2aux_even (fuel n : Nat) (h : n % 2 = 0) :
    v2aux (fuel + 1) n = v2aux fuel (n / 2) + 1 := by
  show (if n % 2 = 0 then v2aux fuel (n / 2) + 1 else 0) = _
  simp [h]

/-- Fuel is irrelevant once it dominates the argument. -/
theorem v2aux_stable (f g n : Nat) (hn : 0 < n) (hf : n ≤ f) (hg : n ≤ g) :
    v2aux f n = v2aux g n := by
  induction f generalizing n g with
  | zero => omega
  | succ f ih =>
    by_cases h : n % 2 = 0
    · have hn2 : 2 ≤ n := Nat.le_of_dvd hn ⟨n / 2, by omega⟩
      have hp : 0 < n / 2 := Nat.div_pos hn2 (by decide)
      obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      rw [v2aux_even f n h, v2aux_even g' n h]
      exact congrArg (· + 1) (ih _ _ hp (by omega) (by omega))
    · have h1 : n % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
        exact absurd h0 h; exact h1
      obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      rw [v2aux_odd f n h1, v2aux_odd g' n h1]

theorem v2_odd (n : Nat) (h : n % 2 = 1) : v2 n = 0 := by
  show v2aux n n = 0
  rcases n with _ | m
  · rfl
  · exact v2aux_odd m (m + 1) h

theorem v2_even (n : Nat) (h : n % 2 = 0) (h2 : 2 ≤ n) :
    v2 n = v2 (n / 2) + 1 := by
  show v2aux n n = v2aux (n / 2) (n / 2) + 1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : 0 < (m + 1) / 2 := Nat.div_pos (by omega) (by decide)
  rw [v2aux_even m (m + 1) h]
  exact congrArg (· + 1)
    (v2aux_stable m ((m + 1) / 2) ((m + 1) / 2) hp (by omega) (Nat.le_refl _))

/-- T1 spec with fuel: n = 2^{v} * (n / 2^{v}) and the odd part is odd. -/
theorem oddPart_spec_aux (fuel n : Nat) (hn : 0 < n) (hle : n ≤ fuel) :
    n = 2 ^ v2aux fuel n * (n / 2 ^ v2aux fuel n)
      ∧ (n / 2 ^ v2aux fuel n) % 2 = 1 := by
  induction fuel generalizing n with
  | zero => omega
  | succ f ih =>
    by_cases h : n % 2 = 0
    · have hn2 : 2 ≤ n := Nat.le_of_dvd hn ⟨n / 2, by omega⟩
      have hp : 0 < n / 2 := Nat.div_pos hn2 (by decide)
      have hle' : n / 2 ≤ f := by omega
      obtain ⟨e, eo⟩ := ih (n / 2) hp hle'
      have hv : v2aux (f + 1) n = v2aux f (n / 2) + 1 := v2aux_even f n h
      have e2 : n / (2 ^ v2aux f (n / 2) * 2)
          = n / 2 / 2 ^ v2aux f (n / 2) := by
        rw [Nat.mul_comm (2 ^ v2aux f (n / 2)) 2, ← Nat.div_div_eq_div_mul]
      constructor
      · have hdn : 2 * (n / 2) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)
        calc n = 2 * (n / 2) := hdn.symm
          _ = (2 ^ v2aux f (n / 2) * 2) * (n / 2 / 2 ^ v2aux f (n / 2)) := by
            calc 2 * (n / 2)
                = 2 * (2 ^ v2aux f (n / 2) * (n / 2 / 2 ^ v2aux f (n / 2))) :=
              congrArg (fun t => 2 * t) e
              _ = (2 ^ v2aux f (n / 2) * 2) * (n / 2 / 2 ^ v2aux f (n / 2)) := by
                rw [Nat.mul_left_comm 2 (2 ^ v2aux f (n / 2)) _, Nat.mul_assoc]
          _ = 2 ^ v2aux (f + 1) n * (n / 2 ^ v2aux (f + 1) n) := by
            rw [hv, Nat.pow_succ, e2]
      · rw [hv, Nat.pow_succ, Nat.mul_comm (2 ^ v2aux f (n / 2)) 2,
            ← Nat.div_div_eq_div_mul]
        exact eo
    · have h1 : n % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
        exact absurd h0 h; exact h1
      rw [v2aux_odd f n h1]
      constructor <;> simp [h1]

/-- T1 spec: n = 2^{v2 n} * oddPart n with oddPart odd (for 0 < n). -/
theorem oddPart_spec (n : Nat) (hn : 0 < n) :
    n = 2 ^ v2 n * oddPart n ∧ oddPart n % 2 = 1 := by
  obtain ⟨e, eo⟩ := oddPart_spec_aux n n hn (Nat.le_refl n)
  show n = 2 ^ v2aux n n * (n / 2 ^ v2aux n n) ∧ (n / 2 ^ v2aux n n) % 2 = 1
  exact ⟨e, eo⟩

/- T2: block and chain packaging. -/

/-- A block step: odd x with x+1 = 2^{L+1}u opens an L-streak, exits at
    valuation v, and lands on odd y with 2^{v-1} y = 3^{L+1} u - 1. -/
structure BlockStep (x L v u y : Nat) : Prop where
  xodd : x % 2 = 1
  entry : x + 1 = 2 ^ (L + 1) * u
  uodd : u % 2 = 1
  vpos : 2 ≤ v
  carry : 2 ^ (v - 1) * y = 3 ^ (L + 1) * u - 1
  yodd : y % 2 = 1

/- T4: the iterated exact identity. -/

def cumSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => cumSum f j + f j

/-- Compression power of step i: c_i = v_i - 1 + a_{i+1}. -/
def comp (a v : Nat → Nat) (i : Nat) : Nat := v i - 1 + a (i + 1)

/-- Carry accumulator B_j. -/
def carryB (a v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => 3 ^ (a j) * carryB a v j
      + 2 ^ cumSum (comp a v) j * (2 ^ (v j - 1) - 1)

/-- T4 / (*): the exact iterated identity for the block chain,
    under the per-step equation
      2^{v_i-1+a_{i+1}} u_{i+1} = 3^{a_i} u_i + 2^{v_i-1} - 1. -/
theorem chain_exact (a v u : Nat → Nat)
    (hstep : ∀ i, 2 ^ comp a v i * u (i + 1)
        = 3 ^ (a i) * u i + (2 ^ (v i - 1) - 1)) (j : Nat) :
    2 ^ cumSum (comp a v) j * u j
      = 3 ^ cumSum a j * u 0 + carryB a v j := by
  induction j with
  | zero => simp [cumSum, carryB]
  | succ j ih =>
    have hC : cumSum (comp a v) (j + 1) = cumSum (comp a v) j + comp a v j := rfl
    have hA : cumSum a (j + 1) = cumSum a j + a j := rfl
    rw [hC, Nat.pow_add, Nat.mul_assoc, hstep j]
    calc 2 ^ cumSum (comp a v) j * (3 ^ a j * u j + (2 ^ (v j - 1) - 1))
        = 3 ^ a j * (2 ^ cumSum (comp a v) j * u j)
            + 2 ^ cumSum (comp a v) j * (2 ^ (v j - 1) - 1) := by
          rw [Nat.mul_add, Nat.mul_left_comm]
      _ = 3 ^ a j * (3 ^ cumSum a j * u 0 + carryB a v j)
            + 2 ^ cumSum (comp a v) j * (2 ^ (v j - 1) - 1) := by rw [ih]
      _ = 3 ^ cumSum a (j + 1) * u 0 + carryB a v (j + 1) := by
          have hB : carryB a v (j + 1)
              = 3 ^ a j * carryB a v j
                + 2 ^ cumSum (comp a v) j * (2 ^ (v j - 1) - 1) := rfl
          rw [hB, hA, Nat.pow_add, Nat.mul_add, Nat.add_assoc,
              Nat.mul_left_comm (3 ^ a j) (3 ^ cumSum a j) (u 0),
              Nat.mul_assoc (3 ^ cumSum a j) (3 ^ a j) (u 0)]

/-- Divisibility corollary of (*): 2^{C_j} divides 3^{A_j} u_0 + B_j. -/
theorem chain_dvd (a v u : Nat → Nat)
    (hstep : ∀ i, 2 ^ comp a v i * u (i + 1)
        = 3 ^ (a i) * u i + (2 ^ (v i - 1) - 1)) (j : Nat) :
    2 ^ cumSum (comp a v) j ∣ 3 ^ cumSum a j * u 0 + carryB a v j :=
  ⟨u j, (chain_exact a v u hstep j).symm⟩

/-- Exact-valuation strictness: if u_{j+1} is odd, the (*) identity cannot
    hold mod 2^{C_{j+1}+1} — v2(3^{A}u_0 + B) = C exactly, not more. -/
theorem exact_valuation (a v u : Nat → Nat)
    (hstep : ∀ i, 2 ^ comp a v i * u (i + 1)
        = 3 ^ (a i) * u i + (2 ^ (v i - 1) - 1))
    (j : Nat) (hodd : u (j + 1) % 2 = 1) :
    ¬ (2 ^ (cumSum (comp a v) (j + 1) + 1)
        ∣ 3 ^ cumSum a (j + 1) * u 0 + carryB a v (j + 1)) := by
  intro hdvd
  have hid := chain_exact a v u hstep (j + 1)
  rw [Nat.pow_add, Nat.pow_one] at hdvd
  obtain ⟨w, hw⟩ := hdvd
  rw [Nat.mul_assoc] at hw
  have hEq : u (j + 1) = 2 * w :=
    Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide) : 0 < 2 ^ _) (hid.trans hw)
  rw [hEq] at hodd
  simp at hodd

/-- T5 density bound: 3^{A_j} ≤ u_j · 2^{C_j} — the carry B_j ≥ 0 makes the
    inequality unconditional; divergence content requires an upper cap on u_j. -/
theorem density_bound (a v u : Nat → Nat)
    (hstep : ∀ i, 2 ^ comp a v i * u (i + 1)
        = 3 ^ (a i) * u i + (2 ^ (v i - 1) - 1)) (j : Nat)
    (hu0 : 0 < u 0) :
    3 ^ cumSum a j ≤ u j * 2 ^ cumSum (comp a v) j := by
  have hid := chain_exact a v u hstep j
  have hle : 3 ^ cumSum a j * u 0 ≤ 2 ^ cumSum (comp a v) j * u j := by
    rw [hid]
    omega
  have h3 : 3 ^ cumSum a j ≤ 3 ^ cumSum a j * u 0 := by
    calc 3 ^ cumSum a j = 3 ^ cumSum a j * 1 := (Nat.mul_one _).symm
      _ ≤ 3 ^ cumSum a j * u 0 := Nat.mul_le_mul (Nat.le_refl _) hu0
  calc 3 ^ cumSum a j ≤ 3 ^ cumSum a j * u 0 := h3
    _ ≤ 2 ^ cumSum (comp a v) j * u j := hle
    _ = u j * 2 ^ cumSum (comp a v) j := Nat.mul_comm _ _

/-- Bounded-entry corollary: if u_i ≤ U for all i, then 3^{A_j} ≤ U·2^{C_j}. -/
theorem density_bound_of_le (a v u : Nat → Nat)
    (hstep : ∀ i, 2 ^ comp a v i * u (i + 1)
        = 3 ^ (a i) * u i + (2 ^ (v i - 1) - 1))
    (U : Nat) (hU : ∀ i, u i ≤ U) (j : Nat) (hu0 : 0 < u 0) :
    3 ^ cumSum a j ≤ U * 2 ^ cumSum (comp a v) j := by
  have h := density_bound a v u hstep j hu0
  have h2 : u j * 2 ^ cumSum (comp a v) j ≤ U * 2 ^ cumSum (comp a v) j :=
    Nat.mul_le_mul (hU j) (Nat.le_refl _)
  exact Nat.le_trans h h2

/-- T6 repayment dichotomy: either the exit valuation is at most L+2, or
    3^{L+1} u sits in the single exceptional class 1 mod 2^{L+2}. -/
theorem repay_dichotomy (L v y u : Nat)
    (hcarry : 2 ^ (v - 1) * y = 3 ^ (L + 1) * u - 1)
    (_hy : y % 2 = 1) (hu : 0 < u) :
    v ≤ L + 2 ∨ (3 ^ (L + 1) * u) % 2 ^ (L + 2) = 1 := by
  by_cases hv : v ≤ L + 2
  · exact Or.inl hv
  · right
    have hv1 : L + 2 ≤ v - 1 := by omega
    obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 hv1
    have hdvd : 2 ^ (L + 2) ∣ 3 ^ (L + 1) * u - 1 := by
      refine ⟨c * y, ?_⟩
      rw [← Nat.mul_assoc, ← hc]
      exact hcarry.symm
    obtain ⟨k, hk⟩ := hdvd
    have hpos : 1 ≤ 3 ^ (L + 1) * u := by
      have hP : 0 < 3 ^ (L + 1) * u :=
        Nat.mul_pos (Nat.pow_pos (by decide)) hu
      omega
    have hP : 3 ^ (L + 1) * u = 2 ^ (L + 2) * k + 1 := by omega
    rw [hP]
    have hM : 1 < 2 ^ (L + 2) := by
      have h2 : 2 ≤ 2 ^ (L + 2) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (L + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [Nat.add_comm (2 ^ (L + 2) * k) 1]
    rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hM

/-- T7 stage-j cylinder residue: 3^{A_j} u_0 + B_j ≡ 0 (mod 2^{C_j}) —
    u_0 is locked into a determined class at every depth. -/
theorem cylinder_residue (a v u : Nat → Nat)
    (hstep : ∀ i, 2 ^ comp a v i * u (i + 1)
        = 3 ^ (a i) * u i + (2 ^ (v i - 1) - 1)) (j : Nat) :
    (3 ^ cumSum a j * u 0 + carryB a v j) % 2 ^ cumSum (comp a v) j = 0 := by
  have hd := chain_dvd a v u hstep j
  exact Nat.mod_eq_zero_of_dvd hd

/-- T7 nesting: the stage-(j+1) congruence restricts to stage-j since
    2^{C_j} ∣ 2^{C_{j+1}} whenever comp ≥ 0 componentwise (always). -/
theorem cylinders_nested (a v u : Nat → Nat)
    (hstep : ∀ i, 2 ^ comp a v i * u (i + 1)
        = 3 ^ (a i) * u i + (2 ^ (v i - 1) - 1)) (j : Nat) :
    2 ^ cumSum (comp a v) (j + 1)
      ∣ 3 ^ cumSum a (j + 1) * u 0 + carryB a v (j + 1) :=
  chain_dvd a v u hstep (j + 1)

/-- T7 uniqueness: any w satisfying the stage-j congruence lies in the same
    class as u_0 mod 2^{C_j} — the cylinder pins down a single residue. -/
theorem cylinder_unique (a v u : Nat → Nat)
    (hstep : ∀ i, 2 ^ comp a v i * u (i + 1)
        = 3 ^ (a i) * u i + (2 ^ (v i - 1) - 1)) (j : Nat)
    (w : Nat)
    (hw : 2 ^ cumSum (comp a v) j
        ∣ 3 ^ cumSum a j * w + carryB a v j) :
    w % 2 ^ cumSum (comp a v) j = u 0 % 2 ^ cumSum (comp a v) j := by
  have hMu := chain_dvd a v u hstep j
  rcases Nat.le_total (u 0) w with hle | hle
  · -- u 0 ≤ w : show w - u 0 is a multiple of 2^{C_j}
    have hD : 2 ^ cumSum (comp a v) j
        ∣ (3 ^ cumSum a j * w + carryB a v j)
          - (3 ^ cumSum a j * u 0 + carryB a v j) :=
      Nat.dvd_sub hw hMu
    have hsub : (3 ^ cumSum a j * w + carryB a v j)
        - (3 ^ cumSum a j * u 0 + carryB a v j)
        = 3 ^ cumSum a j * w - 3 ^ cumSum a j * u 0 := by omega
    rw [hsub] at hD
    have hfac : 3 ^ cumSum a j * w - 3 ^ cumSum a j * u 0
        = 3 ^ cumSum a j * (w - u 0) := (Nat.mul_sub _ _ _).symm
    rw [hfac] at hD
    have hcop : Nat.Coprime (2 ^ cumSum (comp a v) j)
        (3 ^ cumSum a j) :=
      Nat.Coprime.pow_right _
        (Nat.Coprime.pow_left _ (by decide : Nat.Coprime 2 3))
    have hdif : 2 ^ cumSum (comp a v) j ∣ w - u 0 :=
      hcop.dvd_of_dvd_mul_left hD
    obtain ⟨t, ht⟩ := hdif
    have hw_eq : w = u 0 + 2 ^ cumSum (comp a v) j * t := by
      rw [← ht]
      omega
    rw [hw_eq, Nat.add_mul_mod_self_left]
  · -- w ≤ u 0 : symmetric, show u 0 - w is a multiple
    have hD : 2 ^ cumSum (comp a v) j
        ∣ (3 ^ cumSum a j * u 0 + carryB a v j)
          - (3 ^ cumSum a j * w + carryB a v j) :=
      Nat.dvd_sub hMu hw
    have hsub : (3 ^ cumSum a j * u 0 + carryB a v j)
        - (3 ^ cumSum a j * w + carryB a v j)
        = 3 ^ cumSum a j * u 0 - 3 ^ cumSum a j * w := by omega
    rw [hsub] at hD
    have hfac : 3 ^ cumSum a j * u 0 - 3 ^ cumSum a j * w
        = 3 ^ cumSum a j * (u 0 - w) := (Nat.mul_sub _ _ _).symm
    rw [hfac] at hD
    have hcop : Nat.Coprime (2 ^ cumSum (comp a v) j)
        (3 ^ cumSum a j) :=
      Nat.Coprime.pow_right _
        (Nat.Coprime.pow_left _ (by decide : Nat.Coprime 2 3))
    have hdif : 2 ^ cumSum (comp a v) j ∣ u 0 - w :=
      hcop.dvd_of_dvd_mul_left hD
    obtain ⟨t, ht⟩ := hdif
    have hu_eq : u 0 = w + 2 ^ cumSum (comp a v) j * t := by
      rw [← ht]
      omega
    rw [hu_eq, Nat.add_mul_mod_self_left]

/-! ## LTE seed: exact v2 of 3^n - 1 in the odd-exponent case -/

/-- v2 m = 1 iff m ≡ 2 (mod 4) (for m > 0). -/
theorem v2_eq_one_iff (m : Nat) (hm : 0 < m) : v2 m = 1 ↔ m % 4 = 2 := by
  constructor
  · intro hv
    obtain ⟨e, eo⟩ := oddPart_spec m hm
    rw [hv] at e
    simp only [Nat.pow_one] at e
    omega
  · intro h4
    have heven : m % 2 = 0 := by omega
    have h2 : 2 ≤ m := by omega
    have hhd : (m / 2) % 2 = 1 := by omega
    rw [v2_even m heven h2, v2_odd (m / 2) hhd]

/-- 3^n mod 4 is 1 for even n, 3 for odd n. -/
theorem pow3_mod4 (n : Nat) : 3 ^ n % 4 = if n % 2 = 0 then 1 else 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · rw [ite_eq_left hk]
      simp [Nat.add_mod, hk]
    · rw [ite_eq_right (by omega : ¬ k % 2 = 0)]
      simp [Nat.add_mod, hk]

/-- Odd-exponent case of the LTE classification:
    v2(3^n - 1) = 1 whenever n is odd. -/
theorem v2_three_pow_sub_one_odd (n : Nat) (hn : n % 2 = 1) :
    v2 (3 ^ n - 1) = 1 := by
  have hn1 : 1 ≤ n := by omega
  have hm : 0 < 3 ^ n - 1 := by
    have h3 : 3 ≤ 3 ^ n := by
      calc 3 = 3 ^ 1 := by decide
        _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn1
    omega
  apply (v2_eq_one_iff _ hm).mpr
  have h4 := pow3_mod4 n
  rw [ite_eq_right (by omega : ¬ n % 2 = 0)] at h4
  have hP : 0 < 3 ^ n := Nat.pow_pos (by decide)
  omega

end CollatzEmriye.ChainStructure

/-! ## T3: orbit-derived block chains — the (*) system is unconditional

Every odd seed generates the (a, v, u) sequences below; `hstep` follows from
the carry/re-entry lemmas (reproved here in the Orbit namespace). The
`chain_exact` identity then holds for every seed at every depth j — the (★)
system is a re-encoding of the orbit, not an extra assumption. -/

namespace CollatzEmriye.ChainStructure.Orbit

open CollatzEmriye.ChainStructure

def half (x : Nat) : Nat := (3 * x + 1) / 2

def iter : Nat → Nat → Nat
  | 0, x => x
  | L + 1, x => iter L (half x)

def streak : Nat → Nat → Prop
  | 0, _ => True
  | L + 1, x => x % 4 = 3 ∧ streak L (half x)

theorem half_odd (x : Nat) (hx : x % 4 = 3) : half x % 2 = 1 := by
  unfold half; omega

theorem iter_odd (L x : Nat) (hx : x % 2 = 1) (hs : streak L x) :
    iter L x % 2 = 1 := by
  induction L generalizing x with
  | zero => simpa [iter] using hx
  | succ L ih =>
    obtain ⟨hhead, htail⟩ := hs
    have hodd : half x % 2 = 1 := half_odd x hhead
    simpa [iter] using ih (half x) hodd htail

theorem half_scaled (x : Nat) (hx : x % 4 = 3) :
    2 * (half x + 1) = 3 * (x + 1) := by
  unfold half; omega

theorem iterate_scaled (L x : Nat) (hs : streak L x) :
    2 ^ L * (iter L x + 1) = 3 ^ L * (x + 1) := by
  induction L generalizing x with
  | zero => simp [iter]
  | succ L ih =>
    obtain ⟨hhead, htail⟩ := hs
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

/-- 2^{L+1} divides 3 * w iff it divides w. -/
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

/-- 2^{v2 n} divides n. -/
theorem pow2_dvd_of_v2 (n : Nat) : 2 ^ v2 n ∣ n := by
  by_cases hn : n = 0
  · subst hn; exact ⟨0, rfl⟩
  · obtain ⟨e, _⟩ := oddPart_spec n (Nat.pos_of_ne_zero hn)
    exact ⟨oddPart n, e⟩

/-- Exactness: 2^{v2 n + 1} does NOT divide n (n > 0). -/
theorem pow2_not_dvd_succ (n : Nat) (hn : 0 < n) :
    ¬ 2 ^ (v2 n + 1) ∣ n := by
  obtain ⟨e, eo⟩ := oddPart_spec n hn
  intro hdvd
  obtain ⟨w, hw⟩ := hdvd
  have h2 : n = 2 ^ v2 n * (2 * w) := by
    calc n = 2 ^ (v2 n + 1) * w := hw
      _ = 2 ^ v2 n * (2 * w) := by rw [Nat.pow_succ, Nat.mul_assoc]
  obtain ⟨e, eo⟩ := oddPart_spec n hn
  have hEq : oddPart n = 2 * w :=
    Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide) : 0 < 2 ^ v2 n)
      (e.symm.trans h2)
  rw [hEq] at eo
  simp at eo

/-- For even n > 0, v2 n >= 1. -/
theorem v2_ge_one_of_even (n : Nat) (h : n % 2 = 0) (hn : 0 < n) : 1 ≤ v2 n := by
  rcases Nat.eq_zero_or_pos (v2 n) with hv | hv
  · exfalso
    obtain ⟨e, eo⟩ := oddPart_spec n hn
    rw [hv] at e
    simp at e
    rw [e] at h
    omega
  · exact hv

/-- v2(2m) = v2 m + 1 for m > 0. -/
theorem v2_two_mul (m : Nat) (hm : 0 < m) : v2 (2 * m) = v2 m + 1 := by
  obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero (show 2 * m ≠ 0 by omega)
  rw [hf]
  unfold v2
  have heven : (f + 1) % 2 = 0 := by omega
  have hdiv : (f + 1) / 2 = m := by omega
  rw [v2aux_even f (f + 1) heven, hdiv]
  congr 1
  exact v2aux_stable f m m hm (by omega) (Nat.le_refl m)

/-- climbLen: maximal streak length of an odd x is v2(x+1) - 1. -/
def climbLen (x : Nat) : Nat := v2 (x + 1) - 1

theorem climbLen_streak (x : Nat) (hx : x % 2 = 1) (_hx0 : 0 < x) :
    streak (climbLen x) x := by
  apply (streak_iff_dvd _ x hx).mpr
  have h1 : x + 1 ≠ 0 := by omega
  have hpos : 0 < x + 1 := Nat.succ_pos x
  have heven : (x + 1) % 2 = 0 := by omega
  have hv : 1 ≤ v2 (x + 1) := v2_ge_one_of_even _ heven hpos
  obtain ⟨q, hq⟩ := pow2_dvd_of_v2 (x + 1)
  have hcl : climbLen x + 1 = v2 (x + 1) := by unfold climbLen; omega
  rw [hcl]; exact ⟨q, hq⟩

/-- Odd part of x+1 as the block parameter u. -/
def uOf (x : Nat) : Nat := oddPart (x + 1)

theorem uOf_spec (x : Nat) (hx : x % 2 = 1) (_hx0 : 0 < x) :
    x + 1 = 2 ^ (climbLen x + 1) * uOf x ∧ uOf x % 2 = 1 := by
  obtain ⟨e, eo⟩ := oddPart_spec (x + 1) (Nat.succ_pos x)
  have heven : (x + 1) % 2 = 0 := by omega
  have hv : 1 ≤ v2 (x + 1) := v2_ge_one_of_even _ heven (Nat.succ_pos x)
  have hcl : climbLen x + 1 = v2 (x + 1) := by unfold climbLen; omega
  unfold uOf
  rw [hcl]
  exact ⟨e, eo⟩

def climbEnd (x : Nat) : Nat := iter (climbLen x) x

def exitVal (x : Nat) : Nat := v2 (3 * climbEnd x + 1)

def nextOdd (x : Nat) : Nat := (3 * climbEnd x + 1) / 2 ^ exitVal x

/-- The orbit-derived sequences. -/
def xSeq (x0 : Nat) : Nat → Nat
  | 0 => x0
  | j + 1 => nextOdd (xSeq x0 j)

def aSeq (x0 : Nat) (j : Nat) : Nat := climbLen (xSeq x0 j) + 1

def vSeq (x0 : Nat) (j : Nat) : Nat := exitVal (xSeq x0 j)

def uSeq (x0 : Nat) (j : Nat) : Nat := uOf (xSeq x0 j)

theorem xSeq_odd (x0 : Nat) (hx : x0 % 2 = 1) (_hx0 : 0 < x0) :
    ∀ j, xSeq x0 j % 2 = 1 := by
  intro j; induction j with
  | zero => simpa [xSeq] using hx
  | succ j ih =>
    show nextOdd (xSeq x0 j) % 2 = 1
    -- nextOdd x is the odd part of 3*climbEnd x + 1
    have hstep : xSeq x0 j % 2 = 1 := ih
    have hxp : 0 < xSeq x0 j := by
      rcases Nat.eq_zero_or_pos (xSeq x0 j) with h0 | hp
      · rw [h0] at hstep; simp at hstep
      · exact hp
    have hce : climbEnd (xSeq x0 j) % 2 = 1 :=
      iter_odd _ _ hstep (climbLen_streak _ hstep hxp)
    obtain ⟨e, eo⟩ := oddPart_spec (3 * climbEnd (xSeq x0 j) + 1)
        (Nat.succ_pos _)
    -- nextOdd = (N)/2^{v2 N} with N = 3*ce+1, exitVal = v2 N
    show (3 * climbEnd (xSeq x0 j) + 1) / 2 ^ exitVal (xSeq x0 j) % 2 = 1
    rw [show exitVal (xSeq x0 j) = v2 (3 * climbEnd (xSeq x0 j) + 1) from rfl]
    exact eo

theorem oddpart_pos (L x u : Nat) (hu : x + 1 = 2 ^ (L + 1) * u) : 0 < u := by
  rcases Nat.eq_zero_or_pos u with h0 | hp
  · rw [h0, Nat.mul_zero] at hu
    exact absurd hu (Nat.succ_ne_zero x)
  · exact hp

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

/-- Doubling form of the exit: 3 x_L + 1 = 2 * (3^{L+1} u - 1). -/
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

/-- The carry identity: 2^{v-1} * y = 3^{L+1} * u - 1. -/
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

/-- Re-entry forcing: 2^{L'+v} * u' = 3^{L+1} * u + 2^{v-1} - 1. -/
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

/-- Every exit valuation satisfies v >= 2. -/
theorem exitVal_ge_two (x : Nat) (hx : x % 2 = 1) (hx0 : 0 < x) :
    2 ≤ exitVal x := by
  have hs : streak (climbLen x) x := climbLen_streak _ hx hx0
  obtain ⟨hu_eq, hu_odd⟩ := uOf_spec x hx hx0
  have hu0 : 0 < uOf x := oddpart_pos (climbLen x) x (uOf x) hu_eq
  have hN : 3 * climbEnd x + 1 = 2 * (3 ^ (climbLen x + 1) * uOf x - 1) :=
    exit_double (climbLen x) x (uOf x) hs hu_eq
  have hpu : 0 < 3 ^ (climbLen x + 1) * uOf x :=
    Nat.mul_pos (Nat.pow_pos (by decide)) hu0
  have hmpos : 0 < 3 ^ (climbLen x + 1) * uOf x - 1 := by omega
  have h3odd : (3 ^ (climbLen x + 1)) % 2 = 1 := by
    have hpow3 : ∀ k, (3 : Nat) ^ k % 2 = 1 := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.pow_succ, Nat.mul_mod, ih]
    exact hpow3 _
  have hprod : (3 ^ (climbLen x + 1) * uOf x) % 2 = 1 := by
    rw [Nat.mul_mod, h3odd, hu_odd]
  have hmeven : (3 ^ (climbLen x + 1) * uOf x - 1) % 2 = 0 := by omega
  have hv : v2 (3 * climbEnd x + 1)
      = v2 (3 ^ (climbLen x + 1) * uOf x - 1) + 1 := by
    rw [hN, v2_two_mul _ hmpos]
  unfold exitVal
  rw [hv]
  have hv1 : 1 ≤ v2 (3 ^ (climbLen x + 1) * uOf x - 1) :=
    v2_ge_one_of_even _ hmeven hmpos
  omega

/-- hstep for the orbit-derived sequences at index j. -/
theorem orbit_hstep (x0 : Nat) (hx : x0 % 2 = 1) (hx0 : 0 < x0) (j : Nat) :
    2 ^ comp (aSeq x0) (vSeq x0) j * uSeq x0 (j + 1)
      = 3 ^ (aSeq x0 j) * uSeq x0 j + (2 ^ (vSeq x0 j - 1) - 1) := by
  let xj := xSeq x0 j
  have hxj : xj % 2 = 1 := xSeq_odd x0 hx hx0 j
  have hxjp : 0 < xj := by
    rcases Nat.eq_zero_or_pos xj with h0 | hp
    · rw [h0] at hxj; simp at hxj
    · exact hp
  have hs : streak (climbLen xj) xj := climbLen_streak _ hxj hxjp
  obtain ⟨hu_eq, hu_odd⟩ := uOf_spec xj hxj hxjp
  let L := climbLen xj
  let u := uOf xj
  let v := exitVal xj
  let y := nextOdd xj
  have hxj1 : xSeq x0 (j + 1) = y := rfl
  have hy_odd : y % 2 = 1 := by
    have h := xSeq_odd x0 hx hx0 (j + 1)
    rwa [hxj1] at h
  have hy_pos : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h0 | hp
    · rw [h0] at hy_odd; simp at hy_odd
    · exact hp
  have hs' : streak (climbLen y) y := climbLen_streak _ hy_odd hy_pos
  obtain ⟨hnext, hu'_odd⟩ := uOf_spec y hy_odd hy_pos
  have ha : aSeq x0 j = L + 1 := rfl
  have hvv : vSeq x0 j = v := rfl
  have huu : uSeq x0 j = u := rfl
  have ha1 : aSeq x0 (j + 1) = climbLen y + 1 := rfl
  have huu1 : uSeq x0 (j + 1) = uOf y := rfl
  have hvpos : 0 < v := by
    have := exitVal_ge_two xj hxj hxjp; omega
  have hcarry : 2 ^ (v - 1) * y = 3 ^ (L + 1) * u - 1 := by
    apply post_streak L v xj u y hs hu_eq hvpos
    · exact pow2_dvd_of_v2 _
    · rfl
  have hcomb := reentry_combine L v (climbLen y) u (uOf y) y hvpos
      hcarry hnext (oddpart_pos L xj u hu_eq)
  have hcomp : comp (aSeq x0) (vSeq x0) j = climbLen y + v := by
    unfold comp
    rw [hvv, ha1]
    omega
  rw [hcomp, ha, hvv, huu, huu1, hcomb]
  have hQ : 0 < 2 ^ (v - 1) := Nat.pow_pos (by decide)
  omega

/-- T3 unconditional form: every odd positive seed satisfies the (*) system
    at every depth — the (★) equations are a re-encoding of the orbit. -/
theorem orbit_chain_exact (x0 : Nat) (hx : x0 % 2 = 1) (hx0 : 0 < x0) (j : Nat) :
    2 ^ cumSum (comp (aSeq x0) (vSeq x0)) j * uSeq x0 j
      = 3 ^ cumSum (aSeq x0) j * uSeq x0 0 + carryB (aSeq x0) (vSeq x0) j :=
  chain_exact (aSeq x0) (vSeq x0) (uSeq x0) (orbit_hstep x0 hx hx0) j

end CollatzEmriye.ChainStructure.Orbit

/-! ## LTE even case: v2(3^n - 1) = 2 + v2 n for even n

    Route: v2(3^{2m} - 1) = v2(3^m - 1) + v2(3^m + 1) via v2 of a product,
    with v2(3^m + 1) = 2 for odd m (3^m ≡ 3 mod 8) and = 1 for even m
    (3^m ≡ 1 mod 4). Induction on k = v2 n, peeling n = 2 * (n/2). -/

namespace CollatzEmriye.ChainStructure

/-- If 2^k divides n (n > 0), then k ≤ v2 n. -/
theorem pow2_dvd_le_v2 (k : Nat) :
    ∀ n, 0 < n → 2 ^ k ∣ n → k ≤ v2 n := by
  induction k with
  | zero => intro n _ _; omega
  | succ k ih =>
    intro n hn hdvd
    have h2 : (2:Nat) ∣ 2 ^ (k + 1) :=
      ⟨2 ^ k, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    have hd2 : (2:Nat) ∣ n := Nat.dvd_trans h2 hdvd
    have heven : n % 2 = 0 := Nat.mod_eq_zero_of_dvd hd2
    have h2le : 2 ≤ n := Nat.le_of_dvd hn hd2
    have hpos2 : 0 < n / 2 := Nat.div_pos h2le (by decide)
    obtain ⟨c, hc⟩ := hdvd
    have hn2 : n = 2 * (n / 2) := (Nat.mul_div_cancel' hd2).symm
    have hrewrite : 2 ^ (k + 1) * c = 2 * (2 ^ k * c) := by
      calc 2 ^ (k + 1) * c = 2 ^ k * 2 * c := by rw [Nat.pow_succ]
        _ = 2 ^ k * (2 * c) := Nat.mul_assoc _ _ _
        _ = 2 * (2 ^ k * c) := Nat.mul_left_comm _ _ _
    have hn3 : n = 2 * (2 ^ k * c) := by rw [hc]; exact hrewrite
    have hmul : 2 * (n / 2) = 2 * (2 ^ k * c) := by
      rw [← hn2]; exact hn3
    have hdiv : n / 2 = 2 ^ k * c :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmul
    have hIH := ih (n / 2) hpos2 ⟨c, hdiv⟩
    have hv : v2 n = v2 (n / 2) + 1 := v2_even n heven h2le
    omega

/-- 2^k | n iff k ≤ v2 n (for n > 0). -/
theorem pow2_dvd_iff_le_v2 (n k : Nat) (hn : 0 < n) :
    2 ^ k ∣ n ↔ k ≤ v2 n :=
  ⟨fun hd => pow2_dvd_le_v2 k n hn hd,
   fun hk => by
     obtain ⟨e, _⟩ := oddPart_spec n hn
     exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hk) ⟨oddPart n, e⟩⟩

/-- v2 of a product of positive numbers. -/
theorem v2_mul (x y : Nat) (hx : 0 < x) (hy : 0 < y) :
    v2 (x * y) = v2 x + v2 y := by
  have hxy : 0 < x * y := Nat.mul_pos hx hy
  have hcomm : ∀ a b c d : Nat, (a * b) * (c * d) = (a * c) * (b * d) := by
    intro a b c d
    calc (a * b) * (c * d) = a * (b * (c * d)) := Nat.mul_assoc a b (c * d)
      _ = a * (c * (b * d)) := by rw [Nat.mul_left_comm b c d]
      _ = (a * c) * (b * d) := (Nat.mul_assoc a c (b * d)).symm
  obtain ⟨ex, eox⟩ := oddPart_spec x hx
  obtain ⟨ey, eoy⟩ := oddPart_spec y hy
  have hdvd : 2 ^ (v2 x + v2 y) ∣ x * y := by
    rw [Nat.pow_add]
    obtain ⟨px, hpx⟩ := Orbit.pow2_dvd_of_v2 x
    obtain ⟨py, hpy⟩ := Orbit.pow2_dvd_of_v2 y
    refine ⟨px * py, ?_⟩
    rw [← hcomm (2 ^ v2 x) px (2 ^ v2 y) py, ← hpx, ← hpy]
  have hge : v2 x + v2 y ≤ v2 (x * y) :=
    (pow2_dvd_iff_le_v2 _ _ hxy).mp hdvd
  rcases Nat.lt_or_ge (v2 x + v2 y) (v2 (x * y)) with hlt | hge'
  · have hgt : v2 x + v2 y + 1 ≤ v2 (x * y) := by omega
    obtain ⟨w, hw⟩ := (pow2_dvd_iff_le_v2 _ _ hxy).mpr hgt
    have hfact : x * y = 2 ^ (v2 x + v2 y) * (oddPart x * oddPart y) := by
      rw [Nat.pow_add, ← hcomm (2 ^ v2 x) (oddPart x) (2 ^ v2 y) (oddPart y),
        ← ex, ← ey]
    have hpow : 2 ^ (v2 x + v2 y + 1) = 2 ^ (v2 x + v2 y) * 2 :=
      Nat.pow_succ _ _
    rw [hpow, Nat.mul_assoc] at hw
    have hpos2 : 0 < 2 ^ (v2 x + v2 y) := Nat.pow_pos (by decide)
    have hEq : oddPart x * oddPart y = 2 * w :=
      Nat.eq_of_mul_eq_mul_left hpos2 (hfact.symm.trans hw)
    have hodd : (oddPart x * oddPart y) % 2 = 1 := by
      rw [Nat.mul_mod, eox, eoy]
    rw [hEq] at hodd
    omega
  · omega

/-- v2 m = 2 iff m ≡ 4 (mod 8) (for m > 0). -/
theorem v2_eq_two_iff (m : Nat) (hm : 0 < m) : v2 m = 2 ↔ m % 8 = 4 := by
  constructor
  · intro hv
    obtain ⟨e, eo⟩ := oddPart_spec m hm
    rw [hv] at e
    have h22 : (2:Nat) ^ 2 = 4 := rfl
    rw [h22] at e
    omega
  · intro h8
    have heven : m % 2 = 0 := by omega
    have h2 : 2 ≤ m := by omega
    rw [v2_even m heven h2]
    have h2' : (m / 2) % 2 = 0 := by omega
    have h3 : 2 ≤ m / 2 := by omega
    rw [v2_even (m / 2) h2' h3]
    have hodd : ((m / 2) / 2) % 2 = 1 := by omega
    rw [v2_odd _ hodd]

/-- 3^n mod 8 is 1 for even n, 3 for odd n. -/
theorem pow3_mod8 (n : Nat) : 3 ^ n % 8 = if n % 2 = 0 then 1 else 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · rw [ite_eq_left hk]
      simp [Nat.add_mod, hk]
    · rw [ite_eq_right (by omega : ¬ k % 2 = 0)]
      simp [Nat.add_mod, hk]

/-- For odd m, 3^m + 1 ≡ 4 (mod 8), so v2(3^m + 1) = 2. -/
theorem v2_three_pow_add_one_odd (m : Nat) (hm : m % 2 = 1) :
    v2 (3 ^ m + 1) = 2 := by
  apply (v2_eq_two_iff _ (Nat.succ_pos _)).mpr
  have h8 := pow3_mod8 m
  rw [ite_eq_right (by omega : ¬ m % 2 = 0)] at h8
  omega

/-- For even m, 3^m + 1 ≡ 2 (mod 4), so v2(3^m + 1) = 1. -/
theorem v2_three_pow_add_one_even (m : Nat) (hm : m % 2 = 0) :
    v2 (3 ^ m + 1) = 1 := by
  apply (v2_eq_one_iff _ (Nat.succ_pos _)).mpr
  have h4 := pow3_mod4 m
  rw [ite_eq_left hm] at h4
  omega

/-- Doubling step: v2(3^{2m} - 1) = v2(3^m - 1) + v2(3^m + 1). -/
theorem v2_three_pow_two_mul_sub_one (m : Nat) (hm : 0 < m) :
    v2 (3 ^ (2 * m) - 1) = v2 (3 ^ m - 1) + v2 (3 ^ m + 1) := by
  have hm1 : 1 ≤ m := hm
  have h3 : 3 ≤ 3 ^ m := by
    calc 3 = 3 ^ 1 := by decide
      _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm1
  have hA : 0 < 3 ^ m - 1 := by omega
  have hB : 0 < 3 ^ m + 1 := Nat.succ_pos _
  have hpow : 3 ^ (2 * m) = 3 ^ m * 3 ^ m := by
    rw [show 2 * m = m + m by omega, Nat.pow_add]
  have hsub : 3 ^ m * 3 ^ m - 1 = (3 ^ m - 1) * (3 ^ m + 1) := by
    have ha1 : 1 ≤ 3 ^ m := by omega
    have h1 : 3 ^ m * 3 ^ m = (3 ^ m - 1) * 3 ^ m + 3 ^ m := by
      calc 3 ^ m * 3 ^ m = ((3 ^ m - 1) + 1) * 3 ^ m := by
            rw [Nat.sub_add_cancel ha1]
        _ = (3 ^ m - 1) * 3 ^ m + 1 * 3 ^ m := Nat.add_mul _ _ _
        _ = (3 ^ m - 1) * 3 ^ m + 3 ^ m := by rw [Nat.one_mul]
    have h2 : (3 ^ m - 1) * 3 ^ m + 3 ^ m - 1
        = (3 ^ m - 1) * (3 ^ m + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [h1]; exact h2
  rw [hpow, hsub, v2_mul _ _ hA hB]

/-- Even-case LTE by induction on k = v2 n. -/
theorem v2_three_pow_sub_one_even_aux (k : Nat) :
    ∀ n, v2 n = k → 0 < n → n % 2 = 0 → v2 (3 ^ n - 1) = 2 + k := by
  induction k with
  | zero =>
    intro n hv hn0 he
    obtain ⟨e, eo⟩ := oddPart_spec n hn0
    rw [hv] at e
    simp at e
    rw [← e] at eo
    omega
  | succ k ih =>
    intro n hv hn0 he
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero he
    have hc0 : 0 < c := by omega
    have hv2 : v2 n = v2 c + 1 := by
      rw [hc]; exact Orbit.v2_two_mul c hc0
    rw [hv2] at hv
    have hvc : v2 c = k := by omega
    rw [hc, v2_three_pow_two_mul_sub_one c hc0]
    rcases Nat.mod_two_eq_zero_or_one c with hco | hco
    · have h1 := ih c hvc hc0 hco
      have h2 := v2_three_pow_add_one_even c hco
      have hsum : v2 (3 ^ c - 1) + v2 (3 ^ c + 1) = 2 + (k + 1) := by omega
      exact hsum
    · have hco1 : c % 2 = 1 := hco
      have h1 := v2_three_pow_sub_one_odd c hco1
      have h2 := v2_three_pow_add_one_odd c hco1
      have hv0 : v2 c = 0 := v2_odd c hco1
      have hsum : v2 (3 ^ c - 1) + v2 (3 ^ c + 1) = 2 + (k + 1) := by omega
      exact hsum

/-- Even-exponent case of the LTE classification:
    v2(3^n - 1) = 2 + v2 n whenever n is even and positive. -/
theorem v2_three_pow_sub_one_even (n : Nat) (hn : n % 2 = 0) (hn0 : 0 < n) :
    v2 (3 ^ n - 1) = 2 + v2 n :=
  v2_three_pow_sub_one_even_aux (v2 n) n rfl hn0 hn

end CollatzEmriye.ChainStructure

/-! ## Baker/p-adic linear-forms bound — CONDITIONAL section

    The re-entry relation `2^{L'+v} * u' = 3^{L+1} * u + 2^{v-1} - 1`
    (proved unconditionally as `reentry_combine` / `orbit_reentry_block`)
    is exactly the shape to which lower bounds for linear forms in
    p-adic logarithms apply (Bugeaud–Laurent, J. Number Theory 1996;
    Matveev).  Those bounds would give `L' + v ≤ C·log u·log(max(a,v))`.

    Core Lean has no real logarithms, so `nlog2` is a Nat-valued
    ⌊log₂⌋ surrogate, and `PadicLogBound C` packages the required
    number-theoretic input as a `Prop`.  It is NEVER asserted as a
theorem or axiom: every result below takes `hB : PadicLogBound C` as an
    explicit hypothesis argument, so all statements are conditional. -/

namespace CollatzEmriye.ChainStructure.Baker

open CollatzEmriye.ChainStructure
open CollatzEmriye.ChainStructure.Orbit

section BakerBound

/-- Nat-valued surrogate for ⌊log₂ n⌋ (floor log base 2), used only
    inside the Baker hypothesis and its consequences. -/
def nlog2 : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => nlog2 (n / 2 + 1) + 1
termination_by n => n
decreasing_by omega

/-- One re-entry block of the (*) system: exit valuation `v` from climb
    `L` with odd part `u`, followed by a re-entry climb `L'` with odd
    part `u'`, satisfies the exact re-entry equation.  For orbit-derived
    sequences this is `orbit_reentry_block` below (a repackaging of
    `Orbit.reentry_combine` / `orbit_hstep`). -/
def ReentryBlock (L v L' u u' : Nat) : Prop :=
  2 ^ (L' + v) * u' = 3 ^ (L + 1) * u + 2 ^ (v - 1) - 1

/-- **Unproven number-theoretic input (Bugeaud–Laurent / Matveev).**
    For every re-entry block, the combined re-entry climb and exit
    valuation is bounded by `C` times the logarithmic heights of the odd
    part `u` and of the block data (`L + 1 + v` dominates
    `max (L+1) v`, the "max(a_i, v_i)" factor; core Lean has no `max`
    on Nat in this fragment, so the sum surrogate is used).

    Kept as a hypothesis parameter — never an axiom. -/
def PadicLogBound (C : Nat) : Prop :=
  ∀ L v L' u u' : Nat, ReentryBlock L v L' u u' →
    0 < u → 0 < u' →
    L' + v ≤ C * (nlog2 u + 1) * (nlog2 (L + 1 + v) + 1)

/-- The orbit-derived sequences satisfy the re-entry block equation at
    every index: with `L = aSeq j - 1`, `v = vSeq j`, `L' = aSeq (j+1) - 1`,
    `u = uSeq j`, `u' = uSeq (j+1)` this is exactly `orbit_hstep` after
    unfolding `comp` (since `comp = v - 1 + a_{j+1}` and `a_i = L_i + 1`). -/
theorem orbit_reentry_block (x0 : Nat) (hx : x0 % 2 = 1) (hx0 : 0 < x0)
    (j : Nat) :
    ReentryBlock (aSeq x0 j - 1) (vSeq x0 j) (aSeq x0 (j + 1) - 1)
      (uSeq x0 j) (uSeq x0 (j + 1)) := by
  have hstep := orbit_hstep x0 hx hx0 j
  have hxj : xSeq x0 j % 2 = 1 := xSeq_odd x0 hx hx0 j
  have hxjp : 0 < xSeq x0 j := by
    rcases Nat.eq_zero_or_pos (xSeq x0 j) with h0 | hp
    · rw [h0] at hxj; simp at hxj
    · exact hp
  have hv : 2 ≤ vSeq x0 j := exitVal_ge_two _ hxj hxjp
  have ha1 : 1 ≤ aSeq x0 j := by
    show 1 ≤ climbLen (xSeq x0 j) + 1; omega
  have ha1' : 1 ≤ aSeq x0 (j + 1) := by
    show 1 ≤ climbLen (xSeq x0 (j + 1)) + 1; omega
  show 2 ^ (aSeq x0 (j + 1) - 1 + vSeq x0 j) * uSeq x0 (j + 1)
      = 3 ^ (aSeq x0 j - 1 + 1) * uSeq x0 j + 2 ^ (vSeq x0 j - 1) - 1
  have e1 : aSeq x0 j - 1 + 1 = aSeq x0 j := by omega
  have e2 : aSeq x0 (j + 1) - 1 + vSeq x0 j
      = comp (aSeq x0) (vSeq x0) j := by
    show aSeq x0 (j + 1) - 1 + vSeq x0 j
        = vSeq x0 j - 1 + aSeq x0 (j + 1)
    omega
  rw [e1, e2]
  have hpow : 0 < 2 ^ (vSeq x0 j - 1) := Nat.pow_pos (by decide)
  rw [hstep]
  omega

/-- Odd block parameters are positive (needed to discharge the side
    conditions of `PadicLogBound`). -/
theorem uSeq_pos (x0 : Nat) (hx : x0 % 2 = 1) (hx0 : 0 < x0) (j : Nat) :
    0 < uSeq x0 j := by
  have hxj : xSeq x0 j % 2 = 1 := xSeq_odd x0 hx hx0 j
  have hxjp : 0 < xSeq x0 j := by
    rcases Nat.eq_zero_or_pos (xSeq x0 j) with h0 | hp
    · rw [h0] at hxj; simp at hxj
    · exact hp
  obtain ⟨hu_eq, _⟩ := uOf_spec (xSeq x0 j) hxj hxjp
  exact oddpart_pos _ _ _ hu_eq

/-- **Conditional Baker bound.**  Under `hB : PadicLogBound C` (the
    unproven Bugeaud–Laurent/Matveev input), every orbit block satisfies

        (next climb) + (exit valuation)
          ≤ C · (⌊log₂ u_j⌋ + 1) · (⌊log₂ (a_j + v_j)⌋ + 1).

    This is the valuation cap that, combined with `density_bound` /
    `orbit_chain_exact` (the unconditional (*) system), is the missing
    analytic input for divergence exclusion. -/
theorem reentry_bounded_of_baker (C : Nat) (hB : PadicLogBound C)
    (x0 : Nat) (hx : x0 % 2 = 1) (hx0 : 0 < x0) (j : Nat) :
    aSeq x0 (j + 1) - 1 + vSeq x0 j
      ≤ C * (nlog2 (uSeq x0 j) + 1)
          * (nlog2 (aSeq x0 j + vSeq x0 j) + 1) := by
  have hblk := orbit_reentry_block x0 hx hx0 j
  have hu : 0 < uSeq x0 j := uSeq_pos x0 hx hx0 j
  have hu' : 0 < uSeq x0 (j + 1) := uSeq_pos x0 hx hx0 (j + 1)
  have hb := hB _ _ _ _ _ hblk hu hu'
  have ha1 : 1 ≤ aSeq x0 j := by
    show 1 ≤ climbLen (xSeq x0 j) + 1; omega
  have e1 : aSeq x0 j - 1 + 1 = aSeq x0 j := by omega
  rw [e1] at hb
  exact hb

/-- Uniform-in-depth form of the conditional bound. -/
theorem reentry_bounded_all_of_baker (C : Nat) (hB : PadicLogBound C)
    (x0 : Nat) (hx : x0 % 2 = 1) (hx0 : 0 < x0) :
    ∀ j, aSeq x0 (j + 1) - 1 + vSeq x0 j
      ≤ C * (nlog2 (uSeq x0 j) + 1)
          * (nlog2 (aSeq x0 j + vSeq x0 j) + 1) :=
  fun j => reentry_bounded_of_baker C hB x0 hx hx0 j

/-- Corollary: the exit valuation alone is logarithmically bounded. -/
theorem vSeq_le_of_baker (C : Nat) (hB : PadicLogBound C)
    (x0 : Nat) (hx : x0 % 2 = 1) (hx0 : 0 < x0) (j : Nat) :
    vSeq x0 j
      ≤ C * (nlog2 (uSeq x0 j) + 1)
          * (nlog2 (aSeq x0 j + vSeq x0 j) + 1) := by
  have h := reentry_bounded_of_baker C hB x0 hx hx0 j
  omega

/-- Corollary: the next climb length alone is logarithmically bounded. -/
theorem climb_len_le_of_baker (C : Nat) (hB : PadicLogBound C)
    (x0 : Nat) (hx : x0 % 2 = 1) (hx0 : 0 < x0) (j : Nat) :
    aSeq x0 (j + 1) - 1
      ≤ C * (nlog2 (uSeq x0 j) + 1)
          * (nlog2 (aSeq x0 j + vSeq x0 j) + 1) := by
  have h := reentry_bounded_of_baker C hB x0 hx hx0 j
  omega

end BakerBound

end CollatzEmriye.ChainStructure.Baker

