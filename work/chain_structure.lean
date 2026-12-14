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

end CollatzEmriye.ChainStructure
