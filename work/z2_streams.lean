/-
  Z2 stream infrastructure for the Bernstein–Lagarias parity conjugacy Q∞.

  2-adic integers are represented as compatible residue streams
  `val : Nat → Nat` with `val (k+1) % 2^k = val k`.  All orbit/parity
  computations are inherited from `work/everett_bijection.lean`
  (`CollatzEmriye.Everett`).

  Status (Q1):
    * DONE: `Z2.ofNat`, `Z2.ext`, `Z2.toRes`, `Z2.val_lt`, `Z2.val_zero`,
      `Z2.val_mod_pow`, `Z2.bit`, `Z2.ofNat_injective`.
    * DONE: mod-`2^k` well-definedness of `cstep` (`cstep_mod`, `cstepMod`,
      `cstepMod_spec`) via `citer_add_pow2_mul`.
    * DONE: `parityWordPrefix` + independence-of-lift spec
      (`parityWordPrefix_eq`, `parityWordPrefixFin`).
    * DONE: infinite analogue of `everett_surj`
      (`exists_z2_of_bits`): every bit sequence `f : Nat → Nat` is the
      parity word of some `z : Z2`.
    * DEFERRED (Q5): a genuine `Z2.cstep`/`Q∞` map `Z2 → Z2` (needs the
      2-adic integer `(3x+1)/2` on odd residues, i.e. division by 2 in ℤ₂
      on the nose, plus proof that the parity-bit stream is consistent
      across levels — `Z2.bit` consistency is stated but its level-change
      lemma is left for Q5).  `parityWordPrefix` is the Q1 substitute.
-/
import work.everett_bijection

namespace CollatzEmriye

open Everett

/-- 2-adic integers as compatible residue streams (digits mod 2^k). -/
structure Z2 where
  /-- `val k` is the residue of the 2-adic integer modulo `2^k`. -/
  val : Nat → Nat
  /-- Compatibility: reducing the `(k+1)`-st residue mod `2^k` gives the
      `k`-th residue. -/
  compat : ∀ k, val (k + 1) % 2 ^ k = val k

namespace Z2

/-- `2^j ∣ 2^k` for `j ≤ k`, proved without extra library lemmas. -/
theorem pow_dvd_pow_two {j k : Nat} (h : j ≤ k) : 2 ^ j ∣ 2 ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.pow_add]
  exact ⟨2 ^ d, rfl⟩

/-- Every `n : ℕ` embeds into `ℤ₂` via `n mod 2^k`. -/
def ofNat (n : Nat) : Z2 where
  val k := n % 2 ^ k
  compat k := by
    show (n % 2 ^ (k + 1)) % 2 ^ k = n % 2 ^ k
    exact Nat.mod_mod_of_dvd n (pow_dvd_pow_two (by omega : k ≤ k + 1))

/-- Projection: the residue of `z` modulo `2^k`. -/
def toRes (z : Z2) (k : Nat) : Nat := z.val k

/-- `ofNat` computes residues by `n % 2^k`. -/
theorem ofNat_val (n k : Nat) : (ofNat n).val k = n % 2 ^ k := rfl

/-- `val 0 = 0`: the residue mod `2^0 = 1` is always `0`. -/
theorem val_zero (z : Z2) : z.val 0 = 0 := by
  have h := z.compat 0
  rw [show (0 : Nat) + 1 = 1 from rfl, show (2 : Nat) ^ 0 = 1 from rfl] at h
  rw [Nat.mod_one] at h
  exact h.symm

/-- Each residue is automatically reduced: `val k < 2^k`. -/
theorem val_lt (z : Z2) (k : Nat) : z.val k < 2 ^ k := by
  have h := z.compat k
  rw [← h]
  exact Nat.mod_lt _ (pow2_pos k)

/-- Coherence at a fixed lower level along successors:
    `val (j + d) % 2^j = val j`. -/
theorem val_mod_pow_add (z : Z2) (j d : Nat) :
    z.val (j + d) % 2 ^ j = z.val j := by
  induction d with
  | zero =>
    rw [Nat.add_zero]
    exact Nat.mod_eq_of_lt (val_lt z j)
  | succ d ih =>
    have harg : j + (d + 1) = (j + d) + 1 := by omega
    rw [harg]
    have hdvd : 2 ^ j ∣ 2 ^ (j + d) := pow_dvd_pow_two (by omega)
    have hmod : (z.val ((j + d) + 1) % 2 ^ (j + d)) % 2 ^ j
        = z.val ((j + d) + 1) % 2 ^ j := Nat.mod_mod_of_dvd _ hdvd
    rw [← hmod, z.compat (j + d)]
    exact ih

/-- Coherence across levels: `val k % 2^j = val j` for `j ≤ k`. -/
theorem val_mod_pow (z : Z2) {j k : Nat} (h : j ≤ k) :
    z.val k % 2 ^ j = z.val j := by
  have hk : k = j + (k - j) := by omega
  rw [hk]
  exact val_mod_pow_add z j (k - j)

/-- Two streams agreeing at every level are equal. -/
theorem ext {z w : Z2} (h : ∀ k, z.val k = w.val k) : z = w := by
  obtain ⟨v, c⟩ := z
  obtain ⟨v', c'⟩ := w
  have hv : v = v' := funext h
  subst hv
  rfl

/-- `ext` as an iff. -/
theorem ext_iff {z w : Z2} : z = w ↔ ∀ k, z.val k = w.val k := by
  constructor
  · rintro rfl k
    rfl
  · intro h
    exact ext h

/-- The `k`-th binary digit of `z` (coefficient of `2^k`), read off the
    `(k+1)`-st residue.  Consistency across levels (any `k+m` gives the same
    bit) is deferred to Q5 together with `Z2.cstep`. -/
def bit (z : Z2) (k : Nat) : Nat := (z.val (k + 1) / 2 ^ k) % 2

/-- Bits are `0` or `1`. -/
theorem bit_lt (z : Z2) (k : Nat) : z.bit k < 2 :=
  Nat.mod_lt _ (by decide)

/-- `n < 2^n`, by induction (kept local to avoid extra imports). -/
theorem lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have hp := pow2_pos n
    omega

/-- `Z2.ofNat` is injective. -/
theorem ofNat_injective : Function.Injective ofNat := by
  intro a b h
  have hv : ∀ k, a % 2 ^ k = b % 2 ^ k := by
    intro k
    have := congrFun (congrArg Z2.val h) k
    exact this
  have hkey := hv (a + b + 1)
  have ha : a < 2 ^ (a + b + 1) := by
    have h1 := lt_two_pow a
    have hd := pow_dvd_pow_two (show a ≤ a + b + 1 by omega)
    have h2 : 2 ^ a ≤ 2 ^ (a + b + 1) := Nat.le_of_dvd (pow2_pos _) hd
    omega
  have hb : b < 2 ^ (a + b + 1) := by
    have h1 := lt_two_pow b
    have hd := pow_dvd_pow_two (show b ≤ a + b + 1 by omega)
    have h2 : 2 ^ b ≤ 2 ^ (a + b + 1) := Nat.le_of_dvd (pow2_pos _) hd
    omega
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hkey
  exact hkey

/-! ### Parity of the orbit depends only on finitely many digits -/

/-- Decomposition `x = x % 2^m + 2^m * (x / 2^m)`, in the exact
    multiplication order used by `citer_add_pow2_mul`. -/
theorem nat_decomp (x m : Nat) :
    x = x % 2 ^ m + 2 ^ m * (x / 2 ^ m) := by
  have h := Nat.div_add_mod x (2 ^ m)
  omega

/-- If `i < m` and `x ≡ y (mod 2^m)`, the `i`-th parity bits agree. -/
theorem citer_parity_mod {m x y i : Nat} (hi : i < m)
    (h : x % 2 ^ m = y % 2 ^ m) :
    citer i x % 2 = citer i y % 2 := by
  rw [nat_decomp x m, nat_decomp y m]
  rw [citer_parity_add i m _ _ hi, citer_parity_add i m _ _ hi, h]

/-- More generally, `citer i x mod 2^(m-i)` depends only on `x mod 2^m`
    for `i ≤ m`.  This is the quantitative form of "the parity word of
    length `m` is determined by the residue mod `2^m`". -/
theorem citer_mod_eq_of_mod_eq {m i x y : Nat} (hi : i ≤ m)
    (h : x % 2 ^ m = y % 2 ^ m) :
    citer i x % 2 ^ (m - i) = citer i y % 2 ^ (m - i) := by
  obtain ⟨sx, hsx⟩ := citer_add_pow2_mul i m (x % 2 ^ m) (x / 2 ^ m) hi
  obtain ⟨sy, hsy⟩ := citer_add_pow2_mul i m (y % 2 ^ m) (y / 2 ^ m) hi
  rw [← nat_decomp x m] at hsx
  rw [← nat_decomp y m] at hsy
  rw [hsx, hsy, h]
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]

/-- `citer 1` is `cstep`. -/
theorem citer_one (x : Nat) : citer 1 x = cstep x := citer_succ 0 x

/-- `cstep x mod 2^k` depends only on `x mod 2^(k+1)`. -/
theorem cstep_mod {k x y : Nat} (h : x % 2 ^ (k + 1) = y % 2 ^ (k + 1)) :
    cstep x % 2 ^ k = cstep y % 2 ^ k := by
  have h' := citer_mod_eq_of_mod_eq (m := k + 1) (i := 1) (by omega) h
  rw [show k + 1 - 1 = k by omega] at h'
  rw [citer_one x, citer_one y] at h'
  exact h'

/-! ### `cstep` on `Z2`, modulo `2^k` -/

/-- `cstep` reduced modulo `2^k`, computed from the canonical
    representative `z.val (k+1)` (which is `< 2^(k+1)` by `val_lt`). -/
def cstepMod (k : Nat) (z : Z2) : Nat := cstep (z.val (k + 1)) % 2 ^ k

theorem cstepMod_eq (k : Nat) (z : Z2) :
    cstepMod k z = cstep (z.val (k + 1)) % 2 ^ k := rfl

/-- Spec: any lift `x` of `z` mod `2^(k+1)` gives the same `cstep` residue
    mod `2^k`. -/
theorem cstepMod_spec (z : Z2) {k x : Nat}
    (hx : x % 2 ^ (k + 1) = z.val (k + 1)) :
    cstep x % 2 ^ k = cstepMod k z := by
  unfold cstepMod
  have h2 : x % 2 ^ (k + 1) = z.val (k + 1) % 2 ^ (k + 1) := by
    rw [Nat.mod_eq_of_lt (val_lt z (k + 1))]
    exact hx
  exact cstep_mod h2

/-! ### Parity word of the 2-adic orbit -/

/-- The length-`k` parity prefix of the 2-adic orbit of `z`: bit `i` is the
    parity of the `i`-th Collatz iterate of any lift of `z` mod `2^(k+1)`.
    (Only meaningful for `i < k`; see `parityWordPrefix_eq`.) -/
def parityWordPrefix (z : Z2) (k i : Nat) : Nat :=
  citer i (z.val (k + 1)) % 2

/-- `parityWordPrefix` packaged as a `Fin k → Nat` word. -/
def parityWordPrefixFin (z : Z2) (k : Nat) : Fin k → Nat :=
  fun i => parityWordPrefix z k i

/-- Independence of the lift: for `i < k`, the `i`-th parity bit equals the
    parity of the `i`-th iterate of *any* `x ≡ z (mod 2^(k+1))`. -/
theorem parityWordPrefix_eq (z : Z2) {k i x : Nat} (hi : i < k)
    (hx : x % 2 ^ (k + 1) = z.val (k + 1)) :
    parityWordPrefix z k i = citer i x % 2 := by
  have hv : z.val (k + 1) % 2 ^ (k + 1) = z.val (k + 1) :=
    Nat.mod_eq_of_lt (val_lt z (k + 1))
  have h2 : z.val (k + 1) % 2 ^ (k + 1) = x % 2 ^ (k + 1) :=
    hv.trans hx.symm
  show citer i (z.val (k + 1)) % 2 = citer i x % 2
  exact citer_parity_mod (m := k + 1) (i := i) (by omega) h2

/-- The `Fin k` word agrees pointwise with `parityWordPrefix`. -/
theorem parityWordPrefixFin_apply (z : Z2) (k : Nat) (i : Fin k) :
    parityWordPrefixFin z k i = parityWordPrefix z k i := rfl

/-! ### Infinite analogue of `everett_surj` -/

/-- Every bit sequence `f : ℕ → ℕ` is realised as the parity word of some
    `z : Z2`.  This is the ℤ₂-shadow of `everett_surj`: compatibility of the
    approximants `x n < 2^n` is exactly `everett_bijection` applied to the
    shared prefix of `f`. -/
theorem exists_z2_of_bits (f : Nat → Nat) :
    ∃ z : Z2, ∀ k i, i < k → parityWordPrefix z k i = f i % 2 := by
  obtain ⟨x, hx⟩ : ∃ x : Nat → Nat,
      ∀ n, x n < 2 ^ n ∧ ∀ i, i < n → citer i (x n) % 2 = f i % 2 := by
    refine ⟨fun n => Classical.choose (everett_surj n f), ?_⟩
    intro n
    exact Classical.choose_spec (everett_surj n f)
  have hcompat : ∀ k, x (k + 1) % 2 ^ k = x k := by
    intro k
    have hpar : ∀ i, i < k →
        citer i (x (k + 1) % 2 ^ k) % 2 = citer i (x k) % 2 := by
      intro i hi
      have hmod : x (k + 1) % 2 ^ k = (x (k + 1) % 2 ^ k) % 2 ^ k :=
        (Nat.mod_eq_of_lt (Nat.mod_lt _ (pow2_pos k))).symm
      calc citer i (x (k + 1) % 2 ^ k) % 2
          = citer i (x (k + 1)) % 2 :=
            (citer_parity_mod hi hmod).symm
        _ = f i % 2 := (hx (k + 1)).2 i (by omega)
        _ = citer i (x k) % 2 := ((hx k).2 i hi).symm
    have hb := everett_bijection k (x (k + 1) % 2 ^ k) (x k) hpar
    rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (pow2_pos k)),
        Nat.mod_eq_of_lt (hx k).1] at hb
    exact hb
  refine ⟨{ val := x, compat := hcompat }, ?_⟩
  intro k i hi
  exact (hx (k + 1)).2 i (by omega)

end Z2

end CollatzEmriye
