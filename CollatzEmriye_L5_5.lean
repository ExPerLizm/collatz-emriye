/-
  Collatz-Emriye Framework (v6.6)
  Lemma L5.5: Mersenne Tail Contraction & Carry Isolation Barrier
  Author: Ergin Tekin (ExPerL)
  Status: Machine-Verified (Zero `sorry`, Zero Warnings)
-/

namespace CollatzEmriye

def syracuseHalf (n : Nat) : Nat :=
  (3 * n + 1) / 2

def mersenneNode (K m : Nat) : Nat :=
  K * (2 ^ (m + 1)) + (2 ^ m - 1)

theorem lemma_L5_5_mersenne_step (K m : Nat) (hm : m ≥ 2) :
    syracuseHalf (mersenneNode K m) = mersenneNode (3 * K + 1) (m - 1) := by
  unfold syracuseHalf mersenneNode
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hsub : k + 2 - 1 = k + 1 := by omega
  rw [hsub]
  have hpow1 : 2 ^ (k + 2 + 1) = 8 * 2 ^ k := by
    calc 2 ^ (k + 2 + 1) = 2 ^ k * 2 ^ 3 := Nat.pow_add 2 k 3
    _ = 8 * 2 ^ k := by simp [Nat.mul_comm]
  have hpow2 : 2 ^ (k + 2) = 4 * 2 ^ k := by
    calc 2 ^ (k + 2) = 2 ^ k * 2 ^ 2 := Nat.pow_add 2 k 2
    _ = 4 * 2 ^ k := by simp [Nat.mul_comm]
  have hpow3 : 2 ^ (k + 1) = 2 * 2 ^ k := by
    calc 2 ^ (k + 1) = 2 ^ k * 2 ^ 1 := Nat.pow_add 2 k 1
    _ = 2 * 2 ^ k := by simp [Nat.mul_comm]
  have hpos : 2 ^ k ≥ 1 := Nat.one_le_pow k 2 (by decide)
  rw [hpow1, hpow2, hpow3]
  have hlin1 : K * (8 * 2 ^ k) = 8 * (K * 2 ^ k) := by
    calc K * (8 * 2 ^ k) = (K * 8) * 2 ^ k := (Nat.mul_assoc K 8 (2 ^ k)).symm
    _ = (8 * K) * 2 ^ k := by rw [Nat.mul_comm K 8]
    _ = 8 * (K * 2 ^ k) := Nat.mul_assoc 8 K (2 ^ k)
  have hlin2 : (3 * K + 1) * (4 * 2 ^ k) = 12 * (K * 2 ^ k) + 4 * 2 ^ k := by
    calc (3 * K + 1) * (4 * 2 ^ k) = (3 * K) * (4 * 2 ^ k) + 1 * (4 * 2 ^ k) := Nat.right_distrib (3 * K) 1 (4 * 2 ^ k)
    _ = 12 * (K * 2 ^ k) + 4 * 2 ^ k := by
      rw [Nat.one_mul, Nat.mul_assoc 3 K (4 * 2 ^ k)]
      have hsub2 : K * (4 * 2 ^ k) = 4 * (K * 2 ^ k) := by
        calc K * (4 * 2 ^ k) = (K * 4) * 2 ^ k := (Nat.mul_assoc K 4 (2 ^ k)).symm
        _ = (4 * K) * 2 ^ k := by rw [Nat.mul_comm K 4]
        _ = 4 * (K * 2 ^ k) := Nat.mul_assoc 4 K (2 ^ k)
      rw [hsub2, ← Nat.mul_assoc 3 4 (K * 2 ^ k)]
  rw [hlin1, hlin2]
  generalize K * 2 ^ k = P
  generalize 2 ^ k = B at hpos ⊢
  omega

theorem lemma_L5_5_mod4_brake (K : Nat) :
    (3 * mersenneNode K 1 + 1) % 4 = 0 := by
  unfold mersenneNode
  simp only [Nat.pow_one]
  omega

end CollatzEmriye