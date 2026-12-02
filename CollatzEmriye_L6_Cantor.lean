/-
  Collatz-Emriye Framework (v6.7-alpha)
  Lemma L6-A: Mod-8 / Mod-16 Exact Valuation Partition
  Author: Ergin Tekin (ExPerL)
  Status: Machine-Verified (Zero sorry)
-/

namespace CollatzEmriye

-- x == 1 (mod 8) => v_2(3x + 1) = 2
theorem lemma_L6_exact_v2_eq_2 (K : Nat) :
    (3 * (8 * K + 1) + 1) % 8 = 4 := by
  omega

-- x == 5 (mod 8) => v_2(3x + 1) >= 3
theorem lemma_L6_exact_v2_ge_3 (K : Nat) :
    (3 * (8 * K + 5) + 1) % 8 = 0 := by
  omega

-- x == 13 (mod 16) => v_2(3x + 1) = 3
theorem lemma_L6_exact_v2_eq_3 (K : Nat) :
    (3 * (16 * K + 13) + 1) % 16 = 8 := by
  omega

-- x == 5 (mod 16) => v_2(3x + 1) >= 4 (Reservoir Burst)
theorem lemma_L6_exact_v2_ge_4 (K : Nat) :
    (3 * (16 * K + 5) + 1) % 16 = 0 := by
  omega

end CollatzEmriye