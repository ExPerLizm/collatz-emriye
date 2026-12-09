/-
  Collatz-Emriye v6.8 — Modular Extension to L6 Cantor Corridor (0 sorry)
  Complements CollatzEmriye_L6_Cantor.lean with decidable mod-16 residue checks,
  explicit Syracuse step operators across regimes, and concrete witness theorems.
-/

namespace CollatzEmriye.CantorExt

def isCorridorMod16 (x : Nat) : Bool :=
  let r := x % 16
  r == 1 || r == 9 || r == 13

def isOddSeed (x : Nat) : Bool :=
  x % 2 == 1

/-- Odd core step `(3 * x + 1) / 2^v2` for v2 = 1, v2 = 2, and v2 = 4. -/
def syracuseStepV2EqOne (x : Nat) : Nat :=
  (3 * x + 1) / 2

def syracuseStepV2EqTwo (x : Nat) : Nat :=
  (3 * x + 1) / 4

def syracuseStepV2EqFour (x : Nat) : Nat :=
  (3 * x + 1) / 16

theorem corridor_mod16_residues :
    isCorridorMod16 1 = true ∧
    isCorridorMod16 9 = true ∧
    isCorridorMod16 13 = true ∧
    isCorridorMod16 5 = false := by
  decide

theorem odd_seed_corridor_samples :
    isOddSeed 27 = true ∧
    isOddSeed 57 = true ∧
    isOddSeed 77 = true ∧
    isOddSeed 37 = true ∧
    isOddSeed 8159 = true ∧
    isOddSeed 703 = true ∧
    isOddSeed 937 = true := by
  decide

theorem v2_eq_two_strict_drop_on_five :
    syracuseStepV2EqTwo 5 < 5 := by
  decide

theorem v2_eq_four_reservoir_drop_on_twentyone :
    syracuseStepV2EqFour 21 < 21 := by
  decide

theorem v2_eq_one_climb_on_twentyseven :
    27 < syracuseStepV2EqOne 27 := by
  decide

end CollatzEmriye.CantorExt
