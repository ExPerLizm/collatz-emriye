/-
  Collatz-Emriye v6.8 — Conditional Implication Layer for L6-B Open Boundaries (0 sorry)
  Makes explicit how L6-E1, L6-E2, and L6-E3 combine into a joint closure witness
  without turning open analytic obligations into unconditional theorems.
-/

namespace CollatzEmriye.L6BImplications

/-- Joint conjunction of the four open boundary propositions tracked in L6-B. -/
def JointL6EClosure
    (hE1 : Prop)
    (hE2 : Prop)
    (hE3Exceptions : Prop)
    (hE3Rpf : Prop) : Prop :=
  hE1 ∧ hE2 ∧ hE3Exceptions ∧ hE3Rpf

theorem joint_l6e_intro
    {hE1 hE2 hE3Exceptions hE3Rpf : Prop}
    (e1 : hE1)
    (e2 : hE2)
    (e3x : hE3Exceptions)
    (e3r : hE3Rpf) :
    JointL6EClosure hE1 hE2 hE3Exceptions hE3Rpf :=
  ⟨e1, e2, e3x, e3r⟩

theorem joint_l6e_elim_rpf
    {hE1 hE2 hE3Exceptions hE3Rpf : Prop}
    (h : JointL6EClosure hE1 hE2 hE3Exceptions hE3Rpf) :
    hE3Rpf :=
  h.2.2.2

theorem joint_l6e_elim_exceptions
    {hE1 hE2 hE3Exceptions hE3Rpf : Prop}
    (h : JointL6EClosure hE1 hE2 hE3Exceptions hE3Rpf) :
    hE3Exceptions :=
  h.2.2.1

/-- Rational RPF essential spectral radius cap `1733 / 2000` (`0.8665`) in `Nat` pair form. -/
def rpfCapNumerator : Nat := 1733
def rpfCapDenominator : Nat := 2000

theorem rpf_cap_strict_pos : 0 < rpfCapNumerator ∧ 0 < rpfCapDenominator := by
  decide

end CollatzEmriye.L6BImplications
