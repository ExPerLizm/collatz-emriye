/-
  Collatz-Emriye v6.8 — Conditional Implication Layer for L6-B Open Boundaries (0 sorry)
  Makes explicit how L6-E1, L6-E2, and L6-E3 combine into a joint closure witness,
  and isolates each sub-gate dependency without turning open analytic obligations
  into unconditional theorems.
-/

namespace CollatzEmriye.L6BImplications

/-- Sub-gate bundle for local/off-corridor drift and conditional carry bounds (L6-E1 ∧ L6-E2). -/
def DriftAndCarryBounds (hE1 : Prop) (hE2 : Prop) : Prop :=
  hE1 ∧ hE2

/-- Sub-gate bundle for spectral operator closure and null-family exclusion (L6-E3). -/
def SpectralAndNullClosure (hE3Exceptions : Prop) (hE3Rpf : Prop) : Prop :=
  hE3Exceptions ∧ hE3Rpf

/-- Joint conjunction of the four open boundary propositions tracked in L6-B. -/
def JointL6EClosure
    (hE1 : Prop)
    (hE2 : Prop)
    (hE3Exceptions : Prop)
    (hE3Rpf : Prop) : Prop :=
  DriftAndCarryBounds hE1 hE2 ∧ SpectralAndNullClosure hE3Exceptions hE3Rpf

theorem joint_l6e_intro
    {hE1 hE2 hE3Exceptions hE3Rpf : Prop}
    (e1 : hE1)
    (e2 : hE2)
    (e3x : hE3Exceptions)
    (e3r : hE3Rpf) :
    JointL6EClosure hE1 hE2 hE3Exceptions hE3Rpf :=
  ⟨⟨e1, e2⟩, ⟨e3x, e3r⟩⟩

theorem joint_l6e_elim_e1
    {hE1 hE2 hE3Exceptions hE3Rpf : Prop}
    (h : JointL6EClosure hE1 hE2 hE3Exceptions hE3Rpf) :
    hE1 :=
  h.1.1

theorem joint_l6e_elim_e2
    {hE1 hE2 hE3Exceptions hE3Rpf : Prop}
    (h : JointL6EClosure hE1 hE2 hE3Exceptions hE3Rpf) :
    hE2 :=
  h.1.2

theorem joint_l6e_elim_exceptions
    {hE1 hE2 hE3Exceptions hE3Rpf : Prop}
    (h : JointL6EClosure hE1 hE2 hE3Exceptions hE3Rpf) :
    hE3Exceptions :=
  h.2.1

theorem joint_l6e_elim_rpf
    {hE1 hE2 hE3Exceptions hE3Rpf : Prop}
    (h : JointL6EClosure hE1 hE2 hE3Exceptions hE3Rpf) :
    hE3Rpf :=
  h.2.2

/-- Conditional closure step: if joint L6-E obligations imply global L6 closure,
    then supplying all four open hypotheses discharges global closure. -/
theorem conditional_global_closure
    {hE1 hE2 hE3Exceptions hE3Rpf hGlobal : Prop}
    (hBridge : JointL6EClosure hE1 hE2 hE3Exceptions hE3Rpf → hGlobal)
    (e1 : hE1)
    (e2 : hE2)
    (e3x : hE3Exceptions)
    (e3r : hE3Rpf) :
    hGlobal :=
  hBridge (joint_l6e_intro e1 e2 e3x e3r)

/-- Rational RPF essential spectral radius cap `1733 / 2000` (`0.8665`) in `Nat` pair form. -/
def rpfCapNumerator : Nat := 1733
def rpfCapDenominator : Nat := 2000

theorem rpf_cap_strict_pos : 0 < rpfCapNumerator ∧ 0 < rpfCapDenominator := by
  decide

theorem rpf_cap_lt_one : rpfCapNumerator < rpfCapDenominator := by
  decide

end CollatzEmriye.L6BImplications
