import work.everett_bijection
import work.minimal_counterexample

set_option linter.defProp false

/-!
# Collatz-Emriye Conditional Bridges — REBUILT (honest version)

Rebuild after the referee audit (`work/REFEREE_AUDIT.md` §4, verdict:
OVERCLAIMED). The previous version of this file packaged three "gates"
whose fields were unproved assumptions or vacuous/tautological bookkeeping,
and referenced a "42-file ZilberPinkHeights / arithmetic geometry
collection" that does NOT exist in this repository. That collection is not
present here and is not imported.

This rebuild wires each gate to content that is ACTUALLY PROVED in
`work/*.lean` (standalone Lean 4 core, 0 sorry, `.olean` present):

* L6-E1 → `TwoAdicCoprimalityGate`: the proved coprimality lemma
  `CollatzEmriye.Everett.pow2_dvd_three_mul_iff`
  (2^{L+1} ∣ 3w ↔ 2^{L+1} ∣ w), from `work/everett_bijection.lean`.
  The old field `twoAdicValuationCap` asserted
  `v2(3^k - 2^m) ≤ k + C` for all k,m — an unproved Ridout-type estimate
  strictly stronger than the trivial bound ~1.585k, spot-checked only to
  k ≤ 45. It is REMOVED, not weakened; the missing statement is recorded
  as an uninstantiated `Prop` in `OpenObligations`.

* L6-E2 → `MinimalDescentGate`: proved minimal-counterexample facts from
  `work/minimal_counterexample.lean` — a minimal counterexample is odd and
  ≡ 3 (mod 4). The old energy-dissipation-bound field was TAUTOLOGICAL:
  `energyAfter + ν ≤ energyBefore` already implies `energyAfter < energyBefore`.

* L6-E3 → `ParityCylinderGate`: proved Everett injectivity from
  `work/everett_bijection.lean` — equal length-k parity prefixes force
  congruence mod 2^k. The old orbit-cut-out field was VACUOUS
  (`∃ poly, 0 < poly.coeff` is always inhabited).

`OpenObligations` records — as bare `Prop` fields that assert nothing —
the three statements that would be needed to restore the old overclaimed
gates. Each carries a `-- REQUIRES:` marker. Nothing in this file proves
or assumes them; supplying a proof IS the open problem.

The three gates are still fields of `EmriyeClosurePackage`, but every
canonical instance is discharged by a proved theorem, so
`provedEmriyePackage` is inhabited by real Collatz content. What this
file does NOT do: prove Collatz, close L6, or connect to L6-B's axioms
(which remain dead letters — no theorem consumes them).
-/

namespace CollatzEmriye.ConditionalBridges

open CollatzEmriye.Everett
open CollatzEmriye.Minimal

/-! ## L6-E1 (rewired): 2-adic coprimality, PROVED content -/

/-- 2-adic coprimality gate. The single field is exactly the statement of
    the proved theorem `CollatzEmriye.Everett.pow2_dvd_three_mul_iff`.

    -- REQUIRES (for the removed strong form): an effective bound
       `v2(3^k - 2^m) ≤ k + C` for all k,m — an unproved Ridout-type
       estimate strictly beyond the trivial ~1.585k bound. -/
structure TwoAdicCoprimalityGate where
  /-- 2^{L+1} ∣ 3w ↔ 2^{L+1} ∣ w (coprimality of 2^{L+1} and 3). -/
  coprime_pow2 : ∀ L w : Nat, 2 ^ (L + 1) ∣ 3 * w ↔ 2 ^ (L + 1) ∣ w

/-- Canonical instance discharged by the proved work/ lemma. -/
def TwoAdicCoprimalityGate.proved : TwoAdicCoprimalityGate where
  coprime_pow2 := CollatzEmriye.Everett.pow2_dvd_three_mul_iff

/-! ## L6-E2 (rewired): minimal-counterexample descent, PROVED content -/

/-- Minimal-counterexample descent gate. Both fields are proved theorems of
    `work/minimal_counterexample.lean`.

    -- REQUIRES (for the removed tautological form): a non-tautological
       contraction/energy law for Collatz orbits; no proved candidate
       exists in work/*.lean. -/
structure MinimalDescentGate where
  /-- A minimal counterexample is odd. -/
  minimal_odd : ∀ n : Nat, IsMinimal n → n % 2 = 1
  /-- A minimal counterexample is ≡ 3 (mod 4). -/
  minimal_mod4 : ∀ n : Nat, IsMinimal n → n % 4 = 3

/-- Canonical instance discharged by proved work/ lemmas.
    (The work/ theorems take `n` implicitly; the gate fields are explicit
    `∀ n`, so the instance wraps them in lambdas.) -/
def MinimalDescentGate.proved : MinimalDescentGate where
  minimal_odd := fun n h => CollatzEmriye.Minimal.minimal_odd (n := n) h
  minimal_mod4 := fun n h => CollatzEmriye.Minimal.minimal_mod4 (n := n) h

/-! ## L6-E3 (rewired): parity-cylinder uniqueness, PROVED content -/

/-- Parity-cylinder gate. The field is exactly the proved Everett
    injectivity theorem from `work/everett_bijection.lean`.

    -- REQUIRES (for the removed vacuous form): an orbit-isolation
       statement of Zilber-Pink type. The previous field
       (`∃ poly, 0 < poly.coeff`) was always inhabited and proved nothing. -/
structure ParityCylinderGate where
  /-- Equal length-k parity prefixes force x ≡ y (mod 2^k). -/
  everett : ∀ k x y : Nat, CollatzEmriye.Everett.parityEq k x y →
    x % 2 ^ k = y % 2 ^ k

/-- Canonical instance discharged by the proved work/ lemma. -/
def ParityCylinderGate.proved : ParityCylinderGate where
  everett := CollatzEmriye.Everett.everett_bijection

/-! ## Open obligations: named, never asserted -/

/-- Record of the three statements that would be needed to restore the
    previous (overclaimed) gate fields. Fields are bare `Prop`s: they name
    what is missing and assert nothing. No instance of this structure with
    inhabited fields is provided anywhere in the repository. -/
structure OpenObligations where
  /-- -- REQUIRES: effective bound `v2(3^k - 2^m) ≤ k + C` for all k,m
      (unproved Ridout-type estimate, strictly beyond the trivial bound;
      spot-checked only to k ≤ 45 by the Python verifier). -/
  twoAdicValuationCap : Prop
  /-- -- REQUIRES: a non-tautological contraction law for Collatz-orbit
      "energy" — the previous field was provable from its own hypotheses. -/
  energyDissipation : Prop
  /-- -- REQUIRES: an orbit-isolation statement of Zilber-Pink type — the
      previous field was vacuous (∃ poly, 0 < poly.coeff). -/
  orbitIsolation : Prop

/-! ## Package and proof-bearing consequences -/

/-- Rebuilt Emriye closure package: three gates whose canonical instances
    are discharged by PROVED theorems from `work/*.lean`, plus an honest
    record of the still-open obligations. -/
structure EmriyeClosurePackage where
  gateE1 : TwoAdicCoprimalityGate
  gateE2 : MinimalDescentGate
  gateE3 : ParityCylinderGate
  openObligations : OpenObligations

/-- Canonical package built entirely from proved content. The caller still
    chooses the (unproved) obligation propositions — they are data naming
    what is open, not assumptions asserted by this file. -/
def provedEmriyePackage (ob : OpenObligations) : EmriyeClosurePackage where
  gateE1 := TwoAdicCoprimalityGate.proved
  gateE2 := MinimalDescentGate.proved
  gateE3 := ParityCylinderGate.proved
  openObligations := ob

/-- Proof-bearing consequence of gateE1: the coprimality step used
    throughout the work/ carry-chain proofs is available from the package. -/
theorem package_two_adic_coprime (pkg : EmriyeClosurePackage) (L w : Nat) :
    2 ^ (L + 1) ∣ 3 * w ↔ 2 ^ (L + 1) ∣ w :=
  pkg.gateE1.coprime_pow2 L w

/-- Proof-bearing consequence of gateE2: minimal-counterexample congruence
    constraints flow through the package. -/
theorem package_minimal_mod4 (pkg : EmriyeClosurePackage) (n : Nat)
    (h : IsMinimal n) : n % 4 = 3 :=
  pkg.gateE2.minimal_mod4 n h

/-- Proof-bearing consequence of gateE3: parity-cylinder congruence
    uniqueness flows through the package. -/
theorem package_parity_congruence (pkg : EmriyeClosurePackage) (k x y : Nat)
    (h : CollatzEmriye.Everett.parityEq k x y) :
    x % 2 ^ k = y % 2 ^ k :=
  pkg.gateE3.everett k x y h

end CollatzEmriye.ConditionalBridges
