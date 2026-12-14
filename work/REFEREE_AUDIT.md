# Independent Referee Audit — Collatz-Emriye Proof Chain (2026-12-14)

Scope: `CollatzEmriye_L6_B.lean`, `lean/CollatzEmriye_L6_E_Bridge.lean`,
`lean/CollatzConditionalBridges.lean`, `lean/CollatzEmriye_L6_B_Implications.lean`,
`L6_OPEN_PROBLEM.md`, `verifier/verify_emriye_bridges.py`, `work/*.lean`.
Question under audit: *what does each link actually prove, and how do they connect?*
Verdict scale: **SOUND** (proves what it says) / **VACUOUS** (type-checks, no content) /
**TAUTOLOGICAL** (conclusion already in hypotheses) / **OVERCLAIMED** (label > content).

---

## 1. `CollatzEmriye_L6_B.lean` — SOUND but nearly empty of mathematics

- The four `axiom … : Prop` declarations (lines 42–57) are **uninterpreted
  propositions**: they name the open obligations without asserting them. This is
  the honest pattern — nothing downstream can accidentally assume E1–E3. ✔
- `ProvableCore` (lines 66–100): all theorems are `rfl`/`decide` on definitional
  equalities or literal numerals (`3^1 < 2^2`, etc.). They verify *arithmetic
  witnesses* suggestive of the `3^m < 2^v` contraction pattern — they prove no
  statement about any orbit. **VACUOUS** as Collatz content; harmless.
- `#print axioms` audit block: good practice; confirms no `sorryAx`.

## 2. `lean/CollatzEmriye_L6_E_Bridge.lean` — SOUND bookkeeping, zero content

- `L6EState` + `stepState_steps_mono`, `stepState_v2_mono`: correct trivial
  monotonicity lemmas about the ledger record.
- `L6EOpenObligations`: structure of four `Prop` fields — correct conditional
  pattern; the structure *stores* the obligations, proves none.
- **Chain check:** nothing in this file consumes the axioms of L6-B or produces
  a hypothesis usable by another theorem. It is a data scaffold.

## 3. `lean/CollatzEmriye_L6_B_Implications.lean` — SOUND, purely logical

- `joint_l6e_intro` / `*_elim_*` / `conditional_global_closure`: correct
  ∧-introduction/elimination. The only real theorem —
  `conditional_global_closure` — states *if* (E1∧E2∧E3∧RPF) ⇒ Global, *then*
  the four hypotheses give Global. This is `(P → Q) → P → Q`; the bridge
  implication `JointL6EClosure → hGlobal` is itself assumed as a parameter and
  is never constructed anywhere in the repo. **The missing link is not the
  four gates — it is this implication, which is exactly Collatz.**

## 4. `lean/CollatzConditionalBridges.lean` (Emriye Bridge) — OVERCLAIMED

This is where the audit finds real problems:

- `TwoAdicClosureGate.twoAdicValuationCap` **assumes as a field**
  `v2Val ≤ k + coeffBound + szpiroExponent` for all `k,m` with `3^k ≠ 2^m`.
  This is not a provable-or-checked hypothesis: it IS the (strong, possibly
  false) Diophantine claim. The trivial bound is `v2(|3^k−2^m|) ≤ ~1.585k`;
  the field asserts `≤ k + C`, i.e. strictly stronger than the trivial bound —
  essentially a Ridout-type effective estimate, unproved, and verified only for
  `k ≤ 45` by `verify_emriye_bridges.py`.
- `NavierStokesRPFEnergyGate.energyDissipationBound`: the field's own
  hypothesis `energyAfter + viscosityNum ≤ energyBefore` already implies the
  conclusion `energyAfter < energyBefore` (omega). The Python "verification"
  subtracts 3 from 10000 twenty-four times and asserts it decreased.
  **TAUTOLOGICAL** — verifies arithmetic, not the gate.
- `AnglePathSpiralIsolationGate.cutOutOverIntegers`: requires only
  `∃ poly, 0 < poly.coeff` — always inhabited. **VACUOUS**.
- `l6_closure_conditional_reduction`: docstring claims it "reduces the L6
  closure threshold to a single finite integer horizon". What it proves is
  `a ≤ a+b+c+d ∧ …` by omega — a tautology about a sum dominating its summands.
  It performs **no reduction**. **OVERCLAIMED label.**
- `energy_strict_contraction_beyond_skolem`: correct, but is a projection of a
  field — content is whatever is assumed.
- Names: `EffectiveRidout`, `Szpiro`, `Skolem`, `NavierStokes`,
  `ZilberPinkHeights`, `ExoticFourSphere` are borrowings — none of the
  referenced mathematics is invoked or needed by the fields. The "42-file
  arithmetic geometry collection" is referenced in docs but **does not exist in
  this repository** — audited: no such files present.

### Emriye bridge — mathematical contribution verdict
**None, currently.** The bridge neither supplies hypotheses usable by the L6
core nor derives any consequence checkable against Collatz dynamics. Its only
real function is naming three open gates after famous theorems. Recommended:
either delete, or rewrite each gate so its fields state *verifiable* Collatz
facts (e.g. the proved streak/carry identities) and one honestly-labelled
conjectural field.

## 5. `verifier/verify_emriye_bridges.py` — OVERCLAIMED "4/4 PASS"

- `L6-E1 check`: tests `v2(3^k−2^m) ≤ k+76` for `k ≤ 45` — a region where the
  cap is trivially satisfied; says nothing about the field's quantifier.
- `L6-E2 check`: verifies that `e−3 < e`. Pure tautology.
- `L6-E3 check`: asserts a tower function returns positive. Vacuous.
- The `[PASS]` lines therefore certify arithmetic sanity, not the bridges.
  Labels should say `SCAFFOLD CHECK`, not `PASS`.

## 6. `L6_OPEN_PROBLEM.md` — mostly accurate; two staleness issues

- §46–51 now stale: says the all-`L` cylinder equivalence is a "paper argument" —
  **`streak_iff_dvd` is proved in `work/L6_streak_2adic.lean` (all L, 0 sorry)**.
- Line 6 counts "9 Lean files"; `work/` now adds three more compiled modules.
- Otherwise honest: falsified E1, underivable 0.8665, and the ρ∈ℕ₊ open core
  are correctly recorded.

## 7. `work/*.lean` (new campaign files) — SOUND, the only real content

- `L6_streak_2adic.lean` — `streak_iff_dvd`, `iterate_scaled`: correct and
  non-vacuous; the theorem quantifies over all `L, x`. ✔
- `divergence_structure.lean` — carry/re-entry identities: correct equalities;
  they prove *necessary* structure for divergence, and the docs correctly do
  not claim sufficiency or exclusion. ✔
- `minimal_counterexample.lean` — descent lemmas and mod-32 residue sieve:
  correct; the "survivor" set is stated as a proved-descent complement, not as
  "only possible counterexamples". ✔

---

## Chain map (what actually connects to what)

```
PROVED        streak_iff_dvd ─┐
(work/)       iterate_scaled  ├→ divergence_structure (carry chain)
              minimal_cex ────┘   ↓ (necessary conditions only)
                                  ρ ∈ ℕ₊ exclusion   ← OPEN CORE

L6_B.lean     4 axioms (names only) ──X──> nothing consumes them
L6_E_Bridge   ledger scaffold ───────X──> nothing consumes it
Implications  ∧-logic + (P→Q)→P→Q ──X──> hBridge never constructed
CondBridges   assumed fields ───────X──> no Collatz content
```

The proof chain has **two disconnected components**: the `work/` theorems
(real, connected, ending at an honestly-labelled open core) and the `lean/`
scaffold (consistent, vacuous, ending nowhere). The four L6-B axioms are
dead letters — no theorem references them.

## Required repairs (priority order)

1. `L6_OPEN_PROBLEM.md`: mark `streak_iff_dvd` as Lean-proved; fix file counts.
2. `verify_emriye_bridges.py`: rename `[PASS]` → `[SCAFFOLD]`; the E2 "energy"
   check should be labelled tautological or removed.
3. `CollatzConditionalBridges.lean`: docstrings must not say "reduces" /
   "verifies"; `twoAdicValuationCap` needs a comment that it is an unproved
   strong assumption strictly beyond the trivial bound.
4. Decide the Emriye bridge's fate: it currently contributes zero to the
   proof chain; either rebuild it on the proved `work/` lemmas or isolate it
   as explicitly speculative notation.
5. Remove or annotate "42-file ZilberPinkHeights collection" references —
   the collection is not present in the repository.

## Follow-up (2026-12-15) — bridge rebuilt, audit items resolved

§4 repair items executed: `lean/CollatzConditionalBridges.lean` rewritten — every gate now discharged by PROVED theorems (`pow2_dvd_three_mul_iff`, `minimal_odd`/`minimal_mod4`, `everett_bijection` from work/*.lean); removed fields recorded as uninstantiated `Prop`s in `OpenObligations` with `-- REQUIRES:` markers; "ZilberPinkHeights" references deleted. `verifier/verify_emriye_bridges.py` relabelled ([STRUCTURE]/[ARITHMETIC]/[PROOF]) — no misleading PASS. Bridge now carries real (modest) Collatz content; still does not touch L6-B axioms or claim closure. Stale name references in EMRIYE_BRIDGE_REV_20261208.md/LEDGER.md are historical records.
