# Q7 Audit — Stale-Name / Overclaim Archaeology (2026-12-24)

Read-only audit pass after the work/ campaign files landed. Findings below;
remediation applied in the same commit (see "Status" column).

## Issues found and disposition

| # | File → location | Claim | Verdict | Status |
|---|---|---|---|---|
| 1 | `index.html` c4 + dicts | "⟺ Bernstein–Lagarias Periodicity Conjecture" phrased as Lean-proved | OVERSTATED | **FIXED** — relabelled "literature correspondence, not Lean-proved" in TR/EN/DE/RU |
| 2 | `index.html` openp EN/DE/RU | open core "provably equivalent to BL" | OVERSTATED | **FIXED** — "corresponds, as a literature identification, to the ℕ-restriction" |
| 3 | `L6_OPEN_PROBLEM.md` | "sieve now reaches mod 128" | STALE | **FIXED** — mod-512 (38 classes, no deaths) |
| 4 | `L6_OPEN_PROBLEM.md` | "Next gates in flight: LTE even, mod-256, BakerV2Bound, Everett surj" | STALE | **FIXED** — all closed; new leads listed |
| 5 | `L6_OPEN_PROBLEM.md` | everett = injectivity only | STALE | **FIXED** — both directions |
| 6 | `L6_OPEN_PROBLEM.md` | "code_sorry=0 across 9 Lean files" | STALE | **FIXED** — 17 files |
| 7 | `L6_OPEN_PROBLEM.md` L28 | `ExoticFourSphere`/42-file `ZilberPinkHeights` as live components | OVERSTATED | **FIXED** — annotated external refs; bridge rebuilt on proved lemmas |
| 8 | `L6_OPEN_PROBLEM.md` L3 | inventory pre-campaign only | STALE | **FIXED** — work/ layer listed |
| 9 | `README.md` | v6.8-era; "Verifies spectral gap (r_ess ≤ 0.8665)" | STALE/OVERSTATED | **PARTIAL** — banner note added; full rewrite deferred |
| 10 | `PROOFS.md` | verified layers = 3 old files + retired `(3/8)^L` | STALE | **PARTIAL** — banner note added |
| 11 | `EMRIYE_BRIDGE_REV_20261208.md` | names removed theorem identifiers | BROKEN REF | **FIXED** — marked historical record |
| 12 | `LEDGER.md` | mod-512/capstone/z2/p1 seals missing | STALE | **FIXED** — entries appended |
| 13 | `work/RESEARCH_PROGRAM.md` | Q1/Q2 marked READY | STALE | **FIXED** — Q1/Q2/Q3 statuses updated |
| 14 | `.github/workflows/verify.yml` | `periodicity_core.olean` never built → CI fail | BROKEN | **FIXED** — build step added |
| 15 | `SHA256SUMS.txt` | new files absent | STALE | **FIXED** — resealed |
| 16 | `work/CYCLE_STRUCTURE.md` | mod-16/32 era statement | STALE (minor) | noted, doc is dated |
| 17 | `.zenodo.json` | v7.0 metadata | STALE (minor) | deferred to next release cut |
| 18 | `index.html` repo list | omits z2_streams, p1_obligations | STALE | **FIXED** — added |

## Verified accurate (no action needed)
- mod-512 = 38 classes / "no deaths" statements match `minimal_counterexample.lean`.
- Pills: `streak_iff_dvd`, LTE, capstone "TEOREM", E1 falsified — all match code.
- `L6_OPEN_PROBLEM.md` E1/E2/E3 audit sections — honest.
- `CollatzEmriye_L6_B.lean` 4 axioms — labelled, dead letters, no consumer.
- `lean/CollatzConditionalBridges.lean` + verifier — rebuilt honestly.
- `PadicLogBound` — hypothesis parameter, never axiom: honoured.

**Verdict: 18 rows flagged; 14 fixed this commit, 2 partial, 2 deferred (minor).**
