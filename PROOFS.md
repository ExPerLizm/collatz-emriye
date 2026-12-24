> **2026-12-24 note:** The verified-layers list below is outdated. Current inventory: work/chain_structure.lean (LTE complete + Baker hypothesis), work/everett_bijection.lean, work/minimal_counterexample.lean (mod-512), work/periodicity_core.lean (capstone), work/z2_streams.lean, work/p1_obligations.lean - all 0 sorry. (3/8)^L was retired as an escape measure. See work/Q7_AUDIT.md.

## Revision & Audit Status (v6.8 / v6.9 - TR / EN / DE / RU)

- **TR:** Collatz-Emriye aktif bir arastirma ve denetim cercevesidir; L5.5 ve L6-A..L6-D katmanlari ile 7/7 dogrulama kayitlari `LEDGER.md` uzerinde izlenmektedir. **L6-E** (L6-E1..E3: koridor disi gecisler, `(3/8)^L` kosullu olcu/bagimlilik siniri ve olcusu sifir/istisnai kumelerin tum `n >= 1` icin kapatilmasi) ile **RPF (0.8665)** spektral sinirinin kesilmis matrislerden sonsuz boyutlu operatore analitik koprusu acik problemdir; genel Collatz sanisinin tamamlanmis ispati iddia edilmemektedir. AYRINTI: `L6_OPEN_PROBLEM.md` | DOI: `10.5281/zenodo.24748812`.
- **EN:** Collatz-Emriye is an active research and audit framework; L5.5 and L6-A..L6-D layers plus 7/7 verification records are tracked in `LEDGER.md`. **L6-E** (L6-E1..E3: non-corridor transitions, `(3/8)^L` conditional measure/dependence bounds, and closing zero-measure/exceptional sets for all `n >= 1`) and the analytical bridge from truncated matrices to the infinite-dimensional operator for the **RPF (0.8665)** spectral bound remain open problems; no completed proof of the general Collatz conjecture is claimed. DETAILS: `L6_OPEN_PROBLEM.md` | DOI: `10.5281/zenodo.24748812`.
- **DE:** Collatz-Emriye ist ein aktiver Forschungs- und Auditrahmen; L5.5- und L6-A..L6-D-Schichten sowie 7/7-Pruefeintraege werden in `LEDGER.md` erfasst. **L6-E** (L6-E1..E3: korridorferne Uebergaenge, `(3/8)^L`-bedingte Mass-/Abhaengigkeitsschranken sowie Abschluss von Nullmengen/Ausnahmemengen fuer alle `n >= 1`) und die analytische Bruecke von endlichen Matrizen zum unendlichdimensionalen Operator fuer die **RPF-Schranke (0.8665)** bleiben offene Forschungsfragen; ein abgeschlossener Beweis der allgemeinen Collatz-Vermutung wird nicht beansprucht. DETAILS: `L6_OPEN_PROBLEM.md` | DOI: `10.5281/zenodo.24748812`.
- **RU:** Collatz-Emriye - otkrytaya issledovatelskaya i auditorskaya struktura; sloi L5.5 i L6-A..L6-D i zapisi 7/7 proverok fiksiruyutsya v `LEDGER.md`. **L6-E** (L6-E1..E3: vnekorridornye perekhody, uslovnye otsenki mery/zavisimosti `(3/8)^L` i zamknutie mnozhestv mery nol / isklyuchitelnykh traektorii dlya vsekh `n >= 1`) i analiticheskii perekhod ot usechennykh matrits k beskonechnomernomu operatoru dlya **granitsy RPF (0.8665)** ostayutsya otkrytymi zadachami; zavershennoe dokazatelstvo obshchei gipotezy Kollattsa ne zayavlyaetsya. PODROBNOSTI: `L6_OPEN_PROBLEM.md` | DOI: `10.5281/zenodo.24748812`.
# Collatz-Emriye (v6.8 / Audit v6.9) - 2-Adic Dynamics & Machine-Verified Proof Chain

**Author:** Ergin Tekin ([https://ergintekin.com.tr](https://ergintekin.com.tr) | ergin@outlook.com)

## Scope Summary
- **Verified / Checked Layers:** Lean 4 modules (`CollatzEmriye_L5_5.lean`, `CollatzEmriye_L6_Cantor.lean`, `CollatzEmriye_L6_Energy.lean`), 128-bit Z3 symbolic checks (`L5.5-K1..K3`, `L6-C`, `L6-D`), mod-16 / `(3/8)^L` cylinder measure calculations, and truncated RPF matrix diagnostics (`FC-SPEC-12`, depths k = 8, 10, 12) logged in `LEDGER.md`.
- **Open Research Targets:** Full closure of **L6-E** (`L6-E1`, `L6-E2`, `L6-E3` across all `n >= 1`) and the analytical bridge from finite-depth RPF matrices to the infinite-dimensional operator essential spectral radius bound (`r_ess <= 0.8665`).

## Quick Run
Run `.\RUN_ALL.ps1` from the repository root to execute the full verification suite.

