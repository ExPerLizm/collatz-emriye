## Revision & Audit Status (v6.8 / v6.9 - TR / EN / DE / RU)

- **TR:** Collatz-Emriye aktif bir arastirma ve denetim cercevesidir; L5.5 ve L6-A..L6-D katmanlari ile 7/7 dogrulama kayitlari `LEDGER.md` uzerinde izlenmektedir. **L6-E** (L6-E1..E3: koridor disi gecisler, `(3/8)^L` kosullu olcu/bagimlilik siniri ve olcusu sifir/istisnai kumelerin tum `n >= 1` icin kapatilmasi) ile **RPF (0.8665)** spektral sinirinin kesilmis matrislerden sonsuz boyutlu operatore analitik koprusu acik problemdir; genel Collatz sanisinin tamamlanmis ispati iddia edilmemektedir. AYRINTI: `L6_OPEN_PROBLEM.md` | DOI: `10.5281/zenodo.24748812`.
- **EN:** Collatz-Emriye is an active research and audit framework; L5.5 and L6-A..L6-D layers plus 7/7 verification records are tracked in `LEDGER.md`. **L6-E** (L6-E1..E3: non-corridor transitions, `(3/8)^L` conditional measure/dependence bounds, and closing zero-measure/exceptional sets for all `n >= 1`) and the analytical bridge from truncated matrices to the infinite-dimensional operator for the **RPF (0.8665)** spectral bound remain open problems; no completed proof of the general Collatz conjecture is claimed. DETAILS: `L6_OPEN_PROBLEM.md` | DOI: `10.5281/zenodo.24748812`.
- **DE:** Collatz-Emriye ist ein aktiver Forschungs- und Auditrahmen; L5.5- und L6-A..L6-D-Schichten sowie 7/7-Pruefeintraege werden in `LEDGER.md` erfasst. **L6-E** (L6-E1..E3: korridorferne Uebergaenge, `(3/8)^L`-bedingte Mass-/Abhaengigkeitsschranken sowie Abschluss von Nullmengen/Ausnahmemengen fuer alle `n >= 1`) und die analytische Bruecke von endlichen Matrizen zum unendlichdimensionalen Operator fuer die **RPF-Schranke (0.8665)** bleiben offene Forschungsfragen; ein abgeschlossener Beweis der allgemeinen Collatz-Vermutung wird nicht beansprucht. DETAILS: `L6_OPEN_PROBLEM.md` | DOI: `10.5281/zenodo.24748812`.
- **RU:** Collatz-Emriye - otkrytaya issledovatelskaya i auditorskaya struktura; sloi L5.5 i L6-A..L6-D i zapisi 7/7 proverok fiksiruyutsya v `LEDGER.md`. **L6-E** (L6-E1..E3: vnekorridornye perekhody, uslovnye otsenki mery/zavisimosti `(3/8)^L` i zamknutie mnozhestv mery nol / isklyuchitelnykh traektorii dlya vsekh `n >= 1`) i analiticheskii perekhod ot usechennykh matrits k beskonechnomernomu operatoru dlya **granitsy RPF (0.8665)** ostayutsya otkrytymi zadachami; zavershennoe dokazatelstvo obshchei gipotezy Kollattsa ne zayavlyaetsya. PODROBNOSTI: `L6_OPEN_PROBLEM.md` | DOI: `10.5281/zenodo.24748812`.
## Revision Note (v6.9 — L6 Audit & 4-Language Status / 4 Dilli Durum)

- **TR:** Collatz–Emriye aktif bir araştırma ve denetim çerçevesidir; L1–L5 bulguları ve test kayıtları LEDGER.md üzerinde izlenmektedir. **L6 kapanışı** ve **RPF (.8665)** spektral sınırının tam analitik türetimi açık problemdir; genel Collatz sanısının tamamlanmış ispatı iddia edilmemektedir. Ayrıntı: L6_OPEN_PROBLEM.md | DOI: 10.5281/zenodo.24748812.
- **EN:** Collatz–Emriye is an active research and audit framework; L1–L5 findings and test records are tracked in LEDGER.md. **L6 closure** and the full analytical derivation of the **RPF (.8665)** spectral bound remain open problems; no completed proof of the general Collatz conjecture is claimed. Details: L6_OPEN_PROBLEM.md | DOI: 10.5281/zenodo.24748812.
- **DE:** Collatz–Emriye ist ein aktiver Forschungs- und Auditrahmen; Ergebnisse aus L1–L5 und Prüfeinträge werden in LEDGER.md erfasst. Der **L6-Abschluss** und die vollständige analytische Herleitung der **RPF-Schranke (.8665)** bleiben offene Forschungsfragen; ein abgeschlossener Beweis der allgemeinen Collatz-Vermutung wird nicht beansprucht. Details: L6_OPEN_PROBLEM.md | DOI: 10.5281/zenodo.24748812.
- **RU:** Collatz–Emriye — открытая исследовательская и аудиторская структура; результаты L1–L5 и записи проверок фиксируются в LEDGER.md. **Замыкание L6** и строгий аналитический вывод **спектральной границы RPF (.8665)** остаются открытыми задачами; завершённое доказательство общей гипотезы Коллатца не заявляется. Подробности: L6_OPEN_PROBLEM.md | DOI: 10.5281/zenodo.24748812.
# Collatz-Emriye (v6.8) - 2-Adic Dynamics & Machine-Verified Proof Chain

**Author:** Ergin Tekin ([https://ergintekin.com.tr](https://ergintekin.com.tr) | ergin@outlook.com)

## Overview
**Collatz-Emriye** investigates the Collatz Conjecture (3n+1) through 2-adic dynamics, Mersenne tail contraction, Ruelle-Perron-Frobenius (RPF) transfer operators, and a modular **L1-L6** verification pipeline.

### What is New in v6.8 (Adversarial Hardening)
1. **Lemma L5.5 (CollatzEmriye_L5_5.lean):** Machine-verified in Lean 4 with zero sorry. Proves deterministic carry isolation: T(K * 2^(m+1) + (2^m - 1)) = (3K + 1) * 2^m + (2^(m-1) - 1).
2. **Z3 128-Bit Symbolic Verification (verify_l5_5.py):** Proves UNSAT (zero counterexamples) for single Mersenne tail collapse and double-island buffer isolation (gap >= 1).
3. **L6 RPF Spectral Audit (verify_l6_spectral.py):** Verifies spectral gap approx 0.538 at depth k=12 under FC-SPEC-12 (r_ess <= 0.8665).

## Quick Run
```bash
lean CollatzEmriye_L5_5.lean
python verify_l5_5.py
python verify_l6_spectral.py
```
### One-Command Full Audit (Windows PowerShell)
```powershell
.\RUN_ALL.ps1
```





## Literature & Logical Gap Map
- **Proven Local / Modular Baseline:**
  - L5.5 binary block identity: `T(K * 2^(m+1) + 2^m - 1) = (3K + 1) * 2^m + 2^(m-1) - 1`.
  - Mod-16 valuation split: `v_2(3x + 1) in {2, 3} <=> x in {1, 9, 13} (mod 16)`, `v_2 >= 4 <=> x == 5 (mod 16)`.
  - L6-C single-step corridor descent: `x == 1 (mod 4), x > 1 => (3x + 1)/4 < x`.
- **Logical Gap to General Convergence (`forall n >= 1, exists k, T^k(n) = 1`):**
  1. `L6-E1`: Bounding arbitrary-length excursions in `x == 3 (mod 4)` (`T(4k+3) = 6k+5`) without bounded bit-width assumptions.
  2. `L6-E2`: Replacing naive independent product models with rigorous conditional cylinder bounds across 2-adic carries (`v_2 = 1` escape density is `(1/2)^L`, not `(3/8)^L`; mod-16 avoidance conditional ratios fluctuate up to `5/7` and `27/40`).
  3. `L6-E3`: Excluding zero-measure arithmetic families (`2^a - 1`, etc.) and proving an analytical bridge from truncated matrix eigenvalues (`|lambda_2|` oscillating `0.50 -> 0.24 -> 0.45 -> 0.37`) to an infinite-dimensional operator bound (`r_ess <= 0.8665` is currently a fixed specification parameter, not derived).
- **References:**
  - Terras, R. (1976). *A stopping time problem on the positive integers*. Acta Arithmetica, 30, 241-252.
  - Colussi, L. (2011). *The convergence classes of Collatz function*. Theoretical Computer Science, 412(39), 5409-5419.
  - Tao, T. (2019). *Almost all orbits of the Collatz map attain almost bounded values*. Forum of Mathematics, Pi, 10, e12.
  - Yolcu, E., Aaronson, S., & Heule, M. J. H. (2021). *An Automated Approach to the Collatz Conjecture*. CADE-28 / Journal of Automated Reasoning.

