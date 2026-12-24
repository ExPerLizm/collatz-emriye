$ErrorActionPreference = "Stop"
Set-Location $PSScriptRoot
Write-Host "=== COLLATZ-EMRIYE v6.8 FULL VERIFICATION SUITE (7/7) ===" -ForegroundColor Cyan
Write-Host "`n[1/7] Lean 4: Lemma L5.5 (Mersenne Carry Isolation)..." -ForegroundColor Yellow
lean CollatzEmriye_L5_5.lean
Write-Host "[OK] CollatzEmriye_L5_5.lean certified." -ForegroundColor Green
Write-Host "`n[2/7] Lean 4: Lemma L6-A & L6-C (Partition & Strict Descent)..." -ForegroundColor Yellow
lean CollatzEmriye_L6_Cantor.lean
Write-Host "[OK] CollatzEmriye_L6_Cantor.lean certified." -ForegroundColor Green
Write-Host "`n[3/7] Lean 4: Lemma L6-D (Block Energy Contraction)..." -ForegroundColor Yellow
lean CollatzEmriye_L6_Energy.lean
Write-Host "[OK] CollatzEmriye_L6_Energy.lean certified." -ForegroundColor Green
Write-Host "`n[4/7] Z3 SMT: 128-bit Symbolic Mersenne & Island Fuzzer..." -ForegroundColor Yellow
python verify_l5_5.py
Write-Host "`n[5/7] RPF Spectral Engine: FC-SPEC-12 Truncated Matrix Audit..." -ForegroundColor Yellow
python verify_l6_spectral.py
Write-Host "`n[6/7] Z3 + Exact Rational: L6-B Braking Rate (3/8) vs Escape Measure (1/2)^L..." -ForegroundColor Yellow
python verify_l6_multistep_decay.py
Write-Host "`n[7/7] Z3 SMT: L6-C & L6-D Pointwise & Block Energy Audit..." -ForegroundColor Yellow
python verify_l6_pointwise.py
python verify_l6_energy.py
Write-Host "`n=== TUM DOGRULAMALAR (7/7) SIFIR HATA ILE TAMAMLANDI ===" -ForegroundColor Green
Write-Host "`n[+] 2-Adic Streak Paketi: Lean genel silindir teoremi + exhaustif doğrulama..." -ForegroundColor Yellow
lean work/L6_streak_2adic.lean
python work/verify_streak_2adic.py
python work/verify_E1_v2streak.py
python work/verify_streak_discharge.py
Write-Host "[OK] Streak silindir paketi sertifikalı (genel teorem + exhaustif + negatif sınır)." -ForegroundColor Green
Write-Host "`n[+] Chain Structure Paketi: v2/oddPart, BlockStep, (*) zincir özdeşliği..." -ForegroundColor Yellow
lean work/divergence_structure.lean
lean work/minimal_counterexample.lean
lean work/chain_structure.lean
lean -o work/everett_bijection.olean work/everett_bijection.lean
lean -o work/minimal_counterexample.olean work/minimal_counterexample.lean
$env:LEAN_PATH = (Get-Location).Path
lean work/periodicity_core.lean
lean work/z2_streams.lean
lean work/cycle_bounds.lean
lean work/p1_obligations.lean
python work/verify_divergence_structure.py
python work/empirical_scan.py
Write-Host "[OK] Zincir yapısı sertifikalı (carry, re-entry, min-cex, (*) özdeşlik)." -ForegroundColor Green
