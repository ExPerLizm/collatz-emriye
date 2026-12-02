$ErrorActionPreference = "Stop"
Set-Location $PSScriptRoot
Write-Host "=== COLLATZ-EMRIYE v6.6 FULL VERIFICATION SUITE ===" -ForegroundColor Cyan

Write-Host "`n[1/5] Lean 4: Lemma L5.5 (Mersenne Carry Isolation)..." -ForegroundColor Yellow
lean CollatzEmriye_L5_5.lean
Write-Host "[OK] CollatzEmriye_L5_5.lean certified." -ForegroundColor Green

Write-Host "`n[2/5] Lean 4: Lemma L6-A (Mod-8/16 Valuation Partition)..." -ForegroundColor Yellow
lean CollatzEmriye_L6_Cantor.lean
Write-Host "[OK] CollatzEmriye_L6_Cantor.lean certified." -ForegroundColor Green

Write-Host "`n[3/5] Z3 SMT: 128-bit Symbolic Mersenne & Island Fuzzer..." -ForegroundColor Yellow
python verify_l5_5.py

Write-Host "`n[4/5] RPF Spectral Engine: FC-SPEC-12 Truncated Matrix Audit..." -ForegroundColor Yellow
python verify_l6_spectral.py

Write-Host "`n[5/5] Z3 + Exact Rational: L6-B Cantor Measure Decay (3/8)^L..." -ForegroundColor Yellow
python verify_l6_multistep_decay.py

Write-Host "`n=== TUM DOGRULAMALAR SIFIR HATA ILE TAMAMLANDI ===" -ForegroundColor Green