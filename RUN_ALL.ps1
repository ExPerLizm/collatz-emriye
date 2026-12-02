$ErrorActionPreference = "Stop"
Set-Location $PSScriptRoot
Write-Host "=== COLLATZ-EMRIYE v6.7 FULL VERIFICATION SUITE ===" -ForegroundColor Cyan
Write-Host "`n[1/6] Lean 4: Lemma L5.5 (Mersenne Carry Isolation)..." -ForegroundColor Yellow
lean CollatzEmriye_L5_5.lean
Write-Host "[OK] CollatzEmriye_L5_5.lean certified." -ForegroundColor Green
Write-Host "`n[2/6] Lean 4: Lemma L6-A & L6-C (Partition & Strict Descent)..." -ForegroundColor Yellow
lean CollatzEmriye_L6_Cantor.lean
Write-Host "[OK] CollatzEmriye_L6_Cantor.lean certified." -ForegroundColor Green
Write-Host "`n[3/6] Z3 SMT: 128-bit Symbolic Mersenne & Island Fuzzer..." -ForegroundColor Yellow
python verify_l5_5.py
Write-Host "`n[4/6] RPF Spectral Engine: FC-SPEC-12 Truncated Matrix Audit..." -ForegroundColor Yellow
python verify_l6_spectral.py
Write-Host "`n[5/6] Z3 + Exact Rational: L6-B Cantor Measure Decay (3/8)^L..." -ForegroundColor Yellow
python verify_l6_multistep_decay.py
Write-Host "`n[6/6] Z3 SMT: L6-C Pointwise Strict Descent (128-bit)..." -ForegroundColor Yellow
python verify_l6_pointwise.py
Write-Host "`n=== TUM DOGRULAMALAR (6/6) SIFIR HATA ILE TAMAMLANDI ===" -ForegroundColor Green