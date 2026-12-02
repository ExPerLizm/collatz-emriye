# Collatz-Emriye (v6.6) - 2-Adic Dynamics & Machine-Verified Proof Chain

**Author:** Ergin Tekin ([https://ergintekin.com.tr](https://ergintekin.com.tr) | ergin@outlook.com)

## Overview
**Collatz-Emriye** investigates the Collatz Conjecture (3n+1) through 2-adic dynamics, Mersenne tail contraction, Ruelle-Perron-Frobenius (RPF) transfer operators, and a modular **L1-L6** verification pipeline.

### What is New in v6.6 (Adversarial Hardening)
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


