"""L6-E2 verification: parity-vector conjugacy vs empirical v2 transition chain.

Tests, for the accelerated odd map T(x) = (3x+1)/2^v2(3x+1):

  (A) Across-seed i.i.d.: for x uniform odd mod 2^m, the k-th step valuation
      v2(T^k(x) chain) has P(v2 = j) -> 2^{-j} exactly (geometric, mean 2),
      and is independent of the v2-history, because the k-th iterate's
      residue mod 2^{j+1} is equidistributed conditioned on the low bits
      (parity-vector bijection, Bernstein-Lagarias).

  (B) Within-orbit transition matrix: empirical P(v2_{n+1}=j | v2_n=i)
      averaged over many orbits converges to the same geometric law
      (independent of i), up to O(1/sqrt(N)) noise. Deviation = finite-sample.

  (C) Conditioning bias: restricting to corridor events (x ≡ {1,9,13} mod 16,
      or v2=1 streak >= 3) DOES skew the conditional ratios -> this is the
      source of the observed 5/8, 3/5, 7/12, 5/7 fluctuations. They are
      conditioning effects on a biased sub-ensemble, not non-independence of
      the underlying parity process.

  (D) Large deviations: fraction of seeds with empirical mean v2 < c over
      first L steps decays like exp(-L I(c)); I(c) computed via Cramér for
      Geom(p=1/2) on {1,2,...}, M(t) = e^t/(2 - e^t).

Run:  python work/e2_parity_conjugacy_test.py
"""
from __future__ import annotations

import math
import random
from fractions import Fraction


def v2_of(m: int) -> int:
    v = 0
    while m % 2 == 0:
        m //= 2
        v += 1
    return v


def step(x: int) -> tuple[int, int]:
    """One accelerated step; returns (next odd, v2)."""
    y = 3 * x + 1
    v = v2_of(y)
    return y >> v, v


def orbit_v2_seq(seed: int, L: int) -> tuple[list[int], list[int]]:
    """v2 sequence and residue-mod-16 sequence of iterates, L steps (no early stop)."""
    x = seed | 1  # force odd
    vs, r16 = [], []
    for _ in range(L):
        r16.append(x % 16)
        x, v = step(x)
        vs.append(v)
    return vs, r16


# ---------- (A) marginal law across seeds ----------
def test_marginal(num_seeds: int = 200_000, k: int = 6, mod: int = 1 << 20) -> None:
    print("=== (A) marginal P(v2_k = j) across uniform odd seeds ===")
    rng = random.Random(12345)
    counts = [0] * 12
    for _ in range(num_seeds):
        x = (rng.randrange(mod >> 1) << 1) | 1  # uniform odd < 2^20
        for _ in range(k):
            x, v = step(x)
        counts[min(v, 11)] += 1
    for j in range(1, 8):
        emp = counts[j] / num_seeds
        th = 2.0 ** (-j)
        print(f"  j={j}: emp={emp:.6f}  theory=2^-{j}={th:.6f}  diff={emp-th:+.6f}")


# ---------- (B) within-orbit transition matrix ----------
def test_transitions(num_seeds: int = 4000, L: int = 400) -> None:
    print("=== (B) empirical transition P(v2_{n+1}=j | v2_n=i) ===")
    rng = random.Random(999)
    trans = [[0] * 9 for _ in range(9)]
    tot = [0] * 9
    for _ in range(num_seeds):
        seed = rng.randrange(1, 1 << 40) | 1
        vs, _ = orbit_v2_seq(seed, L)
        for a, b in zip(vs, vs[1:]):
            if a <= 8 and b <= 8:
                trans[a][b] += 1
                tot[a] += 1
    hdr = "      " + "".join(f"j={j:<7}" for j in range(1, 6))
    print(hdr)
    for i in range(1, 5):
        if tot[i] == 0:
            continue
        row = "".join(f"{trans[i][j]/tot[i]:<9.4f}" for j in range(1, 6))
        print(f"  i={i} n={tot[i]:<7} {row}")
    print("  theory: 0.5000   0.2500   0.1250   0.0625   0.0313  (indep of i)")
    # chi-square-ish deviation of pooled next-step distribution
    pooled = [sum(trans[i][j] for i in range(1, 9)) for j in range(9)]
    n = sum(pooled)
    chi = sum((pooled[j] - n * 2 ** -j) ** 2 / (n * 2 ** -j) for j in range(1, 7))
    print(f"  pooled chi2 (j=1..6, 5 dof): {chi:.1f}")


# ---------- (C) conditioning bias ----------
def test_conditioning(num_seeds: int = 4000, L: int = 400) -> None:
    print("=== (C) conditional ratios under corridor conditioning ===")
    rng = random.Random(7)
    # P(v2=1 next | current x ≡ r mod 16)
    cond16 = {r: [0, 0] for r in (1, 5, 9, 13, 3, 7, 11, 15)}
    # P(streak continues | streak length s)
    streak_cnt = {s: [0, 0] for s in (0, 1, 2, 3, 4)}
    for _ in range(num_seeds):
        seed = rng.randrange(1, 1 << 40) | 1
        vs, r16 = orbit_v2_seq(seed, L)
        cur = 0
        for idx, v in enumerate(vs):
            r = r16[idx]
            if r in cond16:
                cond16[r][0] += 1
                if v == 1:
                    cond16[r][1] += 1
            s = min(cur, 4)
            streak_cnt[s][0] += 1
            if v == 1:
                streak_cnt[s][1] += 1
            cur = cur + 1 if v == 1 else 0
    exact = {1: 0.0, 5: 0.0, 9: 0.0, 13: 0.0, 3: 1.0, 7: 1.0, 11: 1.0, 15: 1.0}
    for r, (n, h) in sorted(cond16.items()):
        if n:
            print(f"  x≡{r:>2} mod16: P(v2=1)={h/n:.4f}  (n={n})   theory exact={exact[r]}")
    for s, (n, h) in sorted(streak_cnt.items()):
        if n:
            print(f"  streak={s}: P(v2=1 next)={h/n:.4f}  (n={n})")


# ---------- (D) large deviations ----------
def cramer_rate(c: float) -> float:
    """Cramer rate I(c) for X~Geom(1/2) on {1,2,...}, mean 2, for c<2."""
    # M(t) = e^t/(2 - e^t); solve c = d/dt log M = 1 + e^t/(2-e^t) -> e^t = 2(c-1)/c
    if c <= 1:
        return float("inf")
    et = 2 * (c - 1) / c
    t = math.log(et)
    return c * t - math.log(et / (2 - et))


def test_ldp(thresholds=(math.log2(3), 1.7, 1.8, 1.9),
             Ls=(10, 20, 40, 80), num_seeds: int = 60_000) -> None:
    print("=== (D) P(mean v2 over L steps < c) vs exp(-L I(c)) ===")
    rng = random.Random(31337)
    for c in thresholds:
        print(f"  c={c:.4f}  I(c)={cramer_rate(c):.5f}  (mult 3*2^-c={3*2**-c:.4f})")
    for L in Ls:
        sums = [0] * len(thresholds)
        for _ in range(num_seeds):
            seed = rng.randrange(1, 1 << 40) | 1
            x = seed
            tot = 0
            for _ in range(L):
                x, v = step(x)
                tot += v
            for k, c in enumerate(thresholds):
                if tot / L < c:
                    sums[k] += 1
        row = "  ".join(
            f"c={c:.3f}:emp={sums[k]/num_seeds:.2e},pred={math.exp(-L*cramer_rate(c)):.2e}"
            for k, c in enumerate(thresholds)
        )
        print(f"  L={L:>3}: {row}")


# ---------- (E) worst-case: seeds engineered for low mean v2 ----------
def test_adversarial() -> None:
    print("=== (E) adversarial families (measure-zero but real) ===")
    for a in (8, 12, 16, 20, 24):
        for label, s in ((f"2^{a}-1", (1 << a) - 1), (f"2^{a}+1", (1 << a) + 1)):
            x = s
            tot = 0
            steps = 0
            while x != 1 and steps < 10_000:
                x, v = step(x)
                tot += v
                steps += 1
            mv = tot / steps if steps else 0
            print(f"  {label}: steps={steps} mean_v2={mv:.4f} mult={3*2**-mv:.4f}")


if __name__ == "__main__":
    test_marginal()
    test_transitions()
    test_conditioning()
    test_ldp()
    test_adversarial()
