#!/usr/bin/env python3
"""Q3 — Empirical P1 scan (parity-word periodicity / orbit boundedness).

Pure Python 3, no deps. Scans seeds 1..N (N = 2^20 default; 2^22 if fast).

For each seed:
  1. total stopping time (first k with T^k(x) < x), max value, return-to-1
  2. first 64 parity bits of the T-orbit -> 8-bit / 12-bit window distinct counts
  3. block records: every time v2(x+1) >= 2 along the orbit (up to stopping time),
     record streak L = v2(x+1)-1 and exit valuation; accumulate A_j (odd count)
     and C_j (sum of v2 over steps). Check C_j ~ linear drift in j; find seeds
     with anomalously slow C_j growth ("resistant" seeds).

Output: work/empirical_scan_results.md
"""
import sys, time

N_TARGET = 1 << 20
N_FAST   = 1 << 22
PARITY_BITS = 64
W8, W12 = 8, 12
STEP_CAP = 10_000

def v2(n):
    """2-adic valuation of positive n."""
    return (n & -n).bit_length() - 1

def scan(N):
    t0 = time.time()
    # aggregate stats
    max_tst, max_tst_seed = 0, 0
    max_peak, max_peak_seed = 0, 0
    over_cap = []                # seeds exceeding STEP_CAP steps without drop below seed
    sum_tst = 0
    # parity windows: use dict of seen words per seed? For structure check we
    # collect global distinct counts per position and global multiset sizes.
    seen8 = set(); seen12 = set()
    distinct8_per_seed_max = 0; distinct8_per_seed_seed = 0
    distinct12_per_seed_max = 0; distinct12_per_seed_seed = 0
    # resistance metric: minimum over seeds of (C at stopping) / tst is trivially
    # avg drift; better: slowest initial drift = min C_j / (3.5 * A_j)? We use
    # ratio r = C_final / tst (mean v2 per step); low ratio => resisted descent.
    # Also track block records for drift linearity on a sample.
    resist = []                  # (ratio, seed, tst, C_final, A_final)
    # sample of seeds for C_j linearity: record trajectory for seeds 27, 97, ...
    sample_seeds = {27, 97, 255, 703, 6171, 837799 % N if N > 837799 else 703}
    sample_traj = {}
    v2v = v2
    for seed in range(1, N + 1):
        x = seed
        tst = 0
        peak = seed
        # parity bits
        w8 = 0; w12 = 0
        d8 = set(); d12 = set()
        # block / drift accumulators
        A = 0            # odd steps so far
        C = 0            # total v2 drained (sum of v2 of even results)
        traj = [] if seed in sample_seeds else None
        exceeded = False
        # parity bits of the first PARITY_BITS genuine T-iterates
        # (separate pass: the drift loop below collapses halvings, so its
        # iterates are not the T-orbit)
        xp = seed
        for k in range(PARITY_BITS):
            b = xp & 1
            w8 = ((w8 << 1) | b) & 0xFF
            w12 = ((w12 << 1) | b) & 0xFFF
            if k >= W8 - 1:
                d8.add(w8); seen8.add(w8)
            if k >= W12 - 1:
                d12.add(w12); seen12.add(w12)
            xp = xp >> 1 if b == 0 else (3 * xp + 1) >> 1
        for k in range(STEP_CAP):
            if x < seed and k > 0:
                break
            if x & 1:
                # block record when v2(x+1) >= 2
                vv = v2v(x + 1)
                A += 1
                C += vv              # 3x+1 step contributes v2(x+1)
                if vv >= 2:
                    L = vv - 1           # streak of forced halvings
                    if traj is not None:
                        traj.append((A, C, L))
                x = (3 * x + 1) >> vv
                # note: this collapses the odd step + following halvings
                # stopping count measured in T-steps below; approximate tst by
                # counting collapsed steps as 1 + vv
                tst += 1 + vv
                k_dummy = 0
            else:
                x >>= 1
                C += 1
                tst += 1
            if x > peak:
                peak = x
        else:
            exceeded = True
        if exceeded:
            over_cap.append(seed)
        if tst > max_tst:
            max_tst, max_tst_seed = tst, seed
        if peak > max_peak:
            max_peak, max_peak_seed = peak, seed
        sum_tst += tst
        if len(d8) > distinct8_per_seed_max:
            distinct8_per_seed_max, distinct8_per_seed_seed = len(d8), seed
        if len(d12) > distinct12_per_seed_max:
            distinct12_per_seed_max, distinct12_per_seed_seed = len(d12), seed
        ratio = C / tst if tst else 0.0
        resist.append((ratio, seed, tst, C, A))
        if traj is not None:
            sample_traj[seed] = traj
        if seed == N and N < N_TARGET:
            break
        if seed == (1 << 18) and time.time() - t0 > 240:
            print("# early abort: time budget", file=sys.stderr)
            return locals(), seed
    resist.sort()
    return locals(), N

def main():
    N = N_TARGET
    loc, done = scan(N)
    t_used = time.time() - loc['t0']
    lines = []
    A = lines.append
    A("# Q3 Empirical P1 scan — results\n")
    A(f"- Seeds scanned: 1..{done} (target 2^20 = {N_TARGET})")
    A(f"- Runtime: {t_used:.1f}s")
    A(f"- Mean total stopping time (to drop below seed): {loc['sum_tst']/done:.2f}")
    A(f"- Max stopping time: {loc['max_tst']} at seed {loc['max_tst_seed']}")
    A(f"- Max peak value: {loc['max_peak']} at seed {loc['max_peak_seed']}")
    A(f"- Seeds exceeding {STEP_CAP} steps without dropping below seed: "
      f"{len(loc['over_cap'])}" + (f" -> {loc['over_cap'][:20]}" if loc['over_cap'] else ""))
    A("\n## Parity-word windows (first 64 T-iterates)\n")
    A(f"- Global distinct 8-bit windows seen: {len(loc['seen8'])} / 256")
    A(f"- Global distinct 12-bit windows seen: {len(loc['seen12'])} / 4096")
    A(f"- Max distinct 8-bit windows in one seed's prefix: "
      f"{loc['distinct8_per_seed_max']} (seed {loc['distinct8_per_seed_seed']})")
    A(f"- Max distinct 12-bit windows in one seed's prefix: "
      f"{loc['distinct12_per_seed_max']} (seed {loc['distinct12_per_seed_seed']})")
    A("\n## Drift / resistance\n")
    A("Resistance metric: r = C_final / stopping_time (mean v2 per step; "
      "expected ~ 2 for random parity; lower = resisted descent longer).\n")
    A("Top-20 resistant seeds (smallest r):\n")
    A("| rank | seed | r | stopping time | C_final | odd count |")
    A("|---|---|---|---|---|---|")
    for i, (r, s, tst, C, Aodd) in enumerate(loc['resist'][:20], 1):
        A(f"| {i} | {s} | {r:.4f} | {tst} | {C} | {Aodd} |")
    A("\n## Sample C_j trajectories (block records)\n")
    for s in sorted(loc['sample_traj']):
        tr = loc['sample_traj'][s]
        A(f"- seed {s}: {len(tr)} blocks; first 10 (A,C,L): {tr[:10]}; "
          f"last: {tr[-1] if tr else '-'}")
    import os
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                       "empirical_scan_results.md")
    open(out, "w").write("\n".join(lines) + "\n")
    print("wrote", out)
    print("\n".join(lines))

if __name__ == "__main__":
    main()
