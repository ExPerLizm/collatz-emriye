"""Dependency-free, reproducible stochastic surrogate and real-orbit diagnostics.
Run: python work/surrogate_sim.py --samples 100000 --trials 100000
No finite experiment establishes almost-sure convergence or Collatz.
"""
import argparse
import json
import math
import random
from fractions import Fraction


def rate(c):
    if c < 1:
        return math.inf
    if c == 1:
        return math.log(2)
    return (c - 1) * math.log(c - 1) - c * math.log(c) + c * math.log(2)


def valuation(n):
    return (n & -n).bit_length() - 1


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--samples', type=int, default=100000)
    p.add_argument('--trials', type=int, default=100000)
    p.add_argument('--seed', type=int, default=20260227)
    p.add_argument('--max-steps', type=int, default=10000)
    a = p.parse_args()
    if min(a.samples, a.trials, a.max_steps) <= 0 or a.samples > 2**30 - 1:
        p.error('positive counts required; samples <= 2**30-1')
    rng = random.Random(a.seed)
    # Inverse CDF geometric(p=1/2), support 1,2,... .
    def geom():
        return int(-math.log2(1.0 - rng.random())) + 1
    path = []
    total = 0
    for r in range(1, 100001):
        total += geom()
        if r in (10, 100, 1000, 10000, 100000):
            path.append(dict(r=r, mean_v=total/r,
                             log_S=r*math.log(3)-total*math.log(2)))
    ldp = []
    for length in (20, 100, 400):
        sums = [sum(geom() for _ in range(length)) for _ in range(a.trials)]
        for c in (math.log2(3), math.log2(3/0.8665)):
            hits = sum(s < length*c for s in sums)
            ldp.append(dict(L=length, c=c, hits=hits, trials=a.trials,
                            empirical_rate=(-math.log(hits/a.trials)/length
                                            if hits else None),
                            I=rate(c), chernoff_bound=math.exp(-length*rate(c))))
    initial = [0]*31
    visits = [0]*31
    ever = [0]*31
    total_visits = 0
    censored = 0
    seeds = rng.sample(range(1, 2**30), a.samples)
    for seed in seeds:
        x = seed >> valuation(seed)
        depth = valuation(x+1)-1
        for L in range(1, min(depth, 30)+1):
            initial[L] += 1
        deepest = 0
        steps = 0
        # Count odd states before first hit of 1; no artificial terminal cycle.
        while x != 1 and steps < a.max_steps:
            depth = valuation(x+1)-1
            deepest = max(deepest, depth)
            for L in range(1, min(depth, 30)+1):
                visits[L] += 1
            total_visits += 1
            y = 3*x+1
            x = y >> valuation(y)
            steps += 1
        censored += x != 1
        for L in range(1, min(deepest, 30)+1):
            ever[L] += 1
    rows = []
    for L in range(1, 31):
        rows.append(dict(L=L, initial_hits=initial[L],
                         initial_haar_reference=a.samples*2.0**(-L),
                         ever_hits=ever[L], visit_hits=visits[L],
                         visit_frequency=visits[L]/total_visits if total_visits else None,
                         haar_per_visit=2.0**(-L),
                         visit_ratio=visits[L]/(total_visits*2.0**(-L))
                         if total_visits else None,
                         conditional_odd_cylinder=str(Fraction(1, 2**L)),
                         haar_union_tail=str(Fraction(1, 2**(L+1))),
                         conditional_odd_sum_tail=str(Fraction(1, 2**(L-1)))))
    print(json.dumps(dict(config=vars(a), surrogate_path=path, ldp=ldp,
                          real_orbits=dict(population='uniform distinct positive seeds < 2^30; strip initial powers of two',
                                           odd_visits=total_visits, censored=censored,
                                           rows=rows),
                          warnings=['ever-hit counts have no 2^-L null prediction',
                                    'visits share deterministic tails; no independent-binomial error bars',
                                    'initial stripped odd distribution is not exactly Haar',
                                    'sum tail is a union bound, not exact nested union measure']), indent=2))


if __name__ == '__main__':
    main()
