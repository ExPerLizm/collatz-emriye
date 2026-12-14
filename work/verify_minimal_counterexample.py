"""Exact bounded stopping-time cylinders, using integer arithmetic only.

T(n)=n/2 (even), (3n+1)/2 (odd). A hard residue r modulo 2**k
means EXISTS n>1 in that class with T**j(n)>=n for every 1<=j<=k+2.
Thus exclusion means ALL positive n>1 in that class drop within the budget.
No inference from testing only the least representative is made.
"""
from __future__ import annotations

import argparse


def shortcut(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def no_drop_interval(r: int, budget: int) -> tuple[int, int | None] | None:
    """All q>=0 with n=2**budget*q+r>1 and no drop: an exact interval.

    Parity of the first budget states depends only on r modulo 2**budget.
    Each iterate is A*q+B. Intersect the linear inequalities A*q+B>=n.
    None as upper endpoint denotes infinity; None as result denotes empty.
    """
    modulus = 1 << budget
    a, b = modulus, r
    lo, hi = (1 if r <= 1 else 0), None
    for _ in range(budget):
        assert a % 2 == 0
        if b % 2:
            a, b = 3 * a // 2, (3 * b + 1) // 2
        else:
            a, b = a // 2, b // 2
        c, d = a - modulus, r - b  # c*q >= d
        if c > 0:
            lo = max(lo, -((-d) // c))
        elif c < 0:
            upper = (-d) // (-c)
            hi = upper if hi is None else min(hi, upper)
        elif d > 0:
            return None
        if hi is not None and lo > hi:
            return None
    return lo, hi


def drops(n: int, budget: int) -> bool:
    current = n
    for _ in range(budget):
        current = shortcut(current)
        if current < n:
            return True
    return False


def compressed(values: list[int]) -> str:
    """Lossless arithmetic-run encoding; a:b:2 means a,a+2,...,b."""
    if not values:
        return "[]"
    runs = []
    start = end = values[0]
    for value in values[1:]:
        if value == end + 2:
            end = value
        else:
            runs.append(str(start) if start == end else f"{start}:{end}:2")
            start = end = value
    runs.append(str(start) if start == end else f"{start}:{end}:2")
    return "[" + ",".join(runs) + "]"


def self_test() -> None:
    for budget in range(1, 9):
        modulus = 1 << budget
        for n in range(3, 5000, 2):
            interval = no_drop_interval(n % modulus, budget)
            q = n // modulus
            predicted = interval is not None and q >= interval[0] and (
                interval[1] is None or q <= interval[1]
            )
            assert predicted == (not drops(n, budget)), (budget, n, interval)
    assert drops(11, 5) and not drops(27, 5)  # same mod16 is NOT same 5-step parity


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-k", type=int, default=16)
    parser.add_argument("--full", action="store_true", help="print every exact hard residue set")
    args = parser.parse_args()
    if not 1 <= args.max_k <= 16:
        parser.error("max-k must be in 1..16")
    self_test()
    print("T=shortcut; hard=exists n>1 with no drop in j=1..k+2; no floating point")
    print("k budget hard/all-odd eventual-hard finite-only")
    for k in range(1, args.max_k + 1):
        budget, modulus = k + 2, 1 << k
        hard, eventual = set(), set()
        witnesses = {}
        for r in range(1, 1 << budget, 2):
            interval = no_drop_interval(r, budget)
            if interval is None:
                continue
            residue = r % modulus
            hard.add(residue)
            witnesses.setdefault(residue, (1 << budget) * interval[0] + r)
            if interval[1] is None:
                eventual.add(residue)
        assert eventual <= hard
        assert all(not drops(n, budget) for n in witnesses.values())
        print(f"{k:2} {budget:2} {len(hard)}/{modulus//2} {len(eventual)} {len(hard-eventual)}")
        if args.full or k <= 6:
            print("  hard=" + compressed(sorted(hard)))
    print("Self-tests passed. Use --full for lossless sets through k=16.")


if __name__ == "__main__":
    main()
