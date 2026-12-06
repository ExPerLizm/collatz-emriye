from fractions import Fraction

try:
    import z3
    HAS_Z3 = True
except ImportError:
    HAS_Z3 = False


def v2(val: int) -> int:
    c = 0
    while val > 0 and (val & 1) == 0:
        val >>= 1
        c += 1
    return c


def step_odd_collatz(x: int) -> tuple[int, int]:
    """Returns (next_odd_x, v2_valuation) for odd x > 0."""
    y = 3 * x + 1
    k = v2(y)
    return (y >> k), k


def verify_exact_streak(x0: int, streak_len: int) -> tuple[bool, int]:
    """Verifies exact integer arithmetic for `streak_len` steps of T(x)=(3x+1)/2."""
    if x0 <= 3 or (x0 & 1) == 0:
        return False, 0
    cur = x0
    exact_steps = 0
    for _ in range(streak_len):
        if (cur % 4) != 3:
            return False, exact_steps
        # For x = 3 (mod 4), 3x + 1 = 2 (mod 4), so v2 == 1
        cur = (3 * cur + 1) >> 1
        exact_steps += 1
    return True, exact_steps


def trace_non_corridor_run(seed: int, max_steps: int = 80) -> dict:
    """Tracks consecutive odd steps where x % 4 == 3 and peak trajectory value."""
    x = seed
    streak_mod3 = 0
    max_streak_mod3 = 0
    max_x = seed
    max_ratio = Fraction(1, 1)
    log = []

    for t in range(max_steps):
        mod4 = x % 4
        nxt, k = step_odd_collatz(x)
        if nxt > max_x:
            max_x = nxt
        ratio = Fraction(max_x, seed)
        if ratio > max_ratio:
            max_ratio = ratio

        if mod4 == 3:
            streak_mod3 += 1
            if streak_mod3 > max_streak_mod3:
                max_streak_mod3 = streak_mod3
        else:
            streak_mod3 = 0

        log.append((t, x, mod4, k, nxt))
        x = nxt
        if x == 1:
            break

    return {
        "seed": seed,
        "final_x": x,
        "steps_ran": len(log),
        "max_streak_mod3": max_streak_mod3,
        "max_x": max_x,
        "max_ratio_to_seed": float(max_ratio),
        "log": log,
    }


def z3_bounded_mod3_streak(bits: int = 64, streak_len: int = 6) -> str:
    """Checks if an odd BitVec of width `bits` can stay x % 4 == 3 for `streak_len` steps."""
    if not HAS_Z3:
        return "SKIPPED (z3 not installed)"

    s = z3.Solver()
    x0 = z3.BitVec("x0", bits)
    s.add(z3.UGT(x0, 3))
    s.add((x0 & 1) == 1)

    cur = x0
    for _ in range(streak_len):
        s.add((cur & 3) == 3)
        nxt = z3.LShR(3 * cur + 1, 1)
        cur = nxt

    res = str(s.check())
    if res == "sat":
        m = s.model()
        val = m[x0].as_long()
        ok, exact_len = verify_exact_streak(val, streak_len)
        return (
            f"SAT (x0={val}, exact_check={ok}, exact_streak={exact_len}/{streak_len})"
        )
    return f"{res.upper()} (no {bits}-bit x0 > 3 stays 3 (mod 4) for {streak_len} steps)"


if __name__ == "__main__":
    sample_seeds = [3, 7, 11, 15, 27, 31, 63, 127, 255, 1023]
    print("=== L6-E1 Python Trajectory Check ===")
    for sd in sample_seeds:
        info = trace_non_corridor_run(sd, max_steps=80)
        print(
            f"seed={info['seed']:4d} | steps={info['steps_ran']:2d} | "
            f"max_mod3_streak={info['max_streak_mod3']:2d} | "
            f"max_x/seed={info['max_ratio_to_seed']:.4f} | end={info['final_x']}"
        )

    print("\n=== L6-E1 Bounded Z3 Check ===")
    for r in [2, 4, 6, 8]:
        print(z3_bounded_mod3_streak(bits=64, streak_len=r))[cite: 1]