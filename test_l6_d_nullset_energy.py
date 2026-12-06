def v2(val: int) -> int:
    c = 0
    while val > 0 and (val & 1) == 0:
        val >>= 1
        c += 1
    return c

def step_odd(x: int) -> tuple[int, int]:
    y = 3 * x + 1
    k = v2(y)
    return (y >> k), k

def analyze_family_energy(name: str, seeds: list[int], max_m: int = 120) -> None:
    print(f"=== True Syracuse Contraction (3^m < 2^v_sum) on Family: {name} ===")
    for s in seeds:
        cur = s
        v_sum = 0
        first_m_ok = None
        first_drop_below_seed = None
        peak = s
        steps_to_1 = 0

        for m in range(1, max_m + 1):
            if cur == 1:
                break
            cur, k = step_odd(cur)
            steps_to_1 = m
            if cur > peak:
                peak = cur
            v_sum += k
            # True accelerated Syracuse contraction condition: 3^m < 2^v_sum
            if (3 ** m) < (1 << v_sum) and first_m_ok is None:
                first_m_ok = m
            if cur < s and first_drop_below_seed is None:
                first_drop_below_seed = m

        print(
            f"seed={s:8d} | first_m(3^m<2^v)={str(first_m_ok):>4} | "
            f"first_cur<seed={str(first_drop_below_seed):>4} | "
            f"total_odd_steps={steps_to_1:3d} | peak/seed={peak/s:8.2f}"
        )

if __name__ == "__main__":
    families = {
        "2^a - 1": [(1 << a) - 1 for a in range(5, 22, 2)],
        "2^a + 1": [(1 << a) + 1 for a in range(4, 22, 2)],
        "2^a - 3": [(1 << a) - 3 for a in range(5, 22, 2)],
    }
    for fam_name, fam_seeds in families.items():
        analyze_family_energy(fam_name, fam_seeds, max_m=150)
