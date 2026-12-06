from fractions import Fraction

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

def mod16_corridor_breakdown() -> None:
    print("=== 1. Mod-16 Residue & x == 1 (mod 4) Corridor Breakdown ===")
    odd_mod16 = list(range(1, 16, 2))
    corridor_1mod4 = [r for r in odd_mod16 if r % 4 == 1]  # {1, 5, 9, 13}
    braking_23 = [r for r in odd_mod16 if v2(3 * r + 1) in (2, 3)]  # {1, 9, 13}
    corridor_braking_23 = [r for r in corridor_1mod4 if v2(3 * r + 1) in (2, 3)]  # {1, 9, 13}

    for r in odd_mod16:
        val_k = v2(3 * r + 1)
        in_corr = "YES" if r % 4 == 1 else "NO "
        print(f"x = {r:2d} (mod 16) | corridor_1mod4={in_corr} | v2(3x+1) = {val_k}")

    print(f"\nAll odd residues rate v2 in {{2,3}}: {Fraction(len(braking_23), len(odd_mod16))} (3/8)")
    print(f"Corridor x==1(mod 4) rate v2 in {{2,3}}: {Fraction(len(corridor_braking_23), len(corridor_1mod4))} (3/4)")
    print(f"Corridor x==1(mod 4) rate v2 >= 4: {Fraction(1, len(corridor_1mod4))} (1/4)")

def conditional_corridor_measures(max_L: int = 6) -> None:
    print("\n=== 2. Conditional Measure vs Naive Independent Powers ===")
    print(f"{'L':>2} | {'Cond Corridor mu(C_L)':<22} | {'(3/4)^L Indep':<16} | {'Cond v2>=4 mu(D_L)':<22} | {'(1/4)^L Indep'}")
    print("-" * 98)

    # Stay in x == 1 (mod 4) after odd step for L steps: mod 2^(L+2) tracks parity and mod-4
    for L in range(1, max_L + 1):
        mod_base = 1 << (L + 2)
        total_odds = mod_base >> 1

        c_hits = 0
        d_hits = 0
        for r in range(1, mod_base, 2):
            cur = r
            ok_c = True
            ok_d = True
            for _ in range(L):
                if (cur & 3) != 1:
                    ok_c = False
                nxt, k = step_odd(cur)
                if k < 4:
                    ok_d = False
                cur = nxt
            if ok_c:
                c_hits += 1
            if ok_d:
                d_hits += 1

        mu_c = Fraction(c_hits, total_odds)
        mu_d = Fraction(d_hits, total_odds)
        print(
            f"{L:2d} | {str(mu_c):<22} | {str(Fraction(3, 4)**L):<16} | "
            f"{str(mu_d):<22} | {str(Fraction(1, 4)**L)}"
        )

def energy_condition_frequency(max_m: int = 6, sample_limit: int = 2000) -> None:
    print("\n=== 3. L6-D Contraction Condition (3^(m+1) < 2^(m+v2)) Hit Rate on Odd Seeds ===")
    for m in range(1, max_m + 1):
        hits = 0
        tested = 0
        for x in range(3, 2 * sample_limit + 2, 2):
            tested += 1
            cur = x
            v_sum = 0
            for _ in range(m):
                cur, k = step_odd(cur)
                v_sum += k
            if (3 ** (m + 1)) < (1 << (m + v_sum)):
                hits += 1
        print(f"m={m} | hits={hits:4d}/{tested:4d} ({hits/tested:.4f}) | min v2_sum req > {m * 1.58496:.2f}")

if __name__ == "__main__":
    mod16_corridor_breakdown()
    conditional_corridor_measures(max_L=6)
    energy_condition_frequency(max_m=6, sample_limit=2000)
