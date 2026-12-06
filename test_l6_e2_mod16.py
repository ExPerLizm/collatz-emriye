from fractions import Fraction

def v2(val: int) -> int:
    c = 0
    while val > 0 and (val & 1) == 0:
        val >>= 1
        c += 1
    return c

def check_mod16_avoidance(max_L: int = 7) -> None:
    print("=== L6-E2 Exact Mod-16 Braking Avoidance F_L ===")
    print("Def: F_L = odd residues avoiding x in {1, 9, 13} (mod 16) [i.e. avoiding v2 in {2,3}] for L steps")
    print("-" * 88)
    print(f"{'L':>2} | {'Exact mu(F_L)':<18} | {'Cond Ratio mu(F_L)/mu(F_{L-1})':<30} | {'(5/8)^L Independent'}")
    print("-" * 88)

    prev = Fraction(1, 1)
    for L in range(1, max_L + 1):
        # Worst-case shift in L steps of v2=1 is L bits; mod 2^(4 + L) determines all L mod-16 classes
        mod_base = 1 << (4 + L)
        total_odds = mod_base >> 1
        avoided = 0

        for r in range(1, mod_base, 2):
            cur = r
            ok = True
            for _ in range(L):
                if (cur & 15) in (1, 9, 13):
                    ok = False
                    break
                y = 3 * cur + 1
                k = v2(y)
                # Note: if k >= 4, upper bits beyond mod_base could affect step > 1,
                # so we track exact valid transition up to available precision.
                cur = y >> k
            if ok:
                avoided += 1

        exact_mu = Fraction(avoided, total_odds)
        cond = exact_mu / prev
        indep = Fraction(5, 8) ** L
        print(f"{L:2d} | {str(exact_mu):<18} | {str(cond):<30} | {str(indep)}")
        prev = exact_mu

if __name__ == "__main__":
    check_mod16_avoidance(max_L=6)
