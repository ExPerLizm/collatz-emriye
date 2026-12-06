from fractions import Fraction

def v2(val: int) -> int:
    c = 0
    while val > 0 and (val & 1) == 0:
        val >>= 1
        c += 1
    return c

def compare_cylinder_measures(max_L: int = 10) -> None:
    print("=== L6-E2 Exact Cylinder Escape vs (3/8)^L Comparison ===")
    print("Def: Escape event E_L = odd residues staying in v2(3x+1)==1 (x==3 mod 4) for L steps")
    print("-" * 92)
    print(f"{'L':>2} | {'Exact mu(E_L)':<18} | {'Cond Ratio mu(E_L)/mu(E_{L-1})':<30} | {'(3/8)^L Model':<18} | {'Diff (Exact - Model)'}")
    print("-" * 92)

    prev_exact = Fraction(1, 1)
    for L in range(1, max_L + 1):
        # L steps of x -> (3x+1)/2 divides by 2^L, so mod 2^(L+2) determines parity & mod-4 at step L
        mod_base = 1 << (L + 2)
        total_odds = mod_base >> 1
        escaping_odds = 0

        for r in range(1, mod_base, 2):
            cur = r
            escaped_all = True
            for _ in range(L):
                if (cur & 3) != 3:
                    escaped_all = False
                    break
                cur = (3 * cur + 1) >> 1
            if escaped_all:
                escaping_odds += 1

        exact_mu = Fraction(escaping_odds, total_odds)
        cond_ratio = exact_mu / prev_exact
        model_mu = Fraction(3, 8) ** L
        diff = float(exact_mu - model_mu)

        print(
            f"{L:2d} | {str(exact_mu):<18} | {str(cond_ratio):<30} | "
            f"{str(model_mu):<18} | {diff:+.6e}"
        )
        prev_exact = exact_mu

if __name__ == "__main__":
    compare_cylinder_measures(max_L=10)
