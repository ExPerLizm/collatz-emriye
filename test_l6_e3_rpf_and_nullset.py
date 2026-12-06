from fractions import Fraction
import math

def v2(val: int) -> int:
    c = 0
    while val > 0 and (val & 1) == 0:
        val >>= 1
        c += 1
    return c

def step_odd_collatz(x: int) -> tuple[int, int]:
    y = 3 * x + 1
    k = v2(y)
    return (y >> k), k

def test_null_set_families() -> None:
    print("=== L6-E3 Structured Zero-Measure Candidate Families ===")
    families = {
        "Mersenne (2^a - 1)": [(1 << a) - 1 for a in range(5, 22, 2)],
        "Fermat-like (2^a + 1)": [(1 << a) + 1 for a in range(4, 22, 2)],
        "2-adic dense (2^a - 3)": [(1 << a) - 3 for a in range(5, 22, 2)],
    }
    for name, seeds in families.items():
        max_steps = 0
        worst_seed = 0
        worst_peak_ratio = 0.0
        for s in seeds:
            cur = s
            steps = 0
            peak = s
            while cur != 1 and steps < 2000:
                cur, _ = step_odd_collatz(cur)
                steps += 1
                if cur > peak:
                    peak = cur
            ratio = peak / s
            if steps > max_steps:
                max_steps = steps
                worst_seed = s
            if ratio > worst_peak_ratio:
                worst_peak_ratio = ratio
        print(
            f"{name:<24} | count={len(seeds):2d} | max_odd_steps={max_steps:3d} "
            f"(at seed={worst_seed}) | max_peak/seed={worst_peak_ratio:.2f}"
        )

def test_rpf_finite_state_transition(depths=(6, 8, 10, 12)) -> None:
    print("\n=== L6-E3 Finite-Depth Odd-Residue Markov/RPF Transition Diagnostics ===")
    r_ess_bound = Fraction(1733, 2000)  # 0.8665
    print(f"Target stated r_ess upper bound: {r_ess_bound} = {float(r_ess_bound):.6f}")

    for k in depths:
        mod_base = 1 << k
        # Odd residues indexed 0 .. 2^(k-1)-1 representing odd = 2*i + 1
        n_states = 1 << (k - 1)
        # Uniform cylinder distribution vector v
        v = [1.0 / n_states] * n_states

        # Build exact sparse transitions on mod 2^k via 2-adic cylinder lifting (precision 2^(k+8))
        lift_bits = 8
        lift_mod = 1 << (k + lift_bits)
        per_state_samples = 1 << lift_bits
        adj = [[] for _ in range(n_states)]

        for i in range(n_states):
            base_odd = 2 * i + 1
            counts = {}
            for hi in range(per_state_samples):
                x = base_odd + (hi << k)
                nxt, _ = step_odd_collatz(x)
                j = ((nxt & (mod_base - 1)) - 1) >> 1
                counts[j] = counts.get(j, 0) + 1
            for j, cnt in counts.items():
                adj[i].append((j, cnt / per_state_samples))

        # Power iteration on centered subspace (orthogonal to uniform stationary vector)
        u = [math.cos(2.0 * math.pi * (i + 1) / n_states) for i in range(n_states)]
        mean_u = sum(u) / n_states
        u = [val - mean_u for val in u]
        norm_u = math.sqrt(sum(val * val for val in u))
        u = [val / norm_u for val in u]

        est_lambda2 = 0.0
        for _ in range(40):
            nxt_u = [0.0] * n_states
            for i in range(n_states):
                ui = u[i]
                for j, w in adj[i]:
                    nxt_u[j] += ui * w
            mean_nxt = sum(nxt_u) / n_states
            nxt_u = [val - mean_nxt for val in nxt_u]
            norm_nxt = math.sqrt(sum(val * val for val in nxt_u))
            if norm_nxt == 0:
                est_lambda2 = 0.0
                break
            est_lambda2 = norm_nxt
            u = [val / norm_nxt for val in nxt_u]

        margin = float(r_ess_bound) - est_lambda2
        print(
            f"depth k={k:2d} (states={n_states:4d}) | est |lambda_2|={est_lambda2:.6f} | "
            f"margin to 0.8665 = {margin:+.6f}"
        )

if __name__ == "__main__":
    test_null_set_families()
    test_rpf_finite_state_transition()
