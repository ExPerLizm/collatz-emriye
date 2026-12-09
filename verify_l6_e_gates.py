from __future__ import annotations

from fractions import Fraction
import math
from typing import Iterable


def odd_core(n: int) -> int:
    if n < 1:
        raise ValueError("n must be positive")
    while n % 2 == 0:
        n //= 2
    return n


def analyze_orbit(seed: int, max_steps: int = 2000, checkpoints: tuple[int, ...] = (8, 16, 32, 64)) -> dict[str, object]:
    start = odd_core(seed)
    curr = start
    step = 0
    total_v2 = 0
    max_v2_1_streak = 0
    cur_v2_1_streak = 0
    max_entry_gap = 0
    cur_gap = 0

    counts_v2: dict[str, int] = {"v2_1": 0, "v2_23": 0, "v2_ge4": 0}
    mod16_hits = 0
    mod16_total = 0
    delta2_series: list[tuple[int, int, float]] = []
    truncation_profile: list[dict[str, float | int]] = []
    cp_set = set(checkpoints)

    while curr != 1 and step < max_steps:
        r16 = curr % 16
        mod16_total += 1
        if r16 in (1, 9, 13):
            mod16_hits += 1

        step += 1
        nxt_raw = 3 * curr + 1
        v2 = 0
        while nxt_raw % 2 == 0:
            nxt_raw //= 2
            v2 += 1

        total_v2 += v2
        curr = nxt_raw

        if v2 == 1:
            counts_v2["v2_1"] += 1
            cur_v2_1_streak += 1
            if cur_v2_1_streak > max_v2_1_streak:
                max_v2_1_streak = cur_v2_1_streak
            cur_gap += 1
            if cur_gap > max_entry_gap:
                max_entry_gap = cur_gap
        else:
            cur_v2_1_streak = 0
            cur_gap = 0
            if v2 >= 4:
                counts_v2["v2_ge4"] += 1
            else:
                counts_v2["v2_23"] += 1

        # Exact rational V_r vs float threshold step * log2(3)
        delta2_float = float(total_v2) - step * math.log2(3.0)
        delta2_series.append((step, total_v2, delta2_float))

        if step in cp_set:
            mean_at_k = total_v2 / step
            mult_at_k = 3.0 * (2.0 ** (-mean_at_k))
            truncation_profile.append({
                "k_steps": step,
                "mean_v2": round(mean_at_k, 4),
                "delta2": round(delta2_float, 4),
                "mult": round(mult_at_k, 4),
                "vs_rpf_1733_2000": round(mult_at_k - 0.8665, 4),
            })

    mean_v2_exact = Fraction(total_v2, step) if step > 0 else Fraction(0, 1)
    mean_v2_float = float(mean_v2_exact)
    # Empirical contraction multiplier: 3 * 2^(-mean_v2)
    emp_contraction = 3.0 * (2.0 ** (-mean_v2_float)) if step > 0 else 0.0
    rpf_bound = float(Fraction(1733, 2000))  # 0.8665

    min_delta2 = min((d for _, _, d in delta2_series), default=0.0)
    max_delta2 = max((d for _, _, d in delta2_series), default=0.0)
    final_delta2 = delta2_series[-1][2] if delta2_series else 0.0

    ref_ratios = {
        "5/8": float(Fraction(5, 8)),
        "3/5": float(Fraction(3, 5)),
        "7/12": float(Fraction(7, 12)),
        "5/7": float(Fraction(5, 7)),
    }

    return {
        "seed": seed,
        "odd_start": start,
        "reached_one": curr == 1,
        "steps": step,
        "total_v2": total_v2,
        "mean_v2_exact": f"{mean_v2_exact.numerator}/{mean_v2_exact.denominator}",
        "mean_v2_float": round(mean_v2_float, 6),
        "mod16_corridor_ratio": round(mod16_hits / mod16_total, 6) if mod16_total else 0.0,
        "max_v2_1_streak": max_v2_1_streak,
        "max_corridor_return_gap": max_entry_gap,
        "counts_v2": counts_v2,
        "min_delta2": round(min_delta2, 6),
        "max_delta2": round(max_delta2, 6),
        "final_delta2": round(final_delta2, 6),
        "emp_contraction": round(emp_contraction, 6),
        "rpf_bound_1733_2000": rpf_bound,
        "rpf_margin": round(emp_contraction - rpf_bound, 6),
        "l6_e2_ref_ratios": ref_ratios,
        "truncation_profile": truncation_profile,
    }


def run_suite(seeds: Iterable[int]) -> list[dict[str, object]]:
    results: list[dict[str, object]] = []
    for s in seeds:
        res = analyze_orbit(s)
        results.append(res)
        tp_str = ", ".join(
            f"k={item['k_steps']}:m={item['mult']}(d={item['vs_rpf_1733_2000']})"
            for item in res["truncation_profile"]  # type: ignore[index]
        )
        print(
            f"seed={res['odd_start']} steps={res['steps']} mean_v2={res['mean_v2_exact']} "
            f"({res['mean_v2_float']}) mod16_corridor={res['mod16_corridor_ratio']} "
            f"max_v2_1_streak={res['max_v2_1_streak']} delta2_final={res['final_delta2']} "
            f"emp_mult={res['emp_contraction']} vs_rpf={res['rpf_margin']} | {tp_str}"
        )
    return results


if __name__ == "__main__":
    default_seeds = [27, 57, 77, 37, 8159, 739125563391, 703, 937]
    run_suite(default_seeds)
