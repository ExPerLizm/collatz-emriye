from __future__ import annotations

from fractions import Fraction
import math
from typing import Iterable

ALPOEGE_BRIDGE_META: dict[str, object] = {
    "exotic_four_sphere_repo": "https://github.com/manolesc/ExoticFourSphere",
    "zilber_pink_heights_files": 42,
    "mode": "zero-float-to-l6-gate-bridge",
    "rpf_essential_radius_cap": "1733/2000 (0.8665)",
}


def odd_core(n: int) -> int:
    if n < 1:
        raise ValueError("n must be positive")
    while n % 2 == 0:
        n //= 2
    return n


def analyze_orbit(
    seed: int,
    max_steps: int = 4000,
    checkpoints: tuple[int, ...] = (8, 16, 24, 32, 48, 64, 128, 256, 512),
) -> dict[str, object]:
    start = odd_core(seed)
    curr = start
    step = 0
    total_v2 = 0
    max_v2_1_streak = 0
    cur_v2_1_streak = 0
    streaks_ge2 = 0
    streaks_ge3 = 0
    streaks_ge5 = 0

    break_all: dict[str, int] = {"v2_23": 0, "v2_ge4": 0, "mod16_hit": 0}
    break_ge3: dict[str, int] = {"v2_23": 0, "v2_ge4": 0, "mod16_hit": 0}
    corridor_visits_mod4_eq1 = 0
    corridor_v2_sum = 0
    pre_corridor_streak_sum = 0
    max_entry_gap = 0
    cur_gap = 0

    counts_v2: dict[str, int] = {"v2_1": 0, "v2_23": 0, "v2_ge4": 0}
    mod16_hits = 0
    mod16_total = 0
    delta2_series: list[tuple[int, int, float]] = []
    truncation_profile: list[dict[str, float | int]] = []
    cp_set = set(checkpoints)

    while curr != 1 and step < max_steps:
        in_mod4_corridor = (curr % 4) == 1 and curr > 1
        r16 = curr % 16
        in_corridor_r16 = r16 in (1, 9, 13)
        mod16_total += 1
        if in_corridor_r16:
            mod16_hits += 1

        step += 1
        nxt_raw = 3 * curr + 1
        v2 = 0
        while nxt_raw % 2 == 0:
            nxt_raw //= 2
            v2 += 1

        if in_mod4_corridor:
            corridor_visits_mod4_eq1 += 1
            corridor_v2_sum += v2
            pre_corridor_streak_sum += cur_v2_1_streak

        if v2 == 1:
            counts_v2["v2_1"] += 1
            cur_v2_1_streak += 1
            if cur_v2_1_streak > max_v2_1_streak:
                max_v2_1_streak = cur_v2_1_streak
            if cur_v2_1_streak >= 2:
                streaks_ge2 += 1
            if cur_v2_1_streak >= 3:
                streaks_ge3 += 1
            if cur_v2_1_streak >= 5:
                streaks_ge5 += 1
            cur_gap += 1
            if cur_gap > max_entry_gap:
                max_entry_gap = cur_gap
        else:
            if cur_v2_1_streak > 0:
                if v2 >= 4:
                    break_all["v2_ge4"] += 1
                else:
                    break_all["v2_23"] += 1
                if in_corridor_r16:
                    break_all["mod16_hit"] += 1

                if cur_v2_1_streak >= 3:
                    if v2 >= 4:
                        break_ge3["v2_ge4"] += 1
                    else:
                        break_ge3["v2_23"] += 1
                    if in_corridor_r16:
                        break_ge3["mod16_hit"] += 1

            cur_v2_1_streak = 0
            cur_gap = 0
            if v2 >= 4:
                counts_v2["v2_ge4"] += 1
            else:
                counts_v2["v2_23"] += 1

        total_v2 += v2
        curr = nxt_raw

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
    emp_contraction = 3.0 * (2.0 ** (-mean_v2_float)) if step > 0 else 0.0
    rpf_bound = float(Fraction(1733, 2000))  # 0.8665

    final_delta2 = delta2_series[-1][2] if delta2_series else 0.0
    mean_corridor_v2 = (
        round(corridor_v2_sum / corridor_visits_mod4_eq1, 4)
        if corridor_visits_mod4_eq1 > 0
        else 0.0
    )

    return {
        "seed": seed,
        "odd_start": start,
        "reached_one": curr == 1,
        "steps": step,
        "total_v2": total_v2,
        "mean_v2_exact": f"{mean_v2_exact.numerator}/{mean_v2_exact.denominator}",
        "mean_v2_float": round(mean_v2_float, 6),
        "mod16_corridor_ratio": round(mod16_hits / mod16_total, 6) if mod16_total else 0.0,
        "corridor_mod4_eq1": {
            "visits": corridor_visits_mod4_eq1,
            "v2_sum": corridor_v2_sum,
            "mean_v2": mean_corridor_v2,
            "pre_streak_sum": pre_corridor_streak_sum,
        },
        "max_v2_1_streak": max_v2_1_streak,
        "streaks_v2_1": {"ge2": streaks_ge2, "ge3": streaks_ge3, "ge5": streaks_ge5},
        "break_all": break_all,
        "break_ge3": break_ge3,
        "max_corridor_return_gap": max_entry_gap,
        "counts_v2": counts_v2,
        "final_delta2": round(final_delta2, 6),
        "emp_contraction": round(emp_contraction, 6),
        "rpf_bound_1733_2000": rpf_bound,
        "rpf_margin": round(emp_contraction - rpf_bound, 6),
        "alpoege_bridge": ALPOEGE_BRIDGE_META,
        "truncation_profile": truncation_profile,
    }


def run_suite(seeds: Iterable[int]) -> list[dict[str, object]]:
    print(
        f"[Bridge] ExoticFourSphere + ZilberPinkHeights "
        f"({ALPOEGE_BRIDGE_META['zilber_pink_heights_files']} files) -> "
        f"RPF cap {ALPOEGE_BRIDGE_META['rpf_essential_radius_cap']}"
    )
    results: list[dict[str, object]] = []
    for s in seeds:
        res = analyze_orbit(s)
        results.append(res)
        st = res["streaks_v2_1"]  # type: ignore[index]
        ba = res["break_all"]  # type: ignore[index]
        b3 = res["break_ge3"]  # type: ignore[index]
        c1 = res["corridor_mod4_eq1"]  # type: ignore[index]
        tp_str = ", ".join(
            f"k={item['k_steps']}:m={item['mult']}(d={item['vs_rpf_1733_2000']})"
            for item in res["truncation_profile"]  # type: ignore[index]
        )
        print(
            f"seed={res['odd_start']} steps={res['steps']} mean_v2={res['mean_v2_exact']} "
            f"({res['mean_v2_float']}) mod4_eq1=[n:{c1['visits']},v2:{c1['v2_sum']},avg:{c1['mean_v2']},pre_s:{c1['pre_streak_sum']}] "
            f"max_v2_1_streak={res['max_v2_1_streak']} (ge2={st['ge2']},ge3={st['ge3']},ge5={st['ge5']}) "
            f"break_all=[23:{ba['v2_23']},ge4:{ba['v2_ge4']},m16:{ba['mod16_hit']}] "
            f"break_ge3=[23:{b3['v2_23']},ge4:{b3['v2_ge4']},m16:{b3['mod16_hit']}] "
            f"delta2_final={res['final_delta2']} emp_mult={res['emp_contraction']} vs_rpf={res['rpf_margin']} | {tp_str}"
        )
    return results


def run_family_audit(exponents: Iterable[int] = (5, 8, 12, 16, 20, 24)) -> list[dict[str, object]]:
    print("\n[L6-E3 Null-Family Boundary Audit: 2^a - 1, 2^a + 1, 2^a - 3]")
    family_results: list[dict[str, object]] = []
    for a in exponents:
        candidates = [
            (f"2^{a}-1", (1 << a) - 1),
            (f"2^{a}+1", (1 << a) + 1),
            (f"2^{a}-3", (1 << a) - 3),
        ]
        for label, val in candidates:
            res = analyze_orbit(val)
            res["family_label"] = label
            family_results.append(res)
            b3 = res["break_ge3"]  # type: ignore[index]
            c1 = res["corridor_mod4_eq1"]  # type: ignore[index]
            print(
                f"family={label} seed={res['odd_start']} reached_1={res['reached_one']} "
                f"steps={res['steps']} mean_v2={res['mean_v2_float']} "
                f"mod4_eq1=[n:{c1['visits']},avg:{c1['mean_v2']}] "
                f"max_streak={res['max_v2_1_streak']} break_ge3=[23:{b3['v2_23']},ge4:{b3['v2_ge4']}] "
                f"emp_mult={res['emp_contraction']} vs_rpf={res['rpf_margin']}"
            )
    return family_results


if __name__ == "__main__":
    default_seeds = [27, 57, 77, 37, 8159, 739125563391, 703, 937]
    run_suite(default_seeds)
    run_family_audit()
