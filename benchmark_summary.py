import os
import platform
import shutil
import sys
import time
import tracemalloc

from l6_b_remodel import mod16_corridor_breakdown, conditional_corridor_measures, energy_condition_frequency, step_odd
from test_l6_d_nullset_energy import analyze_family_energy


def env_report() -> None:
    print("=== 1. Environment & Tooling Metadata ===")
    print(f"Python        : {sys.version.split()[0]} ({platform.python_implementation()})")
    print(f"OS / Platform : {platform.system()} {platform.release()} ({platform.machine()})")
    print(f"CPU Count     : {os.cpu_count()}")
    for tool in ("lean", "z3", "git"):
        path = shutil.which(tool)
        print(f"Tool '{tool:<5}': {path if path else 'NOT FOUND in PATH'}")


def run_timed(label: str, fn) -> dict:
    tracemalloc.start()
    t0 = time.perf_counter()
    fn()
    elapsed = time.perf_counter() - t0
    _, peak_mem = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    return {
        "label": label,
        "elapsed_s": elapsed,
        "peak_kb": peak_mem / 1024.0,
    }


def scan_peak_and_throughput(max_odd_seed: int = 20000) -> dict:
    tracemalloc.start()
    t0 = time.perf_counter()
    max_val = 0
    max_bits = 0
    total_odd_steps = 0
    seed_count = 0

    for x in range(3, 2 * max_odd_seed + 2, 2):
        seed_count += 1
        cur = x
        while cur > 1:
            if cur > max_val:
                max_val = cur
                max_bits = cur.bit_length()
            cur, _ = step_odd(cur)
            total_odd_steps += 1

    elapsed = time.perf_counter() - t0
    _, peak_mem = tracemalloc.get_traced_memory()
    tracemalloc.stop()

    return {
        "seeds": seed_count,
        "odd_steps": total_odd_steps,
        "elapsed_s": elapsed,
        "seeds_per_s": seed_count / elapsed if elapsed > 0 else 0.0,
        "steps_per_s": total_odd_steps / elapsed if elapsed > 0 else 0.0,
        "max_val": max_val,
        "max_bits": max_bits,
        "peak_kb": peak_mem / 1024.0,
    }


def main() -> None:
    env_report()

    print("\n=== 2. Module Execution & Traced Memory ===")
    m1 = run_timed("l6_b_remodel (L<=6, N=2000)", lambda: (
        mod16_corridor_breakdown(),
        conditional_corridor_measures(max_L=6),
        energy_condition_frequency(max_m=6, sample_limit=2000),
    ))
    m2 = run_timed("test_l6_d_nullset_energy (3 families)", lambda: (
        analyze_family_energy("2^a - 1", [(1 << a) - 1 for a in range(5, 22, 2)], max_m=150),
        analyze_family_energy("2^a + 1", [(1 << a) + 1 for a in range(4, 22, 2)], max_m=150),
        analyze_family_energy("2^a - 3", [(1 << a) - 3 for a in range(5, 22, 2)], max_m=150),
    ))

    for item in (m1, m2):
        print(f"{item['label']:<42} | elapsed={item['elapsed_s']:.4f}s | traced_peak={item['peak_kb']:.1f} KB")

    print("\n=== 3. Throughput & Peak Value Benchmark (Odd Seeds 3..40001) ===")
    b = scan_peak_and_throughput(max_odd_seed=20000)
    print(f"Odd Seeds Tested : {b['seeds']}")
    print(f"Total Odd Steps  : {b['odd_steps']}")
    print(f"Elapsed Time     : {b['elapsed_s']:.4f}s")
    print(f"Throughput       : {b['seeds_per_s']:.1f} seeds/s | {b['steps_per_s']:.1f} odd_steps/s")
    print(f"Integer Width    : Python arbitrary-precision int (max observed value = {b['max_val']}, {b['max_bits']} bits)")
    print(f"Traced Peak Mem  : {b['peak_kb']:.1f} KB (single-threaded)")


if __name__ == "__main__":
    main()
