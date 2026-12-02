import os
import datetime
from z3 import (
    BitVec, BitVecVal, Solver, unsat, sat,
    ZeroExt, Extract, LShR
)

LEDGER_PATH = r"C:\Gemini-Ekip\LEDGER.md"
FAIL_LEDGER_PATH = r"C:\Gemini-Ekip\FAIL_LEDGER.md"


def log_result(filename: str, entry: str):
    os.makedirs(os.path.dirname(filename), exist_ok=True)
    with open(filename, "a", encoding="utf-8") as f:
        f.write(entry + "\n")


def syracuse_odd_step(n_bv):
    """Tek sayi icin bir adim T(n) = (3n + 1) / 2."""
    w = n_bv.size() + 4
    res = LShR(BitVecVal(3, w) * ZeroExt(4, n_bv) + BitVecVal(1, w), 1)
    return Extract(n_bv.size() - 1, 0, res)


def verify_mersenne_collapse_to_mod4(bit_width: int = 128, m: int = 17):
    """
    Kilit 1: m adet 1'den olusan bir Mersenne kuyrugu (m >= 2),
    tam (m - 1) adim sonra KESINLIKLE n_{m-1} == 1 (mod 4) formuna ulasir.
    """
    s = Solver()
    n = BitVec("n", bit_width)

    mask_in = BitVecVal((1 << (m + 1)) - 1, bit_width)
    target_in = BitVecVal((1 << m) - 1, bit_width)
    s.add((n & mask_in) == target_in)

    curr = n
    for _ in range(m - 1):
        curr = syracuse_odd_step(curr)

    # Ihlal arayisi: (m-1). adimda curr & 3 != 1 olabilir mi?
    s.add((curr & BitVecVal(3, bit_width)) != BitVecVal(1, bit_width))
    res = s.check()
    return res, s.model() if res == sat else None


def verify_double_island_isolation(bit_width: int = 128, a: int = 5, b: int = 7):
    """
    Kilit 2: Arada tek bir 0 biti (gap=1) bulunan iki Mersenne adaciginda,
    alt adacik (a adet 1) tam (a - 1) adim sonra 1 (mod 4) frenleme noktasina ulasir.
    Ust adacik (b adet 1) aradaki 0 koprusunu asip alt kuyrugu kilitleyemez.
    """
    s = Solver()
    n = BitVec("n", bit_width)

    pattern_width = a + b + 2
    mask = BitVecVal((1 << pattern_width) - 1, bit_width)
    island_1 = (1 << a) - 1
    island_2 = ((1 << b) - 1) << (a + 1)
    target = BitVecVal(island_1 | island_2, bit_width)
    s.add((n & mask) == target)

    curr = n
    for _ in range(a - 1):
        curr = syracuse_odd_step(curr)

    # Ihlal arayisi: (a-1). adimda curr & 3 != 1 olabilir mi?
    s.add((curr & BitVecVal(3, bit_width)) != BitVecVal(1, bit_width))
    res = s.check()
    return res, s.model() if res == sat else None


def verify_v2_reservoir_discharge(bit_width: int = 128, m: int = 12):
    """
    Kilit 3: Kuyruk cokusu tamamlandiginda (curr == 1 mod 4),
    bir sonraki 3*curr + 1 isleminde en az v_2 >= 2 bolunmesi garanti midir?
    """
    s = Solver()
    n = BitVec("n", bit_width)

    mask_in = BitVecVal((1 << (m + 1)) - 1, bit_width)
    target_in = BitVecVal((1 << m) - 1, bit_width)
    s.add((n & mask_in) == target_in)

    curr = n
    for _ in range(m - 1):
        curr = syracuse_odd_step(curr)

    w = bit_width + 4
    val = BitVecVal(3, w) * ZeroExt(4, curr) + BitVecVal(1, w)
    # Ihlal arayisi: 4'e bolunmeme durumu (val & 3 != 0)
    s.add((val & BitVecVal(3, w)) != BitVecVal(0, w))
    res = s.check()
    return res, s.model() if res == sat else None


def main():
    timestamp = datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    print(f"[{timestamp}] Collatz-Emriye v6.6 L5.5 Z3 Sembolik Dogrulama...\n")

    checks = [
        ("L5.5-K1 Tekil Mersenne -> 1 (mod 4) Cokusu (128-bit, m=17)", verify_mersenne_collapse_to_mod4(128, 17)),
        ("L5.5-K2 Cift-Adacikli Blok Tampon Izolasyonu (128-bit, a=5, b=7)", verify_double_island_isolation(128, 5, 7)),
        ("L5.5-K3 v2 Rezervuar Bosalma Garantisi (128-bit, m=12)", verify_v2_reservoir_discharge(128, 12)),
    ]

    passed = True
    lines = [f"\n## [{timestamp}] Z3 Symbolic Proof Certified: Lemma L5.5 (v6.6)"]

    for label, (status, model) in checks:
        if status == unsat:
            out = f"[CERTIFIED - UNSAT] {label}"
            print(out)
            lines.append(f"- {out}")
        else:
            passed = False
            out = f"[FAILED - SAT] {label} | Model: {model}"
            print(out)
            lines.append(f"- {out}")

    if passed:
        log_result(LEDGER_PATH, "\n".join(lines))
        print(f"\nBasarili: L5.5 sembolik kilitleri muhurlendi -> {LEDGER_PATH}")
    else:
        log_result(FAIL_LEDGER_PATH, "\n".join(lines))
        print(f"\nHata: Ihlal tespit edildi -> {FAIL_LEDGER_PATH}")


if __name__ == "__main__":
    main()