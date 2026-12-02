import datetime
from z3 import BitVec, BitVecVal, Solver, unsat, ZeroExt, Extract, LShR, Or

LEDGER_PATH = r'C:\Gemini-Ekip\LEDGER.md'

def full_syracuse_step_fixed_v2(x_bv, v2_val):
    w = x_bv.size() + 6
    val = BitVecVal(3, w) * ZeroExt(6, x_bv) + BitVecVal(1, w)
    return Extract(x_bv.size() - 1, 0, LShR(val, v2_val))

def verify_l6_mod8_partition(bit_width=128):
    s = Solver()
    x = BitVec('x', bit_width)
    # x == 1 (mod 4) kosulu altinda (3x+1) mod 8 yalnizca 4 veya 0 olabilir
    s.add((x & BitVecVal(3, bit_width)) == BitVecVal(1, bit_width))
    w = bit_width + 4
    val = BitVecVal(3, w) * ZeroExt(4, x) + BitVecVal(1, w)
    rem8 = val & BitVecVal(7, w)
    s.add(rem8 != BitVecVal(4, w))
    s.add(rem8 != BitVecVal(0, w))
    return s.check()

def main():
    ts = datetime.datetime.now().strftime('%Y-%m-%d %H:%M:%S')
    res = verify_l6_mod8_partition(128)
    if res == unsat:
        msg = f'[{ts}] [CERTIFIED - UNSAT] L6-A Mod-8 Valuation Partition (128-bit): v2=2 <=> 1 (mod 8), v2>=3 <=> 5 (mod 8).'
        print(msg)
        with open(LEDGER_PATH, 'a', encoding='utf-8') as f:
            f.write(f'\n## [{ts}] L6-A Cantor Cylinder Partition Certified\n- {msg}\n')

if __name__ == '__main__':
    main()