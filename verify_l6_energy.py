import datetime
import math
from z3 import BitVec, BitVecVal, Solver, unsat, ZeroExt, Extract, LShR, UGT, UGE

LEDGER_PATH = r'C:\Gemini-Ekip\LEDGER.md'

def min_required_v2(m: int) -> int:
    return math.floor(m * math.log2(1.5) + math.log2(3)) + 1

def verify_block_contraction_z3(m: int = 5, bit_width: int = 128):
    '''
    m adimlik Mersenne tirmanis blogu (n == 2^m - 1 mod 2^(m+1)) ardindan
    v2_req kadar bosalma gerceklestiginde, cikis degerinin baslangic n degerinden
    KESIN OLARAK KUCUK (out < n) oldugunu 128-bit sembolik olarak dogrular.
    '''
    v2_req = min_required_v2(m)
    s = Solver()
    n = BitVec('n', bit_width)
    # Ust bitlerde tasma payi birak ve m uzunlugunda Mersenne kuyrugu tanimla
    s.add(UGT(n, BitVecVal(0, bit_width)))
    s.add((n >> (bit_width - 2 * m - 8)) == BitVecVal(0, bit_width))
    mask = BitVecVal((1 << (m + 1)) - 1, bit_width)
    target = BitVecVal((1 << m) - 1, bit_width)
    s.add((n & mask) == target)

    w = bit_width + 2 * m + 8
    curr = ZeroExt(2 * m + 8, n)
    # m adim tirmanis: (3x + 1) / 2
    for _ in range(m):
        curr = LShR(BitVecVal(3, w) * curr + BitVecVal(1, w), 1)

    # m. adimda v2_req kadar bosalma: (3x + 1) / 2^v2_req
    final_val = LShR(BitVecVal(3, w) * curr + BitVecVal(1, w), v2_req)
    out_bv = Extract(bit_width - 1, 0, final_val)

    # Ihlal arayisi: out_bv >= n olabilir mi?
    s.add(UGE(out_bv, n))
    return s.check(), v2_req

def main():
    ts = datetime.datetime.now().strftime('%Y-%m-%d %H:%M:%S')
    print(f'[{ts}] Collatz-Emriye L6-D Blok Enerji Dengesi Dogrulamasi...\n')
    lines = [f'\n## [{ts}] L6-D Climb-Discharge Block Energy Certified (v6.8)']
    for m in [1, 2, 3, 5, 12]:
        res, v2_req = verify_block_contraction_z3(m, 128)
        if res == unsat:
            msg = f'[CERTIFIED - UNSAT] Tirmanis m={m:2d} -> Esik v2>={v2_req:2d} bosalmasi ile 128-bit kesin daralma (out < n).'
            print(msg)
            lines.append(f'- {msg}')
        else:
            print(f'[FAILED] m={m}')
            return
    with open(LEDGER_PATH, 'a', encoding='utf-8') as f:
        f.write('\n'.join(lines) + '\n')
    print(f'\nSonuclar {LEDGER_PATH} dosyasina muhurlendi.')

if __name__ == '__main__':
    main()