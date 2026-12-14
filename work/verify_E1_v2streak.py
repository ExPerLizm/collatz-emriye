"""Exact-integer checks supporting E1_v2streak_analysis.md; no dependencies."""
from collections import Counter


def valuation(n):
    assert n > 0
    return (n & -n).bit_length() - 1


def streak(x):
    length = 0
    while valuation(3 * x + 1) == 1:
        x = (3 * x + 1) // 2
        length += 1
    return length, x


def main():
    limit = 1 << 20
    counts = Counter()
    checks = 0
    for x in range(1, limit, 2):
        length, end = streak(x)
        assert length == valuation(x + 1) - 1
        assert end == 3**length * ((x + 1) >> length) - 1
        counts[length] += 1
        for length_test in range(1, 21):
            modulus = 1 << (length_test + 1)
            assert (length >= length_test) == (x % modulus == modulus - 1)
            checks += 1
        v = valuation(3 * end + 1)
        q = (x + 1) >> (length + 1)
        assert q % 2 == 1
        assert v == 1 + valuation(3**(length + 1) * q - 1)
        out = (3 * end + 1) >> v
        assert out * (1 << (length + v)) == 3**(length + 1) * (x + 1) - (1 << (length + 1))
    print(f'PASS: {limit // 2} odd seeds below 2^20; {checks} cylinder equivalences (L=1..20).')
    print('PASS: exact streak lengths, endpoints, exit valuations and affine blocks for every seed.')
    for length in range(1, 7):
        count = sum(c for j, c in counts.items() if j >= length)
        assert count == 1 << (19 - length)
        print(f'L={length}: residue={2**(length+1)-1} mod {2**(length+1)}, count={count}, odd-relative measure=1/{2**length}')
    print(f'Maximum streak length: {max(counts)} (seed {limit - 1}).')
    for length in (1, 2, 6, 20, 100):
        for v in (2, 3, 4, 9):
            modulus = 1 << v
            q = (pow(3**(length+1), -1, modulus) * (1 + (1 << (v-1)))) % modulus
            x = (1 << (length+1)) * q - 1
            observed, end = streak(x)
            assert observed == length and valuation(3 * end + 1) == v
    print('PASS: 20 prescribed (exact streak length, exit valuation) constructions, including L=100, v=2.')
    for k in range(2, 9):
        root = (-pow(3, -1, 1 << k)) % (1 << k)
        for x in range(1, 1 << (k + 3), 2):
            v = valuation(3*x + 1)
            assert (v >= k) == (x % (1 << k) == root)
            if v < k:
                residue = ((1 << v) - 1) * pow(3, -1, 1 << (v+1)) % (1 << (v+1))
                assert x % (1 << (v+1)) == residue
    print('PASS: valuation-residue partition checks k=2..8.')


if __name__ == '__main__':
    main()
