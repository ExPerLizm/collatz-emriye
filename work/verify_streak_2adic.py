"""Exhaustive independent check; standard library only. Run from any directory."""

def half(x):
    return (3 * x + 1) // 2


def streak_length(x):
    length = 0
    while x % 4 == 3:
        x = half(x)
        length += 1
    return length


def main():
    bound = 1 << 20
    at_least = {j: set() for j in range(1, 9)}
    exact = {j: set() for j in range(1, 9)}
    counts = {j: [0, 0] for j in range(1, 9)}
    for x in range(1, bound, 2):
        length = streak_length(x)
        y = x
        for j in range(1, 9):
            y = half(y)
            modulus = 1 << (j + 2)
            predicted_ge = (x + 1) % (1 << (j + 1)) == 0
            predicted_eq = x % modulus == (1 << (j + 1)) - 1
            assert (length >= j) == predicted_ge, (x, j, 'at least')
            assert (length == j) == predicted_eq, (x, j, 'exact')
            if length >= j:
                at_least[j].add(x % modulus)
                counts[j][0] += 1
                assert (1 << j) * (y + 1) == 3 ** j * (x + 1)
                assert y == (3 ** j * x + 3 ** j - (1 << j)) // (1 << j)
                assert y + 1 == 3 ** j * (x + 1) // (1 << j)
            if length == j:
                exact[j].add(x % modulus)
                counts[j][1] += 1
    for j in range(1, 9):
        modulus = 1 << (j + 2)
        assert at_least[j] == {(1 << (j + 1)) - 1, modulus - 1}
        assert exact[j] == {(1 << (j + 1)) - 1}
        assert counts[j] == [bound // (1 << (j + 1)), bound // modulus]
        print(f'L={j}: mod {modulus}: >=L {sorted(at_least[j])}; '
              f'exact L {sorted(exact[j])}; counts={counts[j]}')
    print(f'UNSAT (exhaustive bounded): no counterexample among {bound // 2} '
          'odd inputs, L=1..8; all scaled and division identities checked.')


if __name__ == '__main__':
    main()
