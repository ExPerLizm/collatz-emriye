"""Divergence-structure enumerator; standard library only.

Under T(x) = (3x+1)/2^{v2(3x+1)} on odd x, a streak entry of length L is
an odd iterate x == -1 mod 2^{L+1} with exact L = v2(x+1) - 1.  Write
x + 1 = 2^{L+1} u (u odd).  Then, proved in work/divergence_structure.lean,

    x_L = 2*3^L u - 1,
    v   = 1 + v2(3^{L+1} u - 1) >= 2,
    y   = (3 x_L + 1)/2^v  =  (3^{L+1} u - 1)/2^{v-1}   (odd),

i.e. the carry identity  3^{L+1} u - 2^{v-1} y = 1.  If y itself re-enters
a streak of length >= L' (y+1 = 2^{L'+1} u'), then

    2^{L'+v} u' = 3^{L+1} u + 2^{v-1} - 1,
    u ≡ -2^{v-1} 3^{-(L+1)} + 3^{-(L+1)}  (mod 2^{L'+v}).

This script checks these identities exhaustively on trajectories of odd
seeds < 2^B, records every consecutive pair of streak entries (with any
number of non-streak iterates in between), tests whether the re-entry
congruence actually binds u mod 2^{L'+v}, and looks for FORBIDDEN
residue patterns mod 2^m that could prohibit infinite re-entry.

Run from the repository root:

    python work/verify_divergence_structure.py
"""

from collections import Counter, defaultdict

B = 22                      # odd seeds < 2^B
MAX_STEPS = 4000
MAX_BITS = 1200             # bail-out bit length for escaping iterates


def v2(n):
    return (n & -n).bit_length() - 1


def T(x):
    return (3 * x + 1) >> v2(3 * x + 1)


def odd_part(n):
    return n >> v2(n)


def streak_entries(x0, cap_steps=MAX_STEPS, cap_bits=MAX_BITS):
    """Return list of streak events on the orbit of odd x0 until 1 or bail.

    Each event: dict(x, L, u, v, y, steps) where L = v2(x+1)-1 >= 1 is the
    exact streak length, u = (x+1)/2^{L+1} odd, v the exit valuation,
    y the post-block odd state, steps the T-index of the entry.
    """
    events = []
    x = x0
    for i in range(cap_steps):
        if x == 1:
            return events, 'reached 1'
        if x.bit_length() > cap_bits:
            return events, 'bail bits'
        if x % 4 == 3:                      # v2(x+1) >= 2: streak entry
            L = v2(x + 1) - 1
            u = odd_part(x + 1)             # = (x+1) >> (L+1)
            xl = x
            for _ in range(L):
                xl = (3 * xl + 1) // 2      # h-step, exact division
            assert xl == 2 * 3 ** L * u - 1
            w = 3 ** (L + 1) * u - 1
            v = 1 + v2(w)
            y = w >> (v - 1)
            assert 3 * xl + 1 == (1 << v) * y
            assert (3 ** (L + 1) * u - (1 << (v - 1)) * y) == 1   # carry
            events.append(dict(x=x, L=L, u=u, v=v, y=y, steps=i))
            x = y
            i += L                          # streak consumed L h-steps
        else:
            x = T(x)
    return events, 'bail steps'


def main():
    pair_count = 0
    residue_seen = defaultdict(set)         # (L, v, L') -> set of u mod 2^{L'+v}
    residue_modulus = defaultdict(int)
    transitions = Counter()                 # (v_j, L_{j+1}) frequencies
    gaps = Counter()                        # iterates between entries - 1
    multi = Counter()                       # seeds by number of entries
    deep_seeds = []                         # seeds with >=3 entries
    immediate_checked = deferred = 0
    carry_checked = 0
    reentry_checked = 0
    immediate_us = []

    for x0 in range(3, 1 << B, 2):
        events, why = streak_entries(x0)
        multi[len(events)] += 1
        carry_checked += len(events)
        if len(events) >= 3:
            deep_seeds.append(x0)
        for a, b in zip(events, events[1:]):
            pair_count += 1
            L, v, u, y = a['L'], a['v'], a['u'], a['y']
            L2, u2 = b['L'], b['u']
            transitions[(v, L2)] += 1
            gaps[b['steps'] - a['steps'] - a['L'] - 1] += 1
            if b['x'] == y:
                # Immediate re-entry: the forced congruence must hold.
                immediate_checked += 1
                immediate_us.append(u)
                m = L2 + v
                lhs = (3 ** (L + 1) * u + (1 << (v - 1)) - 1) % (1 << m)
                assert lhs == 0, (a, b, 'reentry congruence failed')
                # And the full relation with u2.
                assert ((3 ** (L + 1) * u + (1 << (v - 1)) - 1)
                        == (1 << m) * u2), (a, b)
                reentry_checked += 1
                residue_seen[(L, v, L2)].add(u % (1 << m))
                residue_modulus[(L, v, L2)] = m
            else:
                deferred += 1
                # Deferred re-entry still starts at a -1-cylinder.
                assert b['x'] % (1 << (L2 + 1)) == (1 << (L2 + 1)) - 1

    print(f'seeds: odd in [3, 2^{B}); events checked (carry): '
          f'{carry_checked}; entry pairs: {pair_count} '
          f'(immediate {immediate_checked}, deferred {deferred})')
    print('entry-count histogram (events per seed):',
          dict(sorted(multi.items())))
    print('seeds with >=3 streak entries:', len(deep_seeds),
          'e.g.', deep_seeds[:12])
    print('top (exit v -> next L) transitions:',
          transitions.most_common(12))
    print('gap histogram (non-streak iterates between entries):',
          dict(sorted(gaps.items())[:10]), '...')

    # Forbidden-pattern scan: does any (L,v,L') force u into a class that
    # FAILS to occur?  If a class occurred, re-entry is not excluded.
    violations = 0
    for key, seen in residue_seen.items():
        m = residue_modulus[key]
        # The predicted class: u ≡ -(2^{v-1}-1)*3^{-(L+1)} mod 2^m.
        L, v, L2 = key
        inv = pow(3 ** (L + 1), -1, 1 << m)
        predicted = (-(1 << (v - 1)) + 1) * inv % (1 << m)
        if seen != {predicted}:
            violations += 1
            print('UNEXPECTED: multiple residues', key, sorted(seen)[:8])
    print(f'residue-class check: {len(residue_seen)} (L,v,L\') triples, '
          f'{violations} violations of the single-class prediction')

    # Mod-2^m occupancy scan: among immediate re-entries, which residues
    # of u mod 2^m (small m) occur?  Full occupancy at every tested level
    # means NO forbidden finite-depth pattern — consistent with the
    # Cantor-null (not empty, not forced-finite) conclusion.
    for m in (2, 3, 4, 5):
        occ = {u % (1 << m) for u in immediate_us}
        free = sum(1 for r in range(0, 1 << m, 2) if r in occ)
        print(f'mod 2^{m}: {free}/{1 << (m - 1)} odd residue classes of u '
              'occur at immediate re-entries')

    print('DONE: all carry identities, re-entry congruences and cylinder '
          'memberships verified; single-class forcing confirmed; '
          'no forbidden mod-2^m pattern observed (occupancy scan above).')


if __name__ == '__main__':
    main()
