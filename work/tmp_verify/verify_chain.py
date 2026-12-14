"""Empirically validate orbit-derived block-chain identities for odd Collatz orbits.

For odd x:
  L = v2(x+1)-1  (maximal streak of half-map iterations keeping odd x's successor odd)
  climb = half^L(x), half(x)=(3x+1)//2
  N = 3*climb+1, v = v2(N), y = N//2^v (next odd state)
  block = (L, v, u=oddPart(x+1)), a = L+1

Checks:
 1. y odd; re-entry: 2^(L'+v)*u' = 3^(L+1)*u + 2^(v-1) - 1
 2. Iterated: 2^(C_j)*u_j = 3^(A_j)*u_0 + B_j, with
    C_j=sum(v_i-1+a_{i+1}), A_j=sum a_i, B_{j+1}=3^{a_j} B_j + 2^{C_j}(2^{v_j-1}-1)
    (0-based blocks; C_0 = v_0-1+a_1? -- see note below)
 3. v2(3^(A_{j+1})*u_0 + B_{j+1}) == C_{j+1} exactly
 4. v_j vs L_j+2 distribution (T6 dichotomy).
"""
import random, sys
from collections import Counter

MAXJ = 50

def v2(n):
    c = 0
    while n % 2 == 0:
        n //= 2
        c += 1
    return c

def odd_part(n):
    return n >> v2(n)

def block(x):
    """Return (L, v, u, y) for odd x."""
    u = odd_part(x + 1)
    L = v2(x + 1) - 1
    c = x
    for _ in range(L):
        c = (3 * c + 1) // 2
    assert c % 2 == 1, (x, L, c)
    N = 3 * c + 1
    v = v2(N)
    y = N >> v
    assert y % 2 == 1
    return L, v, u, y

def orbit_blocks(x0, maxj=MAXJ):
    """Yield blocks until y==1 or maxj blocks."""
    x = x0
    blocks = []
    for _ in range(maxj):
        if x == 1:
            break
        L, v, u, y = block(x)
        blocks.append((L, v, u, x, y))
        x = y
    return blocks

def check_seed(x0):
    """Return list of violation strings."""
    viol = []
    blks = orbit_blocks(x0)
    # Check 1: re-entry identity per consecutive block pair
    for i in range(len(blks) - 1):
        L, v, u, _, _ = blks[i]
        L2, v2n, u2, _, _ = blks[i + 1]
        lhs = (1 << (L2 + v)) * u2
        rhs = (3 ** (L + 1)) * u + (1 << (v - 1)) - 1
        if lhs != rhs:
            viol.append(f"reentry x0={x0} i={i}: {lhs} != {rhs}")
    # Check 2 & 3: iterated identity
    # a_j = L_j+1. C_j = sum_{i<j}(v_i-1) + sum_{i<=j?}...
    # Per spec: C_j = sum(v_i-1+a_{i+1}) over i<j? Implement literally:
    # We need x_j = y_{j-1}, and u_j = oddPart(x_j+1). x_j = N_{j-1}/2^{v_{j-1}}.
    # Inductive claim: x_j + 1 = (3^{A_j} u_0 + B_j) / 2^{C_j} with
    # A_j = sum_{i<j} a_i, C_j = sum_{i<j}(v_i-1+a_{i+1})?? -- spec ambiguous;
    # verify both u_j equality and x_j reconstruction.
    A = 0; C = 0; B = 0
    # For block j=0: x_0+1 = u_0 * 2^{L_0+1} (since L = v2(x+1)-1 -> x+1 = u*2^{L+1})
    for j, (L, v, u, x, y) in enumerate(blks):
        # current state should satisfy: x+1 == (3^A u0 + B)/2^C, i.e.
        # u == (3^A u0 + B)/2^C / ... careful: x+1 = u*2^{L+1}
        if j == 0:
            u0 = u
            A = L + 1  # a_0
            C = L + 1  # 2^{C_0} u_0 = ... base: x0+1 = u0*2^{a0}
            # spec identity: 2^{C_j} u_j = 3^{A_j} u_0 + B_j
            # base j=0: 2^{C_0} u_0 = u_0 + 0? Let's test literal: A_0=0,B_0=0,C_0=0 -> u_0=u_0 OK trivially.
            pass
        # Recompute cleanly below instead.
    # Clean implementation of spec recurrences:
    # A_j = sum_{i<j} a_i, B_{j+1}=3^{a_j}B_j + 2^{C_j}(2^{v_j-1}-1),
    # C_j = sum_{i<j}(v_i-1+a_{i+1}) requires a_{i+1} => C_j defined for j>=1?
    # We'll implement: state invariant after j blocks:
    #   2^{C_j} * (x_j + 1 related) ... Instead verify numeric identity per spec text:
    # For each j>=1: 2^{C_j} * u_j == 3^{A_j} * u_0 + B_j
    # with A_j=sum_{i<j} a_i, B recurrence, and C_j = sum_{i<j}(v_i - 1 + a_{i+1})
    # where a_{i+1}=L_{i+1}+1 for i+1 < len; for the last term use current L.
    n = len(blks)
    u0 = blks[0][2] if blks else None
    if u0 is None:
        return viol
    A = 0; B = 0; C = 0
    # j=0: identity 2^0 u0 = u0 + 0 trivially; set initial then iterate
    # We'll check identity at each j>=1 using sums over blocks 0..j-1.
    for j in range(1, n):
        # recompute sums over i<j
        Aj = sum(L + 1 for (L, v, u, x, y) in blks[:j])
        Cj = 0
        for i in range(j):
            Li, vi, _, _, _ = blks[i]
            ai1 = (blks[i + 1][0] + 1) if i + 1 < n else (blks[i][0] + 1)
            Cj += (vi - 1) + ai1
        Bj = 0
        # B_{k+1} = 3^{a_k} B_k + 2^{C_k}(2^{v_k-1}-1); need C_k for k<j
        # Recompute sequentially
        Bj = 0
        Ck = 0  # C_0 = ? spec: C_j=sum_{i<j}(v_i-1+a_{i+1}); C_0=0
        for k in range(j):
            Lk, vk, _, _, _ = blks[k]
            ak = Lk + 1
            Bj = (3 ** ak) * Bj + (1 << Ck) * ((1 << (vk - 1)) - 1)
            # update C for next index: C_{k+1} = C_k + (v_k - 1 + a_{k+1})
            ak1 = (blks[k + 1][0] + 1) if k + 1 < n else ak
            Ck = Ck + (vk - 1) + ak1
        uj = blks[j][2]
        lhs = (1 << Cj) * uj
        rhs = (3 ** Aj) * u0 + Bj
        if lhs != rhs:
            viol.append(f"iterated x0={x0} j={j}: 2^{Cj}*u={lhs} vs {rhs}")
        # Check 3: v2(3^{A_{j+1}} u0 + B_{j+1}) == C_{j+1}
        # Only defined when a next block j+1 exists (u_{j+1} odd part of x_{j+1}+1).
        if j + 1 < n:
            Lj, vj, _, _, _ = blks[j]
            aj = Lj + 1
            Bj1 = (3 ** aj) * Bj + (1 << Cj) * ((1 << (vj - 1)) - 1)
            Aj1 = Aj + aj
            aj1 = blks[j + 1][0] + 1
            Cj1 = Cj + (vj - 1) + aj1
            val = v2((3 ** Aj1) * u0 + Bj1)
            if val != Cj1:
                viol.append(f"valuation x0={x0} j={j}: v2={val} != C={Cj1}")
    return viol

def main():
    seeds = []
    seeds += [x for x in range(1, 2000, 2)]
    for k in range(2, 41):
        seeds += [2 ** k - 1, 2 ** k + 1]
    rng = random.Random(12345)
    seeds += [rng.getrandbits(64) | 1 for _ in range(200)]
    total_viol = 0
    vminus = Counter()
    vmax_ratio = 0
    checked_blocks = 0
    for x0 in seeds:
        blks = orbit_blocks(x0)
        checked_blocks += len(blks)
        for (L, v, u, x, y) in blks:
            d = v - (L + 2)
            vminus[d] += 1
            vmax_ratio = max(vmax_ratio, v / max(L, 1))
        v = check_seed(x0)
        if v:
            total_viol += len(v)
            for s in v[:3]:
                print("VIOLATION:", s)
            if total_viol > 20:
                print("too many violations, aborting")
                sys.exit(1)
    print(f"seeds={len(seeds)} blocks={checked_blocks} violations={total_viol}")
    print("v-(L+2) distribution:", dict(sorted(vminus.items())))
    print(f"max v/(L) ratio seen: {vmax_ratio:.3f}")

if __name__ == "__main__":
    main()
