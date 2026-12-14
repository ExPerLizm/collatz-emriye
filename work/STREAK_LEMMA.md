# Half-map streak cylinders

## Exact statement (indexing matters)

Let h(x) = floor((3x+1)/2). A climb streak of length at least L means
h^i(x) = 3 (mod 4) for every 0 <= i < L. This is exactly the condition
v2(3h^i(x)+1)=1 at each input, not just that those inputs are odd.
For positive L:

- length >= L iff x = -1 (mod 2^(L+1));
- length exactly L iff x = 2^(L+1)-1 (mod 2^(L+2));
- equivalently the exact length at an odd natural x is v2(x+1)-1.

Thus modulo 2^(L+2), the >=L condition is TWO classes,
{2^(L+1)-1, 2^(L+2)-1}; the exact-L condition is only the first.
The >=0 condition is vacuous for all naturals; its congruence version
requires restricting to odd x. The exact-0 cylinder among odd x is 1 mod 4.

For L=1..8 the exact classes are respectively
3 mod 8, 7 mod 16, 15 mod 32, 31 mod 64, 63 mod 128,
127 mod 256, 255 mod 512, 511 mod 1024.

## Identity and general induction

On a streak, 2(h(x)+1)=3(x+1). Consequently

    2^L (h^L(x)+1) = 3^L (x+1)
    h^L(x)+1 = 3^L (x+1) / 2^L
    h^L(x) = (3^L*x + (3^L-2^L)) / 2^L.

These divisions are exact; they must not be asserted for arbitrary even
inputs. Since 3 is odd, every permitted step reduces v2(x+1) by exactly
one. A state is 3 mod 4 iff v2(x+1)>=2. This proves the general cylinder
formula and explains the extra bit: v2(x+1)>=L+1, not merely >=L.
Merely demanding L consecutive ODD input states instead gives
v2(x+1)>=L, which is a different streak convention.

## Artifacts and verification status

`L6_streak_2adic.lean` contains a general scaled-identity induction and
its division corollary, plus symbolic unbounded-x cylinder proofs for
L=1..6 and exact-cylinder proofs for L=1..5. UPGRADED 2026-12-14: the
GENERAL all-L cylinder equivalence `streak_iff_dvd` (odd x: streak >= L
iff 2^{L+1} | x+1) is now a Lean theorem — proved by induction with
coprimality `2^{L+1} | 3w iff 2^{L+1} | w` (`pow2_dvd_three_mul_iff`).
No proof placeholders exist.

VERIFIED 2026-12-14: `lean work/L6_streak_2adic.lean` compiles clean
(Lean 4.36.0, 0 errors, 0 warnings, 0 sorry).

`verify_streak_2adic.py` checks every odd x<2^20 for L=1..8, asserting
both directions of the cylinder formulas, the two residue sets, exact
counts, and all three iterate identities when the streak applies.
VERIFIED 2026-12-14: PASS (524288 odd seeds, 10485760 checks).
Its UNSAT label means bounded exhaustive absence of counterexamples,
not an SMT proof or a substitute for the Lean proof.

Run:

    lean work/L6_streak_2adic.lean
    python work/verify_streak_2adic.py

## Gate E1 significance and limitations

The >=L cylinder has Haar measure 2^(-L-1) in Z_2, or conditional
measure 2^(-L) among odd inputs. Exact L has measure 2^(-L-2),
or 2^(-L-1) among odd inputs. It is specifically the neighborhood of
-1 with L+1 trailing one bits, not an unspecified rare set.

This supplies the exact location, density and multiplier for an initial
climb block. It does NOT prove independence between successive blocks,
a bound on returns to these cylinders, pointwise/global orbit decay,
or E1 itself. In particular a small Haar cylinder measure alone does
not control repeated visits of a deterministic Collatz orbit.
