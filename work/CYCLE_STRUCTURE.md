# Counterexample and cycle structure

## Status and conventions

`minimal_counterexample.lean` is standalone Lean core (no imports/mathlib).
It contains proof scripts with no `sorry` or axioms, but **compilation has not yet
been checked**. RESOLVED 2026-12-14: `lean work/minimal_counterexample.lean` compiles clean (0 errors, 0 warnings after ite_* rename) and `python work/verify_minimal_counterexample.py --full` passed — staircase computed through k=16 (hard classes: 1,1,2,3,4,8,13,19,38,64,128,226,367,734,1295,2114).
and fix any elaboration failures before calling these machine-verified:

```
lean work/minimal_counterexample.lean
python work/verify_minimal_counterexample.py --full
```

The standard map is C(n)=n/2 for even n and 3n+1 for odd n.
The shortcut map T(n)=n/2 for even n and (3n+1)/2 for odd n performs
**one** division per step. It is not the odd-only accelerated map U.
The latter is U(x)=(3x+1)/2^v, v=v2(3x+1), on positive odd x.

## Minimal positive counterexamples

`IsCounterexample n` means every standard-map iterate differs from 1.
`IsMinimal n` takes the minimum among **positive** counterexamples. This is
important: zero is a counterexample to this literal predicate and a fixed point.
All conclusions are conditional; no existence of a counterexample is asserted.

Counterexample status is inherited by every forward iterate. Even n>1 descends
to positive n/2<n, so a minimum is odd. For n=1 mod4, C^3(n)=(3n+1)/4<n
when n>1; this iterate is positive. Consequently a minimum is 3 mod4.

Additional symbolic cylinder proofs in the Lean source give:

* n=3 mod16: T^4(n)=(9n+5)/16<n.
* n=11 mod32: T^5(n)=(27n+23)/32<n.
* n=23 mod32: T^5(n)=(27n+19)/32<n.

Thus the proved target restriction is n mod16 in {7,11,15}, and more strongly
n mod32 in **{7,15,27,31}**. The inequalities hold for every positive member
of the stated cylinders, not just their smallest representatives.
Every shortcut step is one or two standard steps, so counterexample inheritance
is valid. This does not require a uniform standard-map iteration count for T^j.

Do not exclude the whole 11 mod16 class from a five-shortcut-step test of 11:
11 drops by step 5, but 27, in the same class, does not. The fifth parity bit
requires modulus 32.

## Exact Python staircase computation

For k=1,...,16 the budget is J=k+2 shortcut steps. A reported hard residue r
modulo 2^k means that **some integer n>1** in that residue has no strict drop
within those J steps. Exclusion means **every n>1** in that residue drops.
This is a precise universal-cylinder interpretation, not a representative test.

The script enumerates odd s modulo M=2^J, writing n=Mq+s. The first J parity
choices are fixed by s. Each iterate is exactly Aq+B with integer coefficients.
The condition of no drop at that step is the linear inequality
(A-M)q >= s-B. Intersect all these inequalities with q>=0 and n>1. The exact
intersection is an integer interval (possibly empty or unbounded). Its
nonemptiness decides whether that fine cylinder has any survivor. Projection
from modulus 2^J onto modulus 2^k gives the requested hard set exactly.

The output separates eventual-hard residues (some unbounded survivor interval)
from finite-only residues. `--full` prints every hard set in lossless arithmetic
run notation `a:b:2`. Default output prints counts at every k and sets through
k=6. Internal tests compare the symbolic interval decision against direct
trajectories for odd n<5000 and budgets 1..8, and check a witness for every hard
residue. Python tests are not Lean theorems. No numeric output is claimed until
execution is permitted. Hard sets at consecutive k use different budgets and
are not automatically nested under projection.

## The cycle product identity (rigorous mathematics, not formalized here)

Let L>=1, x_0,...,x_(L-1) be positive odd integers, x_L=x_0, and
v_i=v2(3x_i+1)>=1 satisfy 2^(v_i)*x_(i+1)=3*x_i+1. Set
V=sum_i v_i and m=min_i x_i. Multiplication gives

    2^V * product_i x_(i+1) = product_i (3*x_i+1).

Cyclic reindexing identifies product_i x_(i+1) with product_i x_i. Since all
x_i are positive, division in the positive rationals is legitimate, yielding

    2^V = product_i (3 + 1/x_i),
    2^V / 3^L = product_i (1 + 1/(3*x_i)) > 1.

In particular **2^V > 3^L**, strictly even for repetitions of the trivial
cycle x_i=1. Taking natural logarithms and using 0<ln(1+t)<t for t>0:

    0 < V*ln(2) - L*ln(3)
      = sum_i ln(1 + 1/(3*x_i))
      <= L*ln(1 + 1/(3*m)) < L/(3*m).

Writing alpha=log2(3), this implies

    0 < V/L - alpha <= log2(1 + 1/(3*m)) < 1/(3*m*ln(2)).

The total logarithmic error is O(L/m); the error in the ratio V/L is O(1/m).
These distinctions matter when using rational approximation theorems.

## What continued fractions do and do not imply

For a candidate length bound B and a proven cycle-minimum bound m>=M, enumerate
all integers 1<=L<=B and V with

    alpha*L < V < alpha*L + L/(3*M*ln(2)).

If none exist, no such cycle has length <=B. Certified rational upper/lower
bounds for the logarithms make this a rigorous finite computation. The same
search can be accelerated using one-sided continued-fraction approximations.

Reduce V/L=p/q first (q<=L). If M>2*L^2/(3*ln(2)), the displayed estimate
implies |p/q-alpha|<1/(2*q^2); Legendre's criterion then makes p/q a
continued-fraction convergent. Without a small-enough error assumption, one
must also consider intermediate/best approximations or enumerate the interval;
**one cannot simply declare every possible cycle ratio a convergent**.
Some early upper convergents are 2/1, 8/5, 65/41, 485/306 and 24727/15601.
They are guides, not independently certified numeric bounds in this artifact.
No unconditional large numerical cycle-length bound is asserted here.

Literature: Baker's theory of linear forms in logarithms, Rhin's explicit
bounds for linear forms in ln2 and ln3, Eliahou (1993), *The 3x+1 problem: new
lower bounds on nontrivial cycle lengths*, and Simons--de Weger (2005),
*Theoretical and computational bounds for m-cycles of the 3n+1 problem*.
Published bounds use conventions such as odd length versus number of local
minima/blocks; they must not be transferred between these parameters silently.
Their deep estimates are not proved or imported into Lean here.

## Small cycle formalization targets

The Lean source encodes cycle equations as **exact multiplication equations**,
not floor-division fixed points. The latter without divisibility hypotheses
would not express the intended odd map.

`odd_one_cycle`: for x>0 and 2^v*x=3*x+1, necessarily x=1 and v=2.
Bounding 2^v<=4 reduces to v=0,1,2. Equivalently, over integers
x*(2^v-3)=1. The exact equation excludes zero as well.

`odd_two_cycle`: for x,y>0 and a,b>0 with
2^a*y=3*x+1 and 2^b*x=3*y+1, necessarily x=y=1. It even avoids oddness
hypotheses. By symmetry take x<=y. Then a<=2. If a=2, the first equation
already forces x=y=1. If a=1, the second forces b<=2, and each of b=1,2
contradicts the equations by linear arithmetic. The conclusion permits a
twofold repetition of the trivial cycle; it excludes a least-period-two cycle.

The general finite product identity and the analytic/continued-fraction
arguments above are rigorous text only. No claim that the Collatz conjecture,
absence of longer cycles, or absence of divergent positive orbits has been
proved and machine-verified (2026-12-14: lean compile clean, python verifier PASS).
