# Almost-sure contraction of the natural Collatz multiplier surrogate

## Status and scope

**Theorem:** the natural i.i.d.-valuation multiplier surrogate contracts to zero
almost surely, with Lyapunov exponent `log(3/4)`. This is not a proof of Collatz.
Here “the conjecture holds almost surely for the surrogate” means precisely this
multiplier assertion, not that an integer-valued stochastic orbit hits 1.

Some requested conclusions are not known or do not follow: divergence need not
be assumed to entail arbitrarily long runs of valuation 1; Haar nullity does not
imply dimension zero; nested-cylinder union measures are not sums; and normality
is incompatible with convergence of a positive integer orbit. These distinctions
are essential, not technical qualifications. This document supersedes conflicting
claims in the earlier work notes, without asserting their unproved conclusions.

## 1. Definition and exact relation to the odd map

For a positive odd integer `x`, let

    h(x) = (3x+1)/2^{v_2(3x+1)}.

On a product probability space let `v_1,v_2,...` be independent with
`P(v_i=j)=2^{-j}` for `j=1,2,...`. Define

    V_r = sum_{i=1}^r v_i,   S_0=1,   S_r=3^r/2^{V_r}.

There is one factor 3 per **odd-map step**. For an actual odd orbit `x_r`,

    x_r = S_r [ x_0 + sum_{k=1}^r 1/(3 S_{k-1}) ],
    log(x_r/x_0) = log S_r + sum_{k=0}^{r-1} log(1+1/(3x_k)).

These identities follow by iteration of
`x_k=(3/2^{v_k})(x_{k-1}+1/3)`. The additive term cannot be discarded
when claiming hitting of 1. For example `x_k=1` has `v_k=2` and
`S_r=(3/4)^r`, but `x_r=1`, not zero. Even the affine recurrence with random
valuations is generally real-valued and does not model integer divisibility.

For the full, one-division map

    C(x)=x/2 (x even),  C(x)=(3x+1)/2 (x odd),
    Q(x)=sum_{k>=0} (C^k(x) mod 2) 2^k,

Bernstein–Lagarias conjugacy states that `Q` is a Haar-preserving 2-adic
isometry and homeomorphism, with `Q C = shift Q`. **Q is bijective; C and
the one-sided shift are not bijective.** Every binary itinerary is realized
by exactly one 2-adic seed, not necessarily a positive integer.

Under normalized Haar measure on odd seeds, parity starts with 1 and the
subsequent bits are independent fair bits. The gaps between consecutive 1's
are exactly the `v_i`, proving their i.i.d. law. For a prescribed finite
valuation list `j_1,...,j_r`, the cylinder has conditional odd Haar measure
`2^{-(j_1+...+j_r)}`; it is determined modulo `2^{1+sum j_i}`.
No fixed finite residue modulus determines all possible unbounded gaps.
Eventually all-zero parity itineraries form a null set and are irrelevant
to this infinite-gap probability model.

## 2. Almost-sure theorem and proof

**Theorem 1.** `P(lim S_r=0)=1`; more precisely
`lim (log S_r)/r=log(3/4)` almost surely.

**Proof.** The geometric series and its derivative give
`E[v]=sum j 2^{-j}=2`; also `E|v|=2<infinity`. The strong law of large
numbers gives `V_r/r -> 2` almost surely. Hence exactly

    log S_r = r log 3 - V_r log 2
            = r(log 3 - 2 log 2) + o(r).

Since `log(3/4)<0`, the assertion follows by exponentiation. In particular,
on this probability-one event, for every `delta>0`, eventually
`exp(r(log(3/4)-delta)) <= S_r <= exp(r(log(3/4)+delta))`. QED.

This is logarithmic, not mean contraction: `E[3/2^v]=1`, so independence
implies `E[S_r]=1` at every finite time. The nonnegative martingale is not
uniformly integrable. Finite numerical paths illustrate but cannot prove
an almost-sure assertion.

## 3. Explicit lower-tail large deviations

For `t<log 2`,

    M(t)=E exp(tv)=exp(t)/(2-exp(t)).

For `1<c<2`, exponential Markov with `t<0` gives the finite-length bound

    P(V_L/L < c) <= exp(-L I(c)),
    I(c)=(c-1)log(c-1)-c log c+c log 2.

Indeed `P(exp(t V_L)>exp(t L c)) <= M(t)^L exp(-tLc)`.
The maximizing parameter satisfies `exp(t*)=2(c-1)/c`, and substitution
in `t*c-log M(t*)` gives the displayed expression. Cramer's theorem,
or Stirling's formula applied to
`P(V_L=k)=binom(k-1,L-1)2^{-k}`, also proves the limiting lower-tail
exponent `-lim L^{-1}log P(V_L/L<c)=I(c)` for `1<c<2`.

Thus for `c=log_2(3)-epsilon` with `0<epsilon<log_2(3)-1` the requested
bound holds exactly, not just up to `o(L)`. If `c<=1`, the strict event
is empty. At the support boundary `I(1)=log 2` is the continuous extension,
but `P(V_L/L<1)=0`; strict versus weak inequalities matter there.

The per-step geometric multiplier is `m(c)=3*2^{-c}`. Therefore

* `m=1` corresponds exactly to `c=log_2(3)` (about 1.5850).
* `m=0.8665` corresponds exactly to `c=log_2(3/0.8665)` (about 1.7917).
* The almost-sure value is `m(2)=0.75`.
* `sqrt(3)/2` is about 0.8660254, not 0.8665; neither is an established
  deterministic spectral-radius bound.

For either of the first two thresholds, `P(S_L^{1/L}>m(c))` has the
above upper bound. The companion computes the rates from the closed formula
rather than reusing rounded constants from older notes.

## 4. Boundary honesty: what the theorem cannot say

### Measure and individual integers

A probability-one result cannot force a prescribed itinerary to be typical.
All ordinary integers together are countable and Haar null. The open problem
is whether any positive integer is divergent or lies in a nontrivial positive
cycle. Haar-random 2-adic integers do not have an ordered real magnitude;
“diverges to positive infinity” is not defined for general elements of `Z_2`.

For **positive integer** orbits, divergence implies `x_r -> infinity`:
if an orbit visits a bounded set infinitely often, some integer repeats and
the deterministic orbit becomes periodic. On a divergent orbit the logarithmic
identity in section 1 and Cesaro averaging give

    log(x_r/x_0)/r = log 3 - (V_r/r) log 2 + o(1).

Consequently divergence implies `limsup V_r/r <= log_2 3` (use `x_r>=1`
and the vanishing correction). Such a valuation itinerary is exceptional
for the i.i.d. law. This is a valid necessary condition, unlike an assumed
unbounded-streak criterion. A positive cycle also has mean valuation strictly
larger than `log_2 3`, by multiplying its exact affine ratios; its multiplier
contracts. Thus **the exceptional set for failure of S_r -> 0 does not contain
all cycles**: the cycle at 1 is already a counterexample. Instead all cycles
are exceptional for normality, and every nonconvergent integer is exceptional
for the normality criterion proved below. Do not conflate these sets.

### Streak cylinders, unions, and dimension

For `L>=1`, let `A_L={x in Z_2: x=-1 mod 2^{L+1}}`. These are nested,
`A_{L+1} subset A_L`, and `intersection A_L={-1}`. An odd seed has at least
`L` consecutive valuations 1 starting **now** iff it is in `A_L`.
Proof: while `v=1`, `h(x)+1=3(x+1)/2`; hence `L` successive divisions with
odd next state occur exactly when `2^{L+1}` divides `x+1`.

    mu(A_L)=2^{-(L+1)},    mu(A_L | odd)=2^{-L},
    mu(union_{L>=K} A_L)=2^{-(K+1)},
    sum_{L>=K} mu(A_L)=2^{-K}.

The analogous conditional-odd sum is `2^{1-K}`, whereas the union is `2^{-K}`.
These are exact rational numbers, not numerical estimates. Their distinction
is why a tail sum is only a union bound. Conditions at different orbit times
are preimages of these cylinders, not nested cylinders at the original seed.
For Haar-typical odd orbits, every fixed depth is eventually visited with
probability 1: independent disjoint blocks of `L` valuations equal 1 with
probability `2^{-L}`, so the probability of avoiding them in `m` blocks is
`(1-2^{-L})^m -> 0`. Such visits therefore do not characterize divergence.

It is **not an established necessary condition** that a divergent positive
integer must visit `A_L` for unbounded `L`. Negative drift failure does not
force long runs: the alternating valuation sequence `1,2,1,2,...` has
mean 1.5 and expanding multiplier, but no two consecutive 1's. It is a
valid 2-adic itinerary by conjugacy. This does not construct a divergent
positive integer; it demonstrates the missing arithmetic argument.

Nor does nullity imply Hausdorff dimension zero. In the usual 2-adic metric,
parity sequences generic for Bernoulli(`p`) have dimension
`H_2(p)=-p log_2 p-(1-p)log_2(1-p)`; this follows from binomial word counts
and the Bernoulli mass-distribution argument. Q is an isometry. At `p=3/4`
the gap mean is `4/3`, so the multiplier has positive exponent, yet this
Haar-null family has positive dimension `H_2(3/4)` (about 0.8113).
Thus even the multiplier-failure set is not dimension zero. No claim that
actual divergent positive integers inhabit a proven dimension-zero cylinder
set is warranted by this framework. The integers themselves are countable
and have dimension zero trivially, which gives no Collatz information.

## 5. A precise conditional theorem (and its logical limitation)

Define **2-adic normality of Q(n)** to mean that for every `j>=1` and every
`a mod 2^j`, the temporal frequency

    lim_{N->infinity} #{0<=k<N: shift^k Q(n)=a mod 2^j}/N = 2^{-j}.

This is equidistribution of shifts, not uniformity of the fixed residue
`Q(n) mod 2^j`, which alone is not a meaningful property of a single point.

**Theorem 2.** For any positive integer `n`, if `Q(n)` is normal in this
sense, its orbit reaches 1. In fact no positive integer can have normal
`Q(n)`, so this implication has an impossible antecedent.

**Proof.** Normality excludes eventually periodic parity sequences: an
itinerary of period `d` has at most `d` length-`j` words in its eventual tail,
contradicting normality for `2^j>d`. If the integer orbit does not diverge,
a value repeats, hence it becomes periodic, contradicting normality. Thus
under the hypothesis it would have to diverge. Normality for `j=1` gives
frequency of odd C-steps `1/2`. If `t_r` is the time of the `r`th odd
visit, this implies `t_r/r -> 2`, and therefore `V_r/r -> 2`; discarding
a finite initial even segment changes nothing. On a divergent orbit the
additive logarithmic correction tends to zero in Cesaro mean, so section 4
gives `log(x_r/x_0)/r -> log(3/4)<0`. This contradicts `x_r>=1`.
The hypothesis is impossible. In particular it implies reaching 1, but is
not a plausible sufficient hypothesis to prove for positive integer seeds.
Convergent seeds have eventually alternating C-parity and are not normal.
QED.

A more useful honest sufficient condition is: **if a positive integer orbit
has a limiting odd-step mean valuation greater than `log_2 3`, it is not
divergent**. The same logarithmic argument proves this. It must then enter
a positive cycle; identifying that cycle with 1 requires an additional
cycle-exclusion argument. Neither mean drift nor the surrogate supplies it.

## 6. Reproducible empirical protocol and reporting

Companion: `python work/surrogate_sim.py --samples 100000 --trials 20000`.
It uses only the standard library, fixed RNG seed 20260227, arbitrary-precision
integer trajectories, a configurable step cap, and JSON stdout. It reports:

1. Long surrogate log-products without underflow and empirical LDP rates;
   zero observed events are `null` rates, not measured infinite rates.
2. Exact cylinder and nested-union measures and geometric tail sums.
3. Uniform distinct positive seeds below `2^30`, initial powers of two stripped;
   odd states are counted until first hit of 1 or the step cap. For each
   `L=1,...,30`, initial-hit counts, ever-hit counts, total qualifying visits,
   per-visit frequency, and its ratio to `2^{-L}` are reported. Censored
   trajectories are explicitly counted, so “ever” means observed before
   stopping, not an unverified infinite-time claim.

The stripped initial odd distribution is not exactly Haar (a given odd part
has as many preimages as allowed powers of two). Pooled later visits are
neither Haar samples nor independent: trajectories merge, lengths differ,
and stopping at 1 selects the sample. The script reports the initial Haar
reference as a comparison, not an exact finite-population expectation.
For deeper cylinders the reference expected count can be far below 1.

**There is no `samples * 2^{-L}` prediction for ever-hit counts.** Even a
Haar i.i.d. infinite orbit eventually hits each fixed depth with probability
1. For a fixed horizon, independent disjoint blocks provide a different
benchmark; overlapping windows and stopping change it. Pooled per-visit
frequencies are the appropriate descriptive comparison to `2^{-L}`, not
a test of a universal law for individual integers. Shared tails also invalidate
independent-binomial significance calculations. Deviations alone are not a
“fingerprint” or evidence for/against Collatz; sampling/stopping effects must
first be accounted for.

**Execution status:** EXECUTED 2026-12-14 (`--samples 100000 --trials 20000`,
raw JSON: `work/sur_out.json`). Per-visit hit frequencies vs the Haar
reference `2^{-L}` (visit_ratio): L=1..5 ratios 1.000, 1.023, 0.994, 0.942,
0.911 — tracking the i.i.d. prediction; L=6..12 ratios drift down to
~0.67–0.70; L>=13 sparse (L=14: 8 initial hits, ratio 0.49). The depth
deficit is consistent with orbit termination censoring plus the finite
2^30 seed cap (max representable streak ~29), not with a violation; deep
cylinders are visited less than the per-visit Haar rate, i.e. real orbits
show NO excess climb-streak accumulation.

## References and scope of attribution

* R. Terras, “A stopping time problem on the positive integers,” Acta
  Arithmetica 30 (1976), 241–252: finite stopping-time/density results, not
  convergence of every integer and not this surrogate's hitting-1 theorem.
* D. J. Bernstein and J. C. Lagarias, “The 3x+1 conjugacy map,” Canadian
  Journal of Mathematics 48 (1996), 1154–1169: parity conjugacy.
* The strong law and the elementary Chernoff calculation above supply the
  stochastic theorem. No deterministic spectral-gap theorem is assumed.
