# L6-E1: exact valuation cylinders, streak exits, and the remaining drift gap

## 1. Scope and conventions

For positive odd x put a(x)=v_2(3x+1), T(x)=(3x+1)/2^{a(x)}, x_i=T^i(x), V_r=sum_{i<r}a(x_i), and Delta_r=V_r-r log_2(3). All assertions below are elementary integer/2-adic results, not a proof of Collatz. The odd-relative measure mu is normalized Haar measure on the odd 2-adic integers, equivalently the limiting uniform measure on odd residue classes. It is not a probability law imposed on a fixed integer orbit.

Context: L6_OPEN_PROBLEM.md:11-23 asks for pointwise cumulative control across re-entries; L6_E_GAP_MATRIX.md:21-25 already distinguishes block energy from global closure. LEDGER.md:139-146 already records the 2^{-L} cylinder measure and exceptional-family obstruction. Thus the measure formula below is **not claimed as a previously unknown theorem**; its exact residue, endpoint, and arbitrary-exit refinements give a self-contained sharpening of that mechanism. Older ledger escape bounds at lines 120-127 must not override the later correction at line 142.

Two corrections to the proposed heuristic are essential:

* x == 1 mod 4 means a(x)>=2, not necessarily a(x)=2. T(x)<x for x>1 in this class, but T(x)=(3x+1)/4 only when a(x)=2.
* 3^r/2^{V_r} is the homogeneous slope, not the full ratio x_r/x_0: every +1 gives a positive correction. Nor does unbounded growth logically require unbounded lengths of a=1 streaks; a failure of amortization could involve many bounded-length blocks.

## 2. Complete valuation partitions

**Theorem 1 (one residue for each exact valuation).** For each t>=1,

    a(x)=t iff x == c_t mod 2^{t+1},
    c_t = 3^{-1}(2^t-1) mod 2^{t+1}.

Indeed 3x+1 must equal 2^t modulo 2^{t+1}; 3 is invertible modulo every power of 2. Also a(x)>=k iff x == -3^{-1} mod 2^k. Thus modulus 2^k determines all exact valuations below k, and a single unresolved tail class a>=k. No finite modulus resolves arbitrarily large valuations in that last class.

| t | c_t modulo 2^{t+1} | mu(a=t) |
|---|---|---|
|1|3 mod 4|1/2|
|2|1 mod 8|1/4|
|3|13 mod 16|1/8|
|4|5 mod 32|1/16|
|5|53 mod 64|1/32|
|6|21 mod 128|1/64|
|7|213 mod 256|1/128|

In particular, modulo 16 the exact partition is {3,7,11,15}:1, {1,9}:2, {13}:3, {5}:>=4. Modulo 32 it is {3,7,11,15,19,23,27,31}:1, {1,9,17,25}:2, {13,29}:3, {5}:4, {21}:>=5. Modulo 64 it is x==3 mod4:1, x==1 mod8:2, x==13 mod16:3, x==5 mod32:4, {53}:5, {21}:>=6. The displayed general formula extends this partition to all depths.

## 3. What transition probabilities really mean

**Theorem 2 (exact Haar valuation cylinders).** For positive t_0,...,t_{r-1}, the set with a(x_i)=t_i for 0<=i<r is one odd residue class modulo 2^{1+sum t_i}. Its mu-measure is 2^{-sum t_i}. Conditional on this valuation prefix, x_r is again Haar-uniform on the odd 2-adics.

Proof: On the a=t branch the inverse is x=(2^t y-1)/3 for odd y. In the 2-adics this maps all odd y bijectively to the exact-valuation cylinder and scales normalized measure by 2^{-t}. Compose these inverse branches. The exceptional pole -1/3 and points eventually mapping to it form a null set and are omitted. Consequently the valuations are genuinely iid with P(a=t)=2^{-t} under this specific measure, and E[a]=2. Every finite valuation word has positive odd integer representatives. This is stronger than a heuristic independence assumption, but has no pointwise force on a prescribed seed.

For completeness the exact **one-step** residue kernel at depth k is as follows. Let a be an odd representative modulo 2^k. If t=v_2(3a+1)<k, then

    K_k(a,b)=2^{-t} if b == (3a+1)/2^t mod 2^{k-t},
               0 otherwise,

for odd b modulo 2^k. There are exactly 2^t allowed targets. For the unresolved source a==-3^{-1} mod2^k,

    K_k(a,b)=2^{-(k-1)} for every odd b.

Proof: in the first case x=a+2^k z gives T(x)=(3a+1)/2^t+3*2^{k-t}z, and the t needed bits of z are uniform. In the tail case condition on each t>=k: its conditional weight is 2^{k-1-t}, and on each such branch the output is uniform odd. Sum the weights.

For k=2 the rows/columns (1,3) give K_2=[[1/2,1/2],[1/2,1/2]]. For k=3, columns (1,3,5,7), the rows are

    a=1: (1/4,1/4,1/4,1/4)
    a=3: (1/2,0,1/2,0)
    a=5: (1/4,1/4,1/4,1/4)
    a=7: (0,1/2,0,1/2).

This really is a Markov chain under Haar measure: the image of uniform measure in any source class has constant density on a union of full target classes. After additionally conditioning on a target class, the image is uniform within that class again. Induction on the residue history proves the Markov property, not just a one-step approximation. This does not assert random transitions for a fixed integer seed. Nor does a Markov property imply independence of residue-observation events such as avoiding {1,9,13} mod16: conditioning on survival changes the distribution across states, giving the ledger's variable survival ratios.

## 4. Exact streak location and endpoint

**Theorem 3 (streak cylinder and depth).** For every positive odd x and integer L>=0,

    a(x_0)=...=a(x_{L-1})=1 iff x == -1 mod 2^{L+1}.

While these L steps hold,

    x_i = (3/2)^i (x+1)-1,  0<=i<=L.

The maximal initial streak length is exactly s(x)=v_2(x+1)-1. In particular every such streak from a positive integer terminates. For L=1,...,6 the required residues are respectively

    3 mod4, 7 mod8, 15 mod16, 31 mod32, 63 mod64, 127 mod128.

Proof by induction: the L=0 condition is simply oddness. The identity T(z)+1=3(z+1)/2 holds when a(z)=1. For L>=1, x must be 3 mod4 and T(x) must belong to the L-1 cylinder. The latter condition is T(x)+1==0 mod2^L, equivalently 3(x+1)/2==0 mod2^L, hence x+1==0 mod2^{L+1}. The endpoint formula follows by iteration. Alternatively along a climb v_2(x_i+1)=v_2(x+1)-i, until this is 1, which is exactly the exit state x_s==1 mod4.

The cylinder has odd-relative measure 2^{-L} and absolute density among all integers 2^{-(L+1)}. Exact length L has odd-relative measure 2^{-(L+1)}. Conditional on already starting in a=1, the probability of at least L total steps is 2^{-(L-1)} for L>=1.

Writing an exact-L seed as x=2^{L+1}q-1 with q positive odd gives

    x_L=2*3^L*q-1,
    v := a(x_L)=1+v_2(3^{L+1}q-1) >=2.                 (1)

The single infinite-streak 2-adic point is -1, not a positive integer.

## 5. Arbitrarily long streaks need not receive a large immediate exit

Seeds x=2^{L+1}-1 have exactly L climb steps and endpoint 2*3^L-1. Their accumulated V_L=L has deficit

    Delta_L=-(log_2(3)-1)L approximately -0.5849625007 L.

Their exact growth is x_L=(3/2)^L(x+1)-1, strictly larger than (3/2)^L x when L>0. Taking x=2^a-1 gives length a-1. The suggested alternative (4^j-1)/3 is not a climb family: for every j>=1 it is 1 mod4 and has a=2j, mapping directly to 1.

**Theorem 4 (arbitrary prescribed exit valuation).** For every L>=0 and v>=2 there are infinitely many positive seeds with exactly L climb steps followed by valuation exactly v. Choose any positive odd q satisfying

    q == 3^{-(L+1)}(1+2^{v-1}) mod 2^v,
    x=2^{L+1}q-1.

Then (1) gives the assertion. This is one residue class modulo 2^{L+v+1}, of odd-relative measure 2^{-(L+v)}. Consequently

    P(exit valuation=v | exact streak length=L)=2^{1-v},
    E[exit valuation | exact L]=3,

independently of L under Haar measure. Arbitrarily long streaks can therefore end with the minimal v=2. There is no deterministic lower bound v>=f(L) with f(L)>2 for any L. More generally any finite concatenation of prescribed valuation blocks is realizable by infinitely many positive integers (Theorem 2); this does not realize a prescribed infinite word at a positive integer.

## 6. Correct block amortization, including the affine correction

For a block of L ones and one exit v, define n=L+1 and A=3^{L+1}/2^{L+v}. Direct substitution gives the **exact** formula

    x_{L+1}=A(x+1)-2^{1-v},
    x_{L+1}/x=A+(A-2^{1-v})/x.                       (2)

Here A-2^{1-v}>0. Thus A is a slope, not the exact multiplier. The block's valuation surplus is

    D(L,v)=L+v-(L+1)log_2(3),

and A<1 exactly when v>(log_2(3)-1)L+log_2(3). The smallest integer v achieving homogeneous contraction is floor((L+1)log_2(3)-L)+1. If A>=1, the block strictly expands every positive seed. If A<1, strict actual descent requires in addition

    x > (3^{L+1}-2)/(2^{L+v}-3^{L+1}).             (3)

For example L=1,v=2 has A=9/8>1: alternating short climbs and v=2 exits have expanding slopes. Arbitrarily long finite repetitions of that word exist by Theorem 2, despite every climb having length only one. This disproves any deduction that lack of long streaks would itself guarantee contraction. It does NOT construct an infinite positive-integer orbit with that word.

The L climb steps spend (log_2(3)-1)L bits of surplus; the exit contributes v-log_2(3). Their total must repay that deficit, plus the affine correction, if this block is to descend. Repayment may instead be distributed over several later blocks. No theorem here forces immediate repayment.

A useful exact accounting identity valid for every r is

    C_r(x)=sum_{i<r} log_2(1+1/(3x_i)),
    log_2(x_r/x)=C_r(x)-Delta_r.                     (4)

This follows by taking logarithms of x_{i+1}/x_i=(3/2^{a_i})(1+1/(3x_i)). Each correction is positive. At complete-block times R_m=sum_{j<m}(L_j+1), Delta_{R_m}=sum_{j<m}D(L_j,v_j), and C is still needed. Endpoint control must also control excursions inside blocks if boundedness, rather than just repeated descent, is the target.

## 7. Precisely what hypothesis would suffice, and what does not

The sharp per-seed boundedness criterion is

    sup_{r>=0} [C_r(x)-Delta_r] < infinity.           (B)

By (4), (B) is equivalent to boundedness of the orbit, with bound allowed to depend on x. This is an exact formulation of the remaining E1 obstruction, not an independent proof of it. A bound Delta_r>=-O_x(1) alone does not suffice unless C_r is also controlled. Merely liminf V_r/r>=log_2(3) does not exclude subexponential unbounded growth.

A different, stronger and especially usable stopping-time target is

    for every odd x>1, there is r>=1 with Delta_r>C_r(x).       (S)

Then x_r<x and strong induction gives arrival at 1 for all positive integers. Thus (S) is actually equivalent to the full Collatz assertion, not a minor local lemma. The point of stating it is to identify exactly the missing amount in a valuation-only argument. No universal strict positive asymptotic drift can hold after reaching 1: there a=2 and C per step=log_2(4/3), canceling Delta per step exactly.

One stronger sufficient way just to exclude escaping orbits is to prove a positive asymptotic margin V_r/r>=log_2(3)+epsilon_x eventually for every hypothetical escaping positive orbit. An unbounded deterministic integer orbit must tend to infinity: otherwise it revisits some value in a finite set, becomes periodic, and is bounded. On such an escaping orbit C_r/r tends to zero, so this margin contradicts (4). The existence of that margin remains unproved; it is not necessary for the boundedness criterion (B).

Uniform positive drift over all seeds and all long windows is impossible, even asymptotically uniformly in the seed: for any window length r choose x=2^{r+1}-1, giving V_r=r. Likewise no finite valuation-cylinder exclusion can prove E1: every finite valuation word occurs at positive integers. The missing assertion has to use coherence across unbounded depths for one fixed positive integer, not just finite admissibility or decreasing cylinder measure.

## 8. Verification artifact and execution status

The companion script work/verify_E1_v2streak.py uses exact Python integers only. It exhaustively checks all 524288 odd seeds below 2^20; for each seed it tests the formula for L=1,...,20, the exact maximum streak, its endpoint, the exit identity (1), and the affine identity (2). It also checks valuation partitions through k=8 and 20 prescribed (L,v) constructions, including L=100,v=2.

Run from the repository root:

    python work/verify_E1_v2streak.py

**EXECUTED 2026-12-14:** `python work/verify_E1_v2streak.py` — PASS: 524288 odd seeds below 2^20, 10485760 cylinder equivalences (L=1..20), exact streak lengths, endpoints, exit valuations, affine blocks, prescribed (L,v) constructions incl. L=100 v=2, valuation-residue partition k=2..8.

The mathematically predicted counts (not claimed as captured script output) are L=1:262144, L=2:131072, L=3:65536, L=4:32768, L=5:16384, L=6:8192. The predicted maximum is 19 at seed 1048575, with 10485760 cylinder equivalences checked. These follow directly from Theorem 3 and provide an independent check against transcription errors.

## 9. Assessment and explicit open obligations

The new explicit material here is the exact depth/endpoint packaging, the arbitrary prescribed-exit construction, the precise one-step residue kernel with its measure qualifications, and the correction-aware amortization. No originality claim beyond this repository-level derivation is made. The main streak-cylinder measure was already in the ledger.

Terras-style finite-stopping-time density results support typical contraction, and Haar valuation cylinders give mean valuation 2 for almost every 2-adic seed. Neither statement addresses every positive integer. In particular positive integers are a countable Haar-null subset; one must not transfer almost-sure 2-adic statements to each of them. Nor should Haar probability alone be silently identified with asymptotic integer density for arbitrary infinite-time events. Valid density arguments require their own finite-time approximation and limiting estimates.

What remains unproved:

1. A pointwise restriction on infinite valuation histories of positive integers strong enough for (B), or a direct proof of (S).
2. Deterministic cumulative compensation across arbitrarily many re-entries, not just termination of each climb or a probabilistic mean exit valuation.
3. Control of within-block excursions if only block-end energy bounds are supplied.
4. Exclusion of exceptional positive-integer escaping orbits not detected by measure/density estimates.
5. Exclusion of nontrivial bounded cycles if one proves only E1 boundedness, rather than the stronger stopping target (S).
6. The independent E3 infinite-dimensional operator and exceptional-family obligations; none is supplied by these local lemmas.

**Conclusion:** the exact cylinder and exit algebra sharpen the E1/E2 reduction and refute automatic length-dependent exit compensation. They do not close E1 and do not solve Collatz.
