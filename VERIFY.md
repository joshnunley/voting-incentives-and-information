# Verifying the calculations and proofs

The numbering below is for the December 2026 manuscript with Proposition 19 (the finite program), Theorem 24 (the uniform endpoint) and Theorem 27 (the finite error). All paths start at the root of this repository.

## Run the verification

The recorded environment used Python 3.12.11, NumPy 2.2.6, SciPy 1.17.1, SymPy 1.14.0, Git, elan, Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Python assertions must be enabled. Install the Python packages from [requirements.txt](requirements.txt) in a fresh environment. If a fully built Mathlib checkout exists at this commit, set `MATHLIB_PACKAGES` to the absolute path of its containing Lake packages directory. Otherwise set up the dependencies from [lakefile.toml](lean/lakefile.toml).

```sh
python3 -m pip install -r requirements.txt
(cd lean && lake update && lake exe cache get)
python3 -B verify.py all --workers 3
```

The last command performs a full replay. It runs the exact checks and cross-checks, then builds the files listed in [modules.txt](lean/modules.txt) in a fresh temporary directory, with warnings fatal. Each Lean process uses the pinned compiler through elan. The driver checks the Git revision of Mathlib, uses the built library files read-only, checks the manifest against the module files, and audits all selected axiom reports. The imported dependency binaries are trusted. A commit check does not validate the bytes of a cached library. Set up a fresh checkout to isolate that trust boundary. The default is one worker. Output goes to `rerun/` or the directory chosen with `--out`.

| Command after setup | Meaning |
| --- | --- |
| `python3 -B verify.py example` | Only the eight-voter LP certificate and one displayed row. Standard library only. |
| `python3 -B verify.py records` | Check the hash list, recorded reports and counts. No fresh proofs, calculations or library setup. |
| `python3 -B verify.py checks` | Rerun the programs. Includes secondary checks, seven negative tests and an illustrative floating-point LP. |
| `python3 -B verify.py lean --workers 3` | Only the fresh Lean build and axiom audit. |
| `python3 -B verify.py all --workers 3` | Both fresh stages. A nonzero exit means the audit did not pass. |

[verify.py](verify.py) is the main driver. [tests/check.sh](tests/check.sh) retains the four original groups and [tests/compare.py](tests/compare.py) compares deterministic outputs from the exact, replay and supporting groups to [reference](reference), allowing a different Python version. The ticket output and numerical LP example have no byte comparison. [lean/check.sh](lean/check.sh) is a lower-level compiler loop. Use the Python driver for the pin and report checks. A fresh checkout may contain files from setup absent from the hash list. The list covers the distribution except the list itself. Stored hashes detect accidental changes relative to that list, without authenticating its source.

## What is proved

[Three.Bellman.paper](lean/Paper.lean) takes **Tests P** and **Subdivision P**, both for the same function on the reals. Its conclusions include the unique zero in the specified interval, an enclosure of the distortion, a truthful-response witness and the two edge tests, the upper bound against separately relabeled rules for every size, and the competing welfare bound for each size at least 4,000. [Response.guarantee](lean/SharpRule.lean) and [Response.truthful](lean/TruthfulRule.lean) turn the witness into probability, welfare and deviation inequalities. Applying these statements to all labeled profiles uses the dictionary below. No continuity or compatibility between competing rules at different sizes is assumed.

* **Both inputs are theorems in Lean** for the concrete polynomial guide: [tests](lean/CertTubes.lean) and [subdivision](lean/CoverMain.lean). The numerical tests in these proofs are evaluated by the Lean kernel, without native code. [exact_value and finite_rate](lean/CoverMain.lean) state Theorems 24 and 27 for actual voting rules without a numerical hypothesis.
* **The Python programs** check the same two inputs independently of Lean. Reading their output as real inequalities uses Appendix A and the bridges below. The Lean proofs do not use this output.
* **Many-candidate results** and the passage from labeled ballots to the tables below are covered by the modules of [Section 7](#7-results-for-any-number-of-candidates). They include finite minimax, the labeled-ballot reduction, adjacent-swap paths, rational vertex selection and the asymptotic estimates of Sections 3 to 11 of the paper. A second table there lists the statements outside the numbered results.
* **Written arguments** are still required for the running-time statements. The literature and historical comparisons are not part of the formal development.

## 1. From arbitrary ballots to the comparison class

Use the order ABC, ACB, BAC, BCA, CAB, CBA for all six-tuples. On a count tuple $(a,b,c,d,f,g)$ the favorite counts are $(a+b,c+d,f+g)$. The middle counts are $(c+f,a+g,b+d)$. The A versus B, A versus C, and B versus C supports are $(a+b+f,a+b+c,a+c+d)$. Utilities use unit range, so the middle utility is allowed anywhere in $[0,1]$. Ties of utilities are allowed, with a strict reported order. If only strict utilities are used, take limits for the prefix tests.

**Why the orbit input exists.** For each relabeling of the candidates and voters, apply the labeled rule and undo the candidate labels. Use every such relabeling once, with uniform positive weights. For fixed A, a swap of the other names on a ballot with A first leaves its probability unchanged by the favorite test in both directions. With A last the same follows by testing the common top two. Sort a reference list in block order BAC, ABC, ACB, BCA, CBA, CAB before applying the voter permutation. For each relabeling $i$ its A score is then $T_i(t,c,f)$, with $t=a+b$, independent of the two splits $a,b$ and $d,g$. Varying the splits changes only an adjacent block boundary within one of these pairs. This block order is used in this argument only.

For the same fixed tuple, relabel B as the focal candidate with A as the first rival, and permute voter slots to restore the block order. Do the same for C with A as first rival, so its two second-place counts are $b,d$. The sorting permutations can depend on the tuple. Choose any fixed matching of occurrences within each order. Composition with each fixed permutation is a bijection of the full relabeling set. These are the two permutations of [Panel](lean/Orbit.lean). Swapping the rival names likewise gives `Orbit.reverse`. Normalization and the A prefix test apply before averaging. A chain changing BAC to ABC gives `top` and the stronger `upper` of [LP.ofOrbit](lean/GridLP.lean). At A bottom versus middle, the chain CBA to CAB gives `raise` by the top-two comparison. This supplies [Orbit](lean/Orbit.lean) without assuming that any individual rule is anonymous or neutral. [exists_orbit](lean/ThreeOrbit.lean) proves this construction in Lean from any strategyproof rule on labeled ballots.

**Scale and normalization.** Scores in Lean are 19 times probabilities. [Orbit.symmetric](lean/Orbit.lean) averages the panel and reindexes the two other scores. [Balanced.shift and formula](lean/Anonymous.lean) use two equal changes in B's probability to split the A table. The centered grid response is $G_j=Q(0,0,j)-(Q(0,0,0)+Q(0,0,n))/2$ in scaled units. The residual depends just on first counts and is affine by the constant-sum identity. For $n>0$, put $x=8j/n-4$, $G(x)=G_j$ and $U=19\alpha$. [Balanced.lift and Symmetric.contest](lean/Necessary.lean) use zero off that grid and prove [Contest](lean/WelfareTests.lean), including oddness, lower swaps, unanimity, aggregate upper swap and welfare on genuine count profiles. `Contest` is a necessary comparison class. Its aggregate upper swap would not suffice for the exact finite program.

**Section 9.** [all_utilities](lean/TruthfulRule.lean) proves the reduction to the endpoint of the middle-utility interval, and [Rank.upper and equality](lean/RankDual.lean) give the bound $10-6\sqrt 2$ and the equality example in the dual. The minimax and rational-approximation steps are in Section 9.1. Position counts here mean one-candidate marginals. The two-table model adds the sums of pairwise comparisons. With three names the extra table recovers each ballot frequency by subtraction. A result for joint positions of two names does not follow for general numbers of candidates.

[profile_bounds](lean/Paper.lean) uses [Contest.eight and five_profiles](lean/VotingWitness.lean). The five weighted inequalities give welfare at most $176097230086/278820650505$ at 1,536 voters. See [tests/three.py](tests/three.py) for explicit multipliers and independent enumeration. [Eight.table](lean/EightVoters.lean) uses the clipped adjustment $\min(10,\max(0,2j-3))$ and [EightMenus](lean/EightMenus.lean) uses short lists for 9, 12 and 15 tickets. The four kernel reductions and [Eight.classify](lean/EightTickets.lean) supply the base sizes and pooling argument. For distortion $3/2$ with rank counts at eight voters, a positive ticket count works exactly when divisible by 3 and at least 9. For distortion $19/12$ with truthfulness the requirement is divisibility by 38. In the truthful case each A ticket count is 10 plus A first count, plus the adjustment on AB minus that on CA. This is 38 times the clipped-rule probability since the adjustments on opposite counts sum to ten. [tests/tickets.py](tests/tickets.py) checks all 1,287 profiles and the 28,512 ordered reports over seven-voter backgrounds.

[Contest.binding](lean/TicketObstruction.lean) forces zero slack in the average at $12/19$. [Orbit.bind and denominator](lean/Binding.lean) establish the mean identity and force equality at every relabeling, including the identity. The equality $19(5i+j+3k)=60m$ and $i+j+k=m$ imply $38\mid m$ for the original ticket counts. The mean lottery need not use that denominator.


## 2. Exact rules at each electorate size

[Three.LP.Feasible](lean/GridLP.lean) is Proposition 19 in **probability units**. The lookup table $g_j$ is odd under $j\mapsto n-j$, with zero at an even center. Given $n>0$, $T$ as above and the extra adjacent upper inequalities, [ofOrbit](lean/GridLP.lean) proves necessity. Lean also proves mass one and both step signs. To obtain sufficiency, first raise any name from last on every ballot, preserving the relative order of the other names. The starting probability is $(1-\alpha)/3-2g_n$ and the step signs give nonnegativity. More generally the third name's probability is unchanged at a swap. Removing inversions toward the voter's true order transfers mass toward the preferred name each time. Oddness and the bottom and upper bounds imply $0\le g_n\le1/4$ and $-2g_n\le\alpha\le1-6g_n$. Restricting the objective to $[0,1]$ now gives the compact rational polytope of the written vertex argument.

[tests/finite.json](tests/finite.json) stores rational strings in the order $\alpha,g_{\lfloor n/2\rfloor+1},\ldots,g_n,\rho$. Prepend a constant one. The dual lists a key and a positive rational weight for each used row. In [tests/finite.py](tests/finite.py) the row names are <code>bottom</code> for $1-\alpha-6g_n$, <code>lower j</code> for $n(g_{j+1}-g_j)$ and <code>upper j</code> for the latter plus $\alpha$, where $0\le j<n$. A tuple selects the A comparison. If $f,j,k$ are the three first counts and $t$ the number putting A first or second, this is

$$
3n\big[(p_A-\rho)t+p_B j+p_C k\big]\ge0.
$$

The multiplier is $3n^2$ if all counts inside the brackets are replaced with shares. Every entry is integral after expanding against the unknowns. The program enumerates all $\binom{n+5}5$ count profiles and $2n+1$ other rows. It verifies the primal by clearing denominators. The weighted dual rows must sum to exactly $\rho_n-\rho$, coefficient by coefficient. These two checks prove equality by weak duality alone.

**Eight voters.** Run `python3 -B verify.py example`. Read the first line as size, welfare, distortion, number of rows and dual support. The data give $(4/19,49/988,83/988,103/988,5/38,12/19)$. The profile $(0,0,4,0,4,0)$ gives the row $128-32\alpha-192\rho$. The profile $(4,0,1,0,0,3)$ gives $72+18\alpha-120\rho$. In the data the second row uses $(0,4,0,3,1,0)$, which just exchanges B and C. The weights $3/1216$ and $1/228$ give $12/19-\rho$. The primal need not be the clipped 38-ticket rule to prove this optimum.

[tests/finite_direct.py](tests/finite_direct.py) independently uses permutations to calculate the probabilities and all three comparison gaps, recursive compositions for coverage and tests on basis vectors for the dual identity. It compares the table of 24 values copied from the paper. The first verifier checks multiplier signs and valid keys. Together they check 593,774 profiles and 1,781,322 welfare comparisons in the three-name pass. See [finite.log](records/finite.log) and [finite_direct.log](records/finite_direct.log). [tests/find_finite.py](tests/find_finite.py) is an optional search using SciPy and SymPy. It can overwrite the data and should only be used in a disposable copy. No search result or solver status is trusted by the proof.

## 3. From polynomial signs to the guide tests

The welfare comparison now uses masses $8/n$ per voter and scores $19p$. The three support margins $v,l,r$ are the AB, AC and BC support masses minus four. The A comparison uses a target score $12-e/6$. Thus the welfare fraction is $(12-e/6)/19$ and distortion is its reciprocal.

[BallotOperator](lean/BallotOperator.lean) defines the parent domain $X=[0,1.1]$, the two choices, their costs and the infimum. D uses $y\in[.8,1.1]$ for every parent $x$. J uses $v\in[0,.18]$ and $l\in[.65,.8]$ only when $x\ge.84$. Their gaps are the cost minus the parent value, multiplied by $4-x$ and $4+v-2x$ respectively. [BallotInfimum](lean/BallotInfimum.lean), [FeeBounds](lean/FeeBounds.lean) and [ResponseFixedPoint](lean/ResponseFixedPoint.lean) prove the bounded fixed point using the weighted sup norm with weights $.24$ on $[0,.18]$, $.41$ on $[.65,.8]$, and one elsewhere in $X$. Contraction by $.93$ uses absolute coefficients, including for $4y+x-4<0$. The discrete topology on the domain allows every bounded function. No assertion of Euclidean continuity is needed here.

**Concrete guide.** Put $e_0=.00015139814827$, $p=.639221998607$, $q=.90165299595258$. All decimals in these tests denote rationals. Read the lists in [tests/approx.py](tests/approx.py) as coefficients of increasing degree divided by $10^{15}$. The expansions A, B, C are around $0,.8,1$. The real function $P$ is A on $[0,p]$, B on $(p,q]$ and C on $(q,1.1]$. Values outside $X$ are immaterial. The two D trials R and S use RA and RB about $0,.8$ for the C and B **child** branches respectively. The J trial uses V and L about 1. The trial outputs may lie outside the feasible set when used for lower bounds.

[tests/poly.py](tests/poly.py) tests signs after substituting $(a+bt)/(1+t)$ and clearing the positive denominator on $t\ge0$. Nonnegative coefficients suffice, with the endpoint $b$ given by the leading homogeneous coefficient or by continuity. Subdivision sharpens this test. [tests/cert.py](tests/cert.py) checks trial values, first and second derivatives, endpoint compatibility, branch exclusions and the local ranges. [tests/tubes.py](tests/tubes.py) adds strict separation from $q$ for R on $[0,p]$, extended derivative bounds and guarded gains on nine intervals, with 18 nonempty pieces. [tests/second.py](tests/second.py) starts from the same coefficient lists. It forms the cost directly from the four masses $4+v,l-v,r-l,4-r$ on $b=z=0$ and uses SymPy rational polynomials. For a polynomial at the midpoint plus the half-width times $t$, its constant coefficient must dominate the sum of absolute nonconstant coefficients on $|t|\le1$. Bisection yields the [138 sign tests and 197 passing leaves](records/second.log). This second path checks the guide inputs. Extra estimates for the fast rule in the paper may still use the first path.


### The real inputs after the sign tests

[Tests](lean/ChartData.lean) extends [Active](lean/Opposite.lean), [Core](lean/Optimizer.lean) and [Guide](lean/GuideBridge.lean). Its numerical conditions involve $P$ alone. Here is how the Python tests supply the real inequalities. The Lean proofs described below follow the same steps, including the Taylor bounds.

1. Direct bounds give $P(0)=0$, range $[-.001,1.99]$, range $[.01,1.99]$ on each of the four cells below, and $P(1.1)\le1.8629$. At $.18$ use the upper bound $.2599$. At $.65,.75,.8,.84,.9,1.1$ use the lower bounds $1.0601,1.27+10^{-8},1.38+10^{-8},1.4701,1.61+10^{-8},1.8601$.
2. Write $\eta=10^{-12}$, $\gamma=10^{-7}$. For D the extended child polynomials B on $[.8,.925]$ and C on $[.84,1.1]$ give gap curvature at least eight. The parent dependence in the curvature is affine. A trial has gap at least $-\eta$ and absolute derivative at most $\gamma$. At distance $u$ the gap is thus at least $3u^2-\eta-\gamma^2/4$. For B when $x\le.47$, nonpositive slope at $q$ and convexity give the bound $10^{-4}$ instead. The feasible trial R on $[0,p]$ and S on $(p,q]$ give upper bounds $\eta$. The strict separation of R from $q$ matters at a branch break.
3. For J first replace the parent by C throughout. On the extended rectangle $[-.04,.18]\times[.65,.81]$ the Hessian in Appendix A has diagonal entries above $5.9$ and off-diagonal of magnitude below $2.01$. It dominates $3I$. Each trial partial derivative has magnitude at most $\gamma$. For $x\ge.89$ the absolute trial gap is at most $\eta$. If $x\le q$ restore the actual parent at the **feasible** argument by adding $(4+v-2x)(C-B)(x)\ge-2.5\eta/4$. At Euclidean distance $u$ the lower bound is $u^2-2\eta-\gamma^2$, and retaining the sharper constant $-(1+2.5/4)\eta-\gamma^2$ gives the required $-2\eta$. Below $.89$ the trial error is at most $\gamma$ and the correction at least $.01\cdot1.8$. The J trial is feasible for $x>q$ and supplies the remaining upper bounds. This gives the two gap inequalities of Guide, **before division**.
4. To obtain [Window](lean/GuideBridge.lean), suppose the gap is at most $10^{-7}$. The preceding bounds give distances $<.0002$ in D and $<.0004$ in J. Trial exclusions by $10^{-4}$ rule out D on C for $x\ge.69$ and D on B for $x\ge.903$. The correction using $C-B\ge10^{-4}$ excludes J through $.90$. Hence R for $x\le.09$ lies in $[.992,1.008]$ whenever it is the trial to use, with $R(0)\in[1.006,1.007]$. For $x\in[.69,.90]$, S lies in $[.85,.89]$. On the fourth cell the J trials lie in $[.064,.084]\times[.713,.728]$. These ranges leave at least $.001$ at both ends of the required child intervals, including $[1,1.01]$ at zero.
5. [Tube](lean/Rates.lean) requires both signed tests $N-LD_x,UD_x-N\ge.0002$ for those same near actions. Here $N$ is the gain with parent response held fixed and $D_x$ is the denominator. In D the trial bound is $.001$ and the displacement costs at most $(.501+2.6)\cdot.0002$. In J the bound is $.004$ and the cost at most $(1+e_0/4+1.5+4+2.3)\cdot.0004$. These comparisons use the extended derivative tests and include variation in the denominator. The table gives all Tube arguments.

| Parent interval | $[L,U]$ | Required child when restricted |
| --- | --- | --- |
| $[.05,.09]$ | $[1.30,1.45]$ | D in cell 4 |
| $[.69,.76]$ | $[2,2.3]$ | D in cell 3 |
| $[.84,.90]$ | $[2.2,2.5]$ | D in cell 3 |
| $[.99,1.02]$ | $[1.05,1.4]$ | J in cells 1 and 2 |
| $[0,1.1]$ | $[0,4]$ | |
| $[0,.004]$ | $[1.30,1.36]$ | |
| $[.75,.90]$ | $[2.1,2.45]$ | |
| $[.90,1.1]$ | $[1,2.45]$ | |
| $[.903,1.1]$ | $[1,1.42]$ | |

### The same tests inside Lean

[CertPoly](lean/CertPoly.lean) represents a polynomial by integers over a power of ten. [Dec.nn](lean/CertPoly.lean) computes its coefficients on an interval in homogeneous coordinates, as in [tests/poly.py](tests/poly.py), and `nn_sound` proves that nonnegative coefficients give a nonnegative polynomial. [CertData](lean/CertData.lean) contains the lists of [tests/approx.py](tests/approx.py) and eight rounded compositions, such as B at the trial S. `near_sound` proves that each rounding error is at most $10^{-16}$. With these compositions every sign test has degree at most 31 and needs no subdivision. [CertStep](lean/CertStep.lean) proves the expansions of the two gaps around a trial choice, with the constants $2.7$ and $1.5$ in place of the curvature bounds of points 2 and 3. [guide](lean/CertGuide.lean) proves `Guide P`, and [tests](lean/CertTubes.lean) proves `Tests P` with the table of slopes above.

### What Lean derives from Tests

[Guide.residual and near_action](lean/GuideBridge.lean) derive the weighted $3\cdot10^{-12}$ residual and transfer approximate minimizing actions to the window. [ResponseStability](lean/ResponseStability.lean) gives error at most $10^{-8}$ throughout the parameter interval $I=[e_0-10^{-10},e_0+10^{-10}]$. [Tube.rates](lean/Rates.lean) proves secant bounds by comparing near actions on short steps, then subdividing. At the menu jump J is excluded. [Guide.certificate](lean/Contacts.lean) now uses compactness to obtain actual contacts. [Located.order and slope](lean/ResponseSlope.lean) use the positive coefficients on the restricted cells and the zero parent. [Certificate.unique and enclosure](lean/TruthOptimum.lean) prove that exactly one $e_*\in I$ has $H_{e_*}(0)=0$ and give the strict interval $(1.5833366626955,1.5833366627000)$ for its distortion. [Core.response](lean/Optimizer.lean) supplies the truthful response extended with slope $.65$ up to 2, constant thereafter, and odd on negative arguments.


## 4. From corners to all real profiles

[Subdivision P](lean/Subdivision.lean) concerns exactly two boundary tests at each $e\in I$ for sorted margins $-4\le v\le l\le4$ and $-4\le r\le4$. Put $m=\max(0,l-r)$ and $M=\min(4+v,4-r)$ and require $m\le M$. [AllProfiles](lean/AllProfiles.lean) proves sufficiency for all profiles. In these coordinates the six masses are

$$
(4+v-b-z,\ b,\ l-v+z,\ r-l+b,\ z,\ 4-r-b-z).
$$

Thus $m\le b\le M$ and $0\le z\le M-b$. Slack is affine in $z$, then affine in $b$ on $z=M-b$. It suffices to check $z=0$ for all $b$ and the single point $b=m,z=M-m$.

**Two calculations.** [tests/boxes.py](tests/boxes.py) is the original cover. [tests/audit.py](tests/audit.py) reuses its partition, derives probabilities from ballot orders and [rechecks all 85,963 corner minima](records/replay.log) with fractions. For the full Subdivision input use [tests/cover.py](tests/cover.py), which has its own partition, responds directly from the coefficient lists and tests rounded secant slopes on every accepted regular box. The following are the [recorded results](records/cover.log). Each corner entry counts accepted **boxes**. Caching by corner data gives 69,900 distinct minimum calculations.

| $i$ | $j$ | diagonal flag | empty | tie | J | D | opposite | corners | splits |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 0 | 0 | 0 | 1646 | 0 | 0 | 37 | 0 | 685 | 640 |
| 0 | 0 | 1 | 2711 | 23 | 0 | 0 | 0 | 1268 | 2274 |
| 0 | 1 | 0 | 2864 | 0 | 77 | 361 | 53 | 4168 | 5795 |
| 0 | 1 | 1 | 5620 | 75 | 0 | 0 | 0 | 3586 | 7553 |
| 1 | 0 | 0 | 1863 | 0 | 0 | 29 | 0 | 2089 | 2253 |
| 1 | 0 | 1 | 3044 | 39 | 0 | 0 | 0 | 3512 | 4867 |
| 1 | 1 | 0 | 7953 | 0 | 0 | 58 | 148 | 6089 | 12520 |
| 1 | 1 | 1 | 2234 | 25 | 0 | 0 | 0 | 1093 | 1624 |

**Dictionary for the second cover.** All endpoints are integers in units of $1/S$ where $S=10^{14}$. The axes have cuts at zero and both signs of $p,.84,q,1.1,2,4$. Each of the eight cases starts with $12^3$ closed cubes or rectangular boxes. The index $i=0,1$ selects $m=0,l-r$ respectively. The index $j=0,1$ selects $M=4+v,4-r$. Flag zero takes $b=m+\tau(M-m)$, $z=0$, $0\le\tau\le1$. Use $\tau=0$ if $m=M$. Flag one takes $b=m,z=M-m$. The code discards only contradictions to $v\le l$, the two selected branches, or the necessary inequality $\max(0,l_{\min}-r_{\max})\le\min(4+v_{\max},4-r_{\min})$. Each split at a rounded-up interior midpoint retains both closed halves, choosing the last longest side. Traversing both children to completion covers the initial boxes, including faces and ties.

[Chart.tie](lean/Tie.lean) handles the small cube of radius $.004$ at flag one. At flag zero [Chart.second_wide](lean/Sides.lean) treats $v\in[0,.18],l\in[.65,.8],r\in[.84,1.2]$. For the D and opposite cases check $l\in[.75,1.1]$, $r\in[.8,1.1]$ and either $v\in[-1.1,0]$ or $v\in[0,.05]$ with $r$ in cell four. If $i=1$, $r\le l$. Otherwise [Guard](lean/Subdivision.lean) takes the upper endpoints $V,R$ of the first and third coordinates, their rounded responses $X,Y$, $a=.5$ for $V\le0$ or $.51$ for $V\ge0$, and $L=1.42$ when $l_{\min}\ge.903$, $2.45$ otherwise. The code compares $aV+X+Y+2RL+.0001$ with five after multiplying by $100S$. The allowance $10^{-8}$ between the proxy and rounded response covers the rounding errors. [Chart.diagonal](lean/Left.lean) and [Active.opposite](lean/Opposite.lean) use [midpoint identities](lean/Midpoint.lean), [curvature](lean/Curvature.lean) and the upper quadratic support from [Freeze](lean/Freeze.lean) to handle the two signs. Their hypotheses come from Tests. They do not require a computed derivative of the solution.

**Constructing Regular.** Hold the branch and $\tau$ fixed throughout each remaining box, even when the local affine formulas give $M<m$ or negative masses at a corner. Normalize each coordinate to $[0,1]$ and extend its affine parametrization to all reals. Use the [raw data](lean/Corner.lean)

$$
(f,j,k,t,V,L,R)=(4+v-z,r-v+b+z,4-r-b,4+l+z,V,L,R)
$$

with $V,L,R$ now the affine chords of the rounded proxy on the three axes. These seven entries define the function required in [Box](lean/Corner.lean). Along an axis of width $w$, the four mass increments have absolute value at most $w$. Substitute each unit coordinate direction at $\tau=0,1$ as in the manual cases in [tests/audit.py](tests/audit.py). The increments interpolate affinely in $\tau$. Only one response changes, by at most $2.51w$ from the direct test. Thus Direction and Axis hold even on extrapolated lines.

For corner evaluation the denominator is $D=2S$ to allow half steps. The integer outputs from the three scores represent $19p$ at scale $24D^2$. The returned comparison is $\Phi$ at scale $24D^3$. At flag zero the values $A,B,C$ at $\tau=0,1/2,1$ give a quadratic with leading term $Q=2(A+C-2B)\ge0$ and linear term $C-A-Q$. Use the smaller endpoint if the minimum is on the boundary, otherwise floor the stationary value. The floor rounds **down** also for negative numbers. At flag one there is just one value. Test both endpoints of $I$ since the expression for fixed $\tau$ is affine in $e$. The threshold is $24D^3(10^{-6}+5\sum w^2)$ using the three true widths. This yields the Box corner hypothesis for every $\tau,e$.

Use the odd, linearly continued guide of [proxy](lean/Subdivision.lean). Positive arguments are rounded down at scale $S$ before applying oddness, with up to two truncations on the linear extension. On one axis the guide differs from the polynomial of its piece only by possible endpoint jumps below $10^{-13}$. The second derivative bound $2.5$ gives chord error at most $2.5w^2/8$ within that piece. Adding the endpoint errors and $2/S$ proves the required $10^{-8}+2.5w^2/8$ bound in chord. This completes the written construction of Regular. Lean adds $10^{-8}$ for the actual fixed point by [Guide.extension](lean/Subdivision.lean). [Box.transfer](lean/Corner.lean) charges $2w^2$ on each axis and multiplies each response error by at most eight at the feasible point. The resulting loss is at most $48\cdot10^{-8}+4.5\sum w^2$. [Tests.edges](lean/Subdivision.lean) combines all branches into EdgeTests.

**The cover inside Lean.** [CoverDefs](lean/CoverDefs.lean) contains a third version of the cover. Coordinates and responses are integers in units of $10^{-10}$, and $p,q$ are replaced by $.6392219986$ and $.9016529960$. The function `cover` bisects a box until it is empty, lies in one of the regions above or passes the test at its eight corners. Along the segment of $b$ the comparison is a convex quadratic function with known values at both ends and a known leading coefficient, so `quad` tests its minimum exactly. The threshold is $1.1\cdot10^{-6}+5\sum w^2$ at one rounded value of $e$. The excess over $10^{-6}$ covers all of $I$. [seg_ends](lean/CoverResp.lean) proves the chord bounds for the rounded responses, [leaf_regular](lean/CoverSound.lean) constructs `Regular`, and [cover_sound](lean/CoverSound.lean) follows the bisection. The eight files `CoverRun*.lean` evaluate the cover in the Lean kernel, one for each choice of $i$, $j$ and the diagonal flag. Together they accept 24,481 boxes by corner tests and 933 in the special regions. [subdivision](lean/CoverMain.lean) combines them.


## 5. Finite comparison, attainment and approximation

[Grid.near and Grid.middle](lean/Electorate.lean) supply the mesh $h=4/n\le.001$, spacing $2h$ and a central margin $0\le d\le h$. The comparison uses $\pm d$ at a **single** rounded child. Only the grid points participate in the competing response. Genuine ballot counts on the four-order face follow by taking differences of ticks. [LocalData.support](lean/Freeze.lean), [ElectionQuadratic](lean/ElectionQuadratic.lean) and [ElectionRounding](lean/ElectionRounding.lean) bound the slack increase by $26h^2$ for D and $64h^2$ for J. The displacement and its opposite quarter displacement remain in range by the $.001$ buffer. Adding four times the second upper estimate cancels the unknown linear part.

The weights in [ElectionData](lean/ElectionData.lean) for this argument alone are $(.16,.225,1,1)$ on the four cells. [VotingCosts](lean/VotingCosts.lean) and [Compare.recurrence](lean/VotingTransfer.lean) give factor $.52$ with denominator times weight at least $.62$. [Compare.extract](lean/FiniteGuarantee.lean) gives [Evidence](lean/ElectionRate.lean) for $A=(19\alpha-4-e_*)_+$ and $R=19(\rho-\rho_*)$ when the competitor improves the target. The central comparisons and the two-order anchor give $A\le8h^2$ and $5R\le47.5h^2$. [electorate_bound](lean/FiniteGuarantee.lean) concludes $\rho\le\rho_*+8/n^2$ for $n\ge4000$. The bound makes no claim of a sharp finite coefficient. [Certificate.all_sizes](lean/TruthOptimum.lean) takes the consequence as $n$ grows. The separate rational subsequence proof in the paper is unnecessary for this implication.

For the reverse inequality use [Response.guarantee](lean/SharpRule.lean) at any nonnegative real masses summing to eight and [Response.truthful](lean/TruthfulRule.lean) with the ballot mass $8/n$. For the latter orient the sincere order ABC. A deviation contributes that much to exactly one first count and to each pair it ranks forward, and zero to the other counts. These inputs obey the weaker inequalities in the Lean statement. [Paper](lean/Paper.lean) collects the quantified comparisons. This determines a uniform guarantee even for separately optimized rules at every size.

[tests/rule.py](tests/rule.py) is a **different, approximate rule** using $e_0$ and the translated guide. The jumps at $p,q$ are removed, preserving monotonicity, and the total translation is below $2\cdot10^{-13}$. Each probability changes by less than $1.1\cdot10^{-9}$ from the optimal rule. Summing the three welfare errors gives distortion below $1.583336672$ by Appendix A. [explicit_rule](lean/Explicit.lean) proves these statements in Lean for the same rule, and [explicit_rational](lean/GridSolve.lean) proves that the formula of the program gives rational probabilities. The exact-arithmetic comparisons in the file check the bound independently. The three printed floating-point examples and the swap tests in the replay are diagnostics.

## 6. Other calculations and limitations

The following are the root-relative locations for Section 13, including the programs called from the supporting group. The [record](records/supporting.log) contains their output. No Lean theorem uses these outputs. The asymptotic results of Sections 3 to 11 have separate Lean proofs, listed in [Section 7](#7-results-for-any-number-of-candidates).

* [tests/checks/ratios.py](tests/checks/ratios.py) brackets the constant $C$ with 160 steps, caps $1/j$ and terminal values $0,1/322$. It checks $2\sqrt C$ by squaring and brackets the common truthful factor between $1.34383420067599$ and $1.34383420067600$ by bounding the positive local maximum of the cubic in the uniform weight. The group examples and 18,564 finite grid lists test the construction.
* [tests/checks/all_powers.py](tests/checks/all_powers.py) implements the all-powers upper comparisons. Slopes are in units of $2^{-50}$ and objectives in units of $1/(2^{50}Q)$. The transition at $i$ is the maximum over $k\ge i$ of the continuation at $k$ plus $(k-i)$ times the slope at $k$. The ordered hull drops a line only when its intersection order makes it redundant. The high-share pass uses $Q=8192$, indices through $5Q/4$ and a tail at position 16. Its three tests give $<.2687$ for low $X_2$, $<.265$ for high $X_1$ and $<.155$ when starting at two. The low-share pass uses $Q=1024$, positions 2 through 1,281 and 512 intervals in the power parameter. It rounds continuations down for the lower bound on the individual value, reciprocal square roots up for the target, and rewards up in the maximum. Both passes add $5/(4Q)$ for rounding the cumulative choices. The fourth bound is $<.2688$. The rational comparison for the surviving value gives $.26889709<V_1<.26889710$. The displayed numerical multiplier uses rounded printing. The small random test compares the hull to direct enumeration.
* [tests/checks/norm_tables.py](tests/checks/norm_tables.py) checks corrected one-name positions and head-to-head totals on examples with 7, 8, 10 and 12 candidates and tests 1,431 price dualities. [tests/checks/norm_general.py](tests/checks/norm_general.py) uses a 180-step recursion rounded outwards in units of $10^{-23}$ and directed square-root bounds to enclose the plateau and transition in Corollary 23. Its 120 stationarity and rounding examples are finite tests.
* [tests/examples/ratio_voting.py](tests/examples/ratio_voting.py) illustrates lottery construction via a numerical LP. Its output can depend on the solver and has no role in the proof.
* [tests/reject.py](tests/reject.py) deliberately corrupts a primal value, the sign and normalization of a dual weight and a profile size. It also tests a polynomial negative only in the interior, an invalid trial range and a concave corner interpolation. The [record](records/reject.log) shows all seven rejections. Passing these tests does not rule out implementation errors.

Use the mathematical definitions in the paper if notation differs. The computation-to-real implications above are part of the written argument. The numerical certificate files were checked using exact integer or rational arithmetic where indicated. The [axiom log](records/lean.log) reports dependencies for selected declarations, with only propositional extensionality, classical choice and quotient soundness permitted.

## 7. Results for any number of candidates

These modules start from the definitions of Section 2 of the paper. A [Profile](lean/FullModel.lean) is a list of labeled strict rankings, a `Rule` gives a function to the reals for every electorate size and profile, and `Rule.Valid` says that every value is a lottery. `Admissible D P u` says that every utility vector lies in the domain `D` and is weakly decreasing along its ballot, so ties are allowed. `distortion f D` is the supremum over all electorate sizes, profiles and admissible utilities, as an extended nonnegative real. `optimal D` is the infimum over valid rules, and `optimalIn C D` the infimum over the valid rules in a class `C`. The classes are [TableRule](lean/TableModel.lean) (the position matrix and all head-to-head totals), [ScoreRule](lean/ScoreRule.lean) (fixed nonincreasing rank scores) and [Truthful](lean/ScoreRule.lean) (no gain in expected utility for any single voter). [Between C](lean/SPCredit.lean) says that a class contains the score rules and that every member is truthful on a domain with all prefixes or sees only the two tables.

| Paper | Lean |
| --- | --- |
| Theorem 1, first row, and the constants (1) | [unit_sum_leading](lean/FullSum.lean), [unit_range_leading](lean/FullBoth.lean), [expConst_digits, kappa_digits](lean/Weights.lean) |
| Theorem 1, second row | [restricted_unit_sum, restricted_unit_range](lean/SPTable.lean) |
| Theorem 2 | [one_rule, one_rule_leading](lean/FullBoth.lean), [restricted_pair, common_relaxation](lean/SPMain.lean) |
| Theorem 3 | the statements for `Between C` in [SPMain](lean/SPMain.lean) and [SPTable](lean/SPTable.lean) |
| Lemmas 4 to 6, Theorem 7 | [sufficient, best_mass](lean/FullLottery.lean), [capValue_isGreatest, capValue_truncate](lean/FullList.lean), [candidate_groups](lean/FullGroups.lean), [rank_caps](lean/FullCaps.lean) |
| Propositions 8, 9 and 11, Lemma 10 | [unit_sum_optimal](lean/FullSum.lean), [unit_range_optimal](lean/FullRange.lean), [portfolio, no_wide_rule](lean/FullPortfolio.lean), [tail_inequality](lean/FullTail.lean) |
| Theorem 12 | [restricted_frontier](lean/SPMain.lean) |
| Theorem 13 | [short_sum](lean/ShortBallots.lean), [short_range](lean/ShortRangeLimit.lean), [short_sum_leading, short_range_leading](lean/ShortLeading.lean) |
| Theorem 14, Corollary 15 | [same_frontier](lean/SameFrontier.lean), [power_norms](lean/PowerFrontier.lean), [power_optimal](lean/SPTable.lean) |
| Theorem 16 | [unknown_power](lean/AnyPower.lean) |
| The two uniform estimates (23) in the proof of Theorem 16 | [singleTarget_bound, singleTarget_asymptotic](lean/SingleConst.lean), [known_power_target, known_power_uniform](lean/KnownPower.lean) |
| Theorem 17 and Corollary 18 | [three_all](lean/ThreeRanks.lean), [separation, tickets_truthful](lean/ThreeTickets.lean), [eight_all, tickets_all](lean/ThreeEight.lean), [truthful_value](lean/ThreeExact.lean) |
| Theorems 24 and 27 | [exact_value, finite_rate](lean/CoverMain.lean) |
| Proposition 19 and the table of finite values | [finite_program](lean/ThreeProgram.lean), [finite_maximizer](lean/ThreeRational.lean), [finite_table](lean/ThreeTable.lean) |
| Theorem 20 and its formula for one norm | [full_norm](lean/NormFrontier.lean), [mixValue_single](lean/NormOne.lean) |
| Theorem 21 | [full_price, two_powers_lower, allPowersConst_formula](lean/FullPrice.lean), [allPowersConst_digits](lean/LastDigits.lean) |
| The bounds (32) and (33), the table of finite bounds and the step for every share in the proof of Theorem 21 | [low_check, high_checks, high_table, high_mixture](lean/HighValue.lean) |
| Theorem 14 when each voter may use a different norm (Section 11) | [mixed_frontier](lean/MixedNorms.lean) |
| Theorem 22 | [arbitrary_norms, arbitrary_norms_power](lean/GenFamily.lean) |
| The formula of Theorem 22 for one scenario, and the example $\sqrt{2m}$ | [genValue_one](lean/GenSingle.lean), [one_scenario, own_power](lean/GenOne.lean) |
| Corollary 23 | [top_norm, top_norm_constant](lean/TopLimit.lean), [topConst_attained](lean/TopConst.lean), [topF_formula](lean/TopList.lean) |

The following statements appear in the text or in Appendix A outside the numbered results.

| Paper | Lean |
| --- | --- |
| Section 2, strategyproofness through prefixes in every domain that contains a multiple of each proper prefix | [truthful_of_ordinal, truthful_iff, truthful_domains](lean/Strategy.lean) |
| Section 2, strict utilities give the same distortion | [strict_utilities](lean/Strategy.lean) |
| Section 4, the limiting list, its first two entries and the loss of every fixed truncation | [limitWeight_attains, limitWeight_strict, limitWeight_digits, truncation_strict](lean/Weights.lean) |
| Section 3, budgets on total utility and their two ends | [budget_optimal, budget_ends, uniform_list](lean/Budgets.lean) |
| Section 6, the common relaxation $1.3438342\ldots$ and the critical share | [common_iff, critShare_max, common_threshold](lean/Endpoints.lean) |
| The curve and the point in the figure of Section 1 | [frontier_curve, figure_digits](lean/LastDigits.lean) |
| Section 9, no bounded number of fair bits suffices | [no_bits](lean/Budgets.lean) |
| Section 9, the displayed digits and the gap found by five profiles | [three_digits](lean/Endpoints.lean) |
| Section 10, the optimal cost for a power near one and for a fixed power | [value_change, optimal_change, near_one_better, fixed_power](lean/NearOne.lean) |
| Section 11, the prices at the two endpoints | [normPrice_convex, normPrice_endpoints](lean/Endpoints.lean) |
| Section 11, the inequality for the scalar minimization | [finite_branch](lean/GenBranch.lean) |
| Appendix A, the explicit rule of `rule.py` with its distortion and its distance from the optimal rule | [explicit_rule](lean/Explicit.lean), [explicit_rational](lean/GridSolve.lean) |
| Appendix A, the error of the grid iteration and of the computed root | [Grid.contract, Grid.loss, Grid.error, Grid.converged, root_interval, Grid.root](lean/GridSolve.lean) |

**Scope.** Nine points matter when comparing the statements.

1. `truthful_value` has the hypotheses `Tests P` and `Subdivision P` of Sections 3 and 4 above. `exact_value` applies it to the concrete guide, for which both are proved. No other result in the table has a numerical hypothesis. The finite values for 1 through 24 voters are checked by the Lean kernel from the lists in [tests/finite.json](tests/finite.json), without native code.
2. `same_frontier` is uniform over families of norms that depend on the number of candidates. The hypothesis `Attained` says that the largest price at each rank is attained, which holds for every finite family. `mixed_frontier` has the same hypothesis for the individual norms of all collections.
3. `short_sum` and `short_range` hold for all ballot lengths from one to the number of candidates at once. The factor tends to one uniformly in the length. Truthfulness is needed only on a domain that contains a multiple of every proper prefix.
4. The proof of `unknown_power` differs from the paper. It bounds the least total price directly for three ranges of the exponent, with targets that are explicit in the exponent. The two estimates that the paper uses at this point are proved separately. `singleTarget` is the quantity $c_m(q)$ and `powerBest (1 - q)` is $c(q)$. `known_power_uniform` states what they mean for the optimal strategyproof distortion with a known power.
5. `full_norm` is uniform over finite families of norms that depend on the number of candidates. The two reference ranks are `shortLen` and `longLen`, and `mixValue` is the quantity $W_m$ of the paper. `full_price` concerns all powers from one to infinity at once. It passes from finite families to all powers by compactness of the set of rules (`compact_family`).
6. The proofs of the numerical bounds in Theorem 21 differ from the paper, which uses grid calculations. [envelope_first and envelope_second](lean/EnvelopeList.lean) prove the bounds for the critical list by hand, and `high_checks` derives (33) with the exact value of the first list. [low_bound](lean/LowBound.lean) proves the bound for lists without a frequent favorite from integer tables in [LowData](lean/LowData.lean). The three bounds of `high_table` use the tables in [HighData](lean/HighData.lean). The tables are computed when these files are compiled. [LowCheck](lean/LowCheck.lean) and [HighCheck](lean/HighCheck.lean) test them in the Lean kernel, so the program that made the tables is not trusted. `low_check` states (32) for the supremum itself. It gives $\le.267$, which is stronger than the bound $<.2688$ of the paper.
7. `arbitrary_norms` concerns the exact least cost over all rules, for any family of scenarios, finite or not, that may depend on the number of candidates. A scenario is a nonempty set of norms, a choice between the domains with and without a zero last utility, and a target in $(0,1]$. `normValue` is the quantity $U_m$ of the paper. The numbers of active scenarios, positive steps and types are bounded by $R$, $R$ and $4R+1$, for any $R$ that tends to infinity with $R^2=o(\sqrt m)$. `arbitrary_norms_power` takes $R=\lfloor m^{\theta}\rfloor$ with $0<\theta<1/4$. The lower bound uses only utilities that are constant on a proper prefix and zero elsewhere.
8. `top_norm` holds for every sequence of cutoffs $k$ with $k/\sqrt m\to\rho>0$. `topConst` is the minimum in Corollary 23, `topF` is the function $F$, `secondConst` is $D$ and `critCut` is $\rho_*$. The proof bounds the formula for one scenario directly from both sides, without passing to subsequences.
9. The statements that an optimal rule can be computed in polynomial time are not formalized.
