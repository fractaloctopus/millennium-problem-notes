# A prime-peak test for zeta zeros
## Riemann Hypothesis
Abstract. If a prime-counting error reaches a local maximum, how much can I tell about the next two readings? I keep the peak fixed and change the count. At p = 17 the original margin and a new score have opposite signs. I derive a bound on their difference and give a sufficient condition for the Riemann hypothesis. I separate the measured history from the later prime sum. The argument still requires a bound at all sufficiently late peaks.
### 01 | How I choose the peak
Use natural logarithms. Let θ(t) sum log q over primes q ≤ t. Let ψ(t) sum log q for each prime power q^k ≤ t, k ≥ 1. For a positive integer n and either counting function A, define
= V_A(n) = Σ_{j=n}^{2n−1} [A(j) − j] / [j(j+1)] + 1/(16n²).
Write V = V_θ. A peak is an integer p ≥ 2 with V(p) at least as large as both adjacent values. Let x = ⌈5p/4⌉ and y = ⌈3p/2⌉ and define
= M_A(p) = [2V_A(x) + V_A(y)]/3 − V_A(p).
The two quantities to compare are L = √p M_ψ and E = √p (M_ψ − M_θ). I call their difference L − E = √p M_θ the original prime-only margin. Both are sampled at the same peaks of V.
! Conditional proposition. | If L(p) ≥ −1/16 at every sufficiently large peak of V, then every nontrivial zero of the Riemann zeta function has real part 1/2.
Put a_j = θ(j) − θ(j − 1) and S_n = 2n(n+1)[V(n+1) − V(n)]. Cancelling the overlapping sums and using a_{2n} = 0 for n ≥ 2 gives
= S_n − S_{n−1} = −2a_n + n a_{2n−1}/(2n−1) + n a_{2n+1}/(2n+1)
= + 3/[4(n²−1)(4n²−1)].
A composite index gives a strictly positive jump. Since a peak requires S_{n−1} ≥ 0 ≥ S_n, every peak is prime. The endpoint p = 2 is prime already.
### 02 | A peak that cannot rise again
The prime number theorem gives θ(t)/t → 1 [2]. Bounding the error relative to j uniformly over n ≤ j < 2n shows V(n) → 0. Suppose V takes both signs arbitrarily late. Choose a negative reading after any proposed cutoff, then a positive one. The maximum from the negative reading onward exists since the distant tail falls below the chosen positive value.
Take the last occurrence p of that maximum. It has a left neighbor in the chosen tail, and every later reading is strictly smaller. Thus p is a peak with M_θ(p) < 0. I will show that the proposed bound forces the opposite sign and that a zero off the critical line would force both signs arbitrarily late.
---
# What prime powers contribute
### 03 | The correction has a limiting size
The weight 1/[j(j+1)] is exactly the integral of t^{−2} over [j,j+1]. Replacing θ by ψ therefore adds a sum of integrals. Its leading term comes from squares.
= V_ψ(n) − V(n) = ∫_{n}^{2n} Σ_{k≥2} θ(t^{1/k}) dt/t².
By the prime number theorem, the k = 2 term is asymptotic to α/√n, with α = 2(1 − 1/√2). For k ≥ 3 use θ(u) ≤ Cu and at most log₂(2n) terms. Their total is O(n^{−2/3} log n). Since x/p and y/p tend to 5/4 and 3/2, respectively, I get
= E(p) → −c,     c = α [1 − (2√(4/5) + √(2/3))/3].
Squaring shows that √(1/2), √(4/5) and √(2/3) are strictly below 0.71, 0.90 and 0.82. Hence c > 551/7500 > 1/16. At all sufficiently large peaks the proposed lower bound would give L ≥ −1/16 > E, so M_θ > 0. This excludes the last maximum constructed in §2.
### 04 | Where the numerical threshold came from
I chose the threshold after looking at the first data [4]. At the 14,869 retained peaks with 100 ≤ p ≤ 100,000,000 the largest recorded E lay below the threshold and the smallest L lay above it. The extrema occurred at different indices.
@ separator
: Figure 1. The two inner extremes in the saved intervals flank −1/16. Each dot identifies one extremum. The horizontal line is a scale, not a fitted distribution.
The extra condition E < −1/16 failed at 5, 7, 13, 17, 19, 73 and 83. L cleared its own threshold and the prime-only margin was positive at all seven. This is why the quantifier in the proposition starts at an unspecified sufficiently large index.
---
# Why an off-line zero would matter
### 05 | A transform that retains integer sampling
For real x ≥ 1 put F(x) = ∫_{x}^{2x} [θ(t) − ⌊t⌋] dt/t² + 1/(16x²) and f(x) = V(⌊x⌋). Rounding x down moves each endpoint by less than two. The integrand is O(1/t), so f − F = O(1/x). Its transform A(s) = ∫₁^∞ (f − F)x^{−s} dx is holomorphic for Re s > 0 by local uniform domination.
Let W(s) = ∫₁² u^{s−2} du = (2^{s−1} − 1)/(s − 1), with W(1) = log 2. Write P(s) = Σ_{q prime} (log q)q^{−s}. For Re s > 1, absolute convergence permits reversing the integrations. The resulting identity is
= ∫₁^∞ f(x)x^{−s} dx = W(s)[P(s) − ζ(s)]/s
= + [W(s) − 1/2]/s + 1/[16(s+1)] + A(s).
Indeed, integrating x from t/2 to t gives t^{1−s}W(s). Each unit jump in the step functions contributes its location to the power −s divided by s. For 1 ≤ t < 2 the numerator θ(t) − ⌊t⌋ equals −1 almost everywhere. Restricting x to x ≥ 1 removes this negative contribution on t/2 ≤ x < 1, adding the second term above. This accounts for the lower endpoint.
### 06 | Persistence of a nonreal pole
Logarithmic differentiation of the Euler product [3] gives
= P(s) = −ζ′(s)/ζ(s) − Σ_{q prime, k≥2} (log q)q^{−ks}.
The double sum converges locally uniformly for Re s > 1/2 by comparison with Σ_{n≥2} (log n)n^{−2σ}/(1 − 2^{−σ}) on Re s ≥ σ > 1/2. At s = 1 the residues of −ζ′/ζ and ζ cancel. Between 1/2 and 1, the positive alternating zeta sum and the negative factor 1 − 2^{1−s} exclude a real zero. Above 1 the Euler product is nonzero.
If RH fails, symmetry and the zero-free boundary give a zero ρ with 1/2 < Re ρ < 1 [1, 3]. For multiplicity m this produces residue −mW(ρ)/ρ. It is nonzero since |2^{ρ−1}| < 1. All other terms are regular there. The transform thus has a nonreal pole while remaining regular on the real interval (1/2, ∞).
---
# From a pole to a change of sign
### 07 | The positivity argument
If f eventually had one weak sign, choose its sign and discard a bounded initial interval to obtain g ≥ 0. The transform of g differs from the signed transform by an entire function. The pole at ρ remains. Let σ₀ be the infimum of real exponents σ at which ∫₁^∞ g(x)x^{−σ} dx converges. Boundedness gives σ₀ ≤ 1. If σ₀ < Re ρ, the integral would be holomorphic around ρ, contradicting uniqueness of continuation.
Thus σ₀ > 1/2. Choose a disk of radius R about the real point σ₀ on which the continuation is regular. Set a = σ₀ + R/4 and h = R/2. The Taylor expansion about a converges at a − h. Its terms are nonnegative and have the form
= (h^k/k!) ∫₁^∞ g(x)x^{−a}(log x)^k dx.
Differentiation is justified by comparison with any exponent between σ₀ and a. Monotone convergence now gives a finite integral at a − h < σ₀, a contradiction. Hence f, and therefore V, takes both signs arbitrarily late. Sections 02 and 03 complete the conditional argument.
### 08 | What the evidence decides
| Peak interval | Peaks | Prime margin > 0 | Restored margin > 0
| Through 25 million | 6,457 | 6,457 | 3,469
| Above 25 to 50 million | 4,065 | 4,065 | 2,440
| Above 50 to 100 million | 4,356 | 4,356 | 2,508
: Table 1. Original series. Peak locations always use θ. At p = 43 the two margins are about +0.01172 and −0.00161. A negative restored margin can still satisfy the scaled lower bound.
It remains to bound L uniformly from below at late peaks by some fixed d > −c. The argument permits any such d. It does not justify d = −c or establish necessity. The seven separator lemmas concern sequences. The transform argument and its application still need independent mathematical review.
~ [1] E. Bombieri, The Riemann Hypothesis, Clay Mathematics Institute. | https://www.claymath.org/wp-content/uploads/2022/05/riemann.pdf
~ [2] J. Goodman, The Prime Number Theorem, Courant Institute, 2017. | https://math.nyu.edu/~goodman/teaching/NumberTheory/notes/PrimeNumberTheorem.pdf
~ [3] NIST Digital Library of Mathematical Functions, §§25.2, 25.10 and 27.4. | https://dlmf.nist.gov/25.10
~ [4] J. Ward, Mathematical Notes, Edition 02, Note 01 and the stored intervals. | https://doi.org/10.5281/zenodo.25296853
---
# Why the two signs can differ
### 09 | Keep the peak and change the sum
At p = 17 I get L ≈ 0.00703016 and E ≈ 0.00696815. Their difference is positive. If I measure the change from the starting value of the prime sum, I get a negative answer. What have I taken out?
Write W(j) = log j for primes and zero otherwise. Set U(i) = θ(2i) − 2θ(i) and w_i = 1/[2i(i+1)]. Over p ≤ i < y let b_i = 1 before x and 1/3 from x onwards. I use F_{peak} for the score F of [6].
= F_{peak} = √p Σ_{p ≤ i < y} b_i w_i [U(i) − U(p)].
The first part of the interval contributes to both readings. Only the farther reading includes the second part. The ceilings in §1 stay in place.
| At p = 17 | Value | Question
| L | +0.00703016 | At least −1/16? Yes
| E | +0.00696815 | Below −1/16? No
| L − E | +0.00006201 | Positive? Yes
| New score | −0.00529897 | At least 0.0233? No
: Table 2. Same index, different tests. The last row uses the new sum. Values are rounded after calculation.
### 10 | The boundary term
Going from i to i+1 removes i and adds 2i and 2i+1. For i ≥ 2 the first new index is composite. Dividing the difference in V by w_i gives
= H(i) = [V(i+1) − V(i)] / w_i = U(i) + R(i),
= R(i) = i W(2i+1)/(2i+1) − 1/2 − 1/[8i(i+1)(2i+1)].
The last term includes the change in 1/(16i²). Sum the differences to x and y in their original proportions. The exact identity is
= L − E − F_{peak} = √p Σ_{p ≤ i < y} b_i w_i [U(p) + R(i)].
The right side accounts for what I removed at the start and what entered through the moving boundary. I have used no peak assumption in this identity.
~ [5] J. Ward, Prime peaks through 600 million, numerical addendum 01A. | https://doi.org/10.5281/zenodo.25552379
~ [6] J. Ward, What does RH tell me at a prime peak? Comparison 017, pp. 3–6. | https://doi.org/10.5281/zenodo.25582426
---
# How much of a lower bound do I need?
### 11 | Where the peak condition enters
At a peak p ≥ 3 the adjacent slopes satisfy H(p−1) ≥ 0 and H(p) ≤ 0. The latter gives U(p) ≤ −R(p). For the former, take the difference at the two adjacent indices.
= U(p) = U(p−1) + W(2p−1) − 2W(p) ≥ −R(p−1) − 2 log p.
For p−1 ≤ i < y, 2i+1 ≤ 3p. In §10 the coefficient of W is less than 1/2, and the magnitude of the constant part is less than one. Hence |R(i)| ≤ log(3p) and |U(p)| ≤ 3 log(3p). The sum of the w_i from p to y−1 is (1/p − 1/y)/2. Since 0 < b_i ≤ 1, this gives
= |L − E − F_{peak}| ≤ 2 log(3p)/√p.
Together with §3 this yields L = F_{peak} − c + o(1) along the peaks, where c ≈ 0.07706002. At a small index the error can still determine the sign.
### 12 | Two different uses of the estimate
! Recovering the original threshold | A fixed eventual bound F_{peak} ≥ b with b > c − 1/16 ≈ 0.01456002 gives L ≥ −1/16 eventually. Equality leaves the sign of the remainder undecided.
! Recovering the sign in §2 | Any fixed b > 0 with F_{peak} ≥ b at all sufficiently late peaks would suffice. Once 2 log(3p)/√p < b/2, the original margin L − E exceeds b/2.
The second observation follows by putting §§2 and 11 together. If a zero were off the line, §§5–7 would give both signs of V arbitrarily late. Section 2 would then provide a late peak with a negative margin. The argument needs a bound that holds beyond one cutoff for every such peak. Positive values tending to zero need not dominate the error.
The numerical target 0.0233 exceeds the first threshold. I have no proof that any fixed positive target persists. The Alpöge–Anonymous–Claude and OpenAI statements compared in [6] address zero location. Neither supplies the peak inequality by reversing §1.
~ [7] J. Ward, Three comparisons on the Riemann hypothesis, Comparison 016. | https://doi.org/10.5281/zenodo.25552641
~ See [6], p. 2 and ledger O3, for the corrected tensor reference in [7], pp. 9 and 13.
---
# How much does the timing matter?
### 13 | Separate rises and falls
On the outer interval x ≤ i < y, I can hold the endpoints fixed and move the jumps. How much of the score depends on when they arrived? Take p ≥ 13, so d = y−1−x > 0. Leave the jump at x in place. For x < j < y split U(j) − U(j−1) = W(2j−1) − 2W(j) into positive and absolute negative parts.
Write P_i and N_i for the respective sums through i, starting at zero at x. Their final totals are P and N. Put m = min(P,N), α = m/P and β = m/N, taking a zero ratio when its denominator is zero. Define c_i = (i−x)/d and v_i = √p/[6i(i+1)]. All sums on this page run from x to y−1.
= A = Σ v_i(P_i − c_i P),       D = Σ v_i(N_i − c_i N).
Remove αP_i − βN_i from the outer path U(i) − U(p), leaving the inner part alone. Call the resulting score B. Since αP = βN, both endpoints are unchanged and the straight lines cancel. With Z = B + A − D,
= F_{peak} = B + αA − βD,       e = |F_{peak} − Z|.
The exact lower test Z − e ≥ t is equivalent to t ≤ F_{peak} ≤ 2Z − t. When the score lies above Z, subtracting e reflects it below Z. That explains why this test can ask for more than a lower bound alone.
### 14 | A bound using only the imbalance
Put Δ = 1/x − 1/y. For the weights v_i the mean of c_i lies between λ and 1/2, where
= λ = [log((y+1)/(x+1)) − xΔ] / (dΔ).
Pairing opposite indices gives the upper bound because the earlier weight is larger. For the lower one use Σ 1/(i+1) ≥ log((y+1)/(x+1)) and Σ 1/[i(i+1)] = Δ.
Since 0 ≤ P_i ≤ P, the magnitude of A is at most P√p Δ(1−λ)/6. Likewise for D and N. The omitted masses P−m and N−m sum to |P−N|. It follows that
= e ≤ R_{*} = |P−N| √p Δ(1−λ)/6,       F_{peak} ≥ Z − R_{*}.
This estimate works without the neighboring slope conditions. The open question is how low Z − R_{*} can go at the selected peaks. [8]
---
# Which peak came closest?
### 15 | Three searches and their limits
| Search | Detected peaks | Reading | Observed failures
| Edition 02 to 100 million | 14,878 | E < −1/16 < L | 7 on the E side
| 01A to 600 million | 38,001 | L ≥ −1/16 | 0
| 017 to four billion | 104,192 | New score and paired test | 1 at p = 17
: Table 3. The last search began at 13. Its 37,999 shared positions match 01A, which also included 5 and 7. The only observed failure was at the peak p = 17.
The minimum L in 01A was about −0.04218881 at p = 595,870,147. The intervals for L end at 600 million. Comparison 017 uses compensated floating-point arithmetic. Its paired conditions are B ≥ t and B − F_{peak} ≤ (2/3)(B−t) at t = 0.0233. The allowance was chosen after earlier measurements.
### 16 | A second look at the same 104,192 peaks
I compared the estimate in §14 with the score at each saved location. All 104,190 locations after 17 cleared the new lower test in this calculation. Five were within 0.001 of the target. The closest estimate and the lowest score occurred at different peaks.
| Peak p | Z | Allowance | Lower estimate | Score
| 17 | −0.00823230 | 0.00803087 | −0.01626317 | −0.00529897
| 2,821,733 | 0.04817646 | 0.02483878 | 0.02333768 | 0.04819459
| 595,876,661 | 0.03823294 | 0.00895550 | 0.02927744 | 0.03823318
: Table 4. At 2,821,733 the actual distance from Z was about 0.00001812. The allowance was about 0.02484. The small margin came mainly from that allowance.
The archive recovered B from the full score and its signed correction. Reusing it tests the arithmetic on known peaks. It gives no independent prediction or certified rounding bound. The real inequalities in §14 leave the eventual lower bound as a hypothesis.
~ [8] J. Ward, signed history, exact radius and reciprocal weights, Studies 040–042. See Studies/Peaks and Review/edition03.py for worked cases.
~ [9] J. Ward, Comparison 017, pp. 2, 5–6. The formal split, numerical scan and written estimate have different scopes. | https://doi.org/10.5281/zenodo.25582426
---
# What did the slope signs cost?
### 17 | Two ways to use a local maximum
What do I lose if I record that the slope changed sign and discard its size? Take ℓ = H(p−1) ≥ 0 and r = H(p) ≤ 0. Leave the starting term zero and subtract a constant q in place of U(p) at every later index. Call the resulting reference B(q), with the same removals as in §13. For p ≥ 13 I obtain
= B(q) = B + K[U(p) − q],
= K = √p [(1/(p+1) − 1/x)/2 + (1/x − 1/y)/6].
By §11, the lower and upper bounds for U(p) are U(p) − ℓ and U(p) − r, respectively. In these two expressions the unknown U(p) cancels on substituting the slope formulas. The second endpoint gives B + Kr. The first gives B + Kℓ. Subtracting the measured slope contribution from either one recovers B.
At x and y−1 the deviations from the chords vanish. Leave those two positions out when bounding the individual areas. Put
= T = min(R_{*}, |P−N| max(Σ v_i c_i, Σ v_i(1−c_i))),
where both sums are over x < i < y−1. The argument of §14 gives |F_{peak} − Z| ≤ T. The lower estimate from the sign alone is Z + Kr − T. Keeping the measured r gives Z − T.
### 18 | What changed in the saved sample?
| Peak | Signs only | Measured slopes | Score
| 19 | 0.00858789 | 0.07966441 | 0.08821064
| 2,821,733 | 0.02322145 | 0.02333780 | 0.04819459
| 2,821,771 | 0.02260191 | 0.02467790 | 0.05016314
| 595,876,661 | 0.02926354 | 0.02927744 | 0.03823318
: Table 5. Among 104,190 recorded peaks above 17, six lower estimates from signs fell below 0.0233. All six actual scores passed. The measured estimates all passed as well.
At 2,821,733 the endpoint change improved the earlier floor by about 0.00000011. Discarding the slope magnitude cost about 0.00011635. Recovering B twice checks consistency. The missing step is still a bound on the later prime distribution at every sufficiently late peak.
In the separate running-average calculation, a reversal can first occur after the first prime. That test has different weights and a different reference. See §8 of the moving-references paper.
~ J. Ward, What do the peak slopes tell us?, Study 043. See also What changes when I move the reference?, §§8–9d. | https://doi.org/10.5281/zenodo.25586277
---
# What do the later primes have to add?
### 19 | Stop the history at 2p + 1
By the time I have both slopes at p, I know the prime weights through 2p+1. Can I tell how much more I need without looking beyond that point?
For p ≥ 13 let ⟨f⟩ denote the weighted sum from §9 over p < i < y, including the factor √p. Then ⟨1⟩ = K. In §10 I wrote H(p) for the right slope. Here I write r = H(p), set C = −R(p) and use H₀ for the history measured from C. Thus U(p) = C + r. Put
= H₀ = ⟨θ(2p+1) − 2θ(i) + 2(i−p) − C⟩,
= G = ⟨θ(2i) − θ(2p+1) − 2(i−p)⟩.
Every θ(i) in H₀ is known because i < y < 2p+1. Adding the two expressions cancels the reference growth. Correcting the anchor from C to U(p) gives
= M = H₀ − Kr,       F_{peak} = M + G.
Here M is the measured history, separate from the margin M_A in §1. The other slope recovers the same anchor. Counting both corrections would use it twice.
@ twopeaks
: Figure 2. Starting at the measured history, follow the arrow to the final score. The dashed line is the proposed level. At 17 the starting value exceeds it by only 0.00002571.
### 20 | The exact remaining condition
At t = 0.0233 put D_{need} = t−M. Then F_{peak} ≥ t exactly when G ≥ D_{need}. At 27,466,501 the history needs 0.04420225. The later contribution is 0.07293848. At 17 the history already clears the level, but the later loss is too large. The score here is the one in the last row of Table 2.
~ [12] J. Ward, How much must the later primes add?, Study 044. Its local U is G here. The saved Lean statements splitHistory, bothReadings and lateObligation concern this algebra and the eventual condition.
---
# How often did the later sum help?
### 21 | The same peaks as in Comparison 017
I kept the 104,190 archived peaks above 17 through four billion. If the later sum made no difference, the final score would equal the measured history. Each peak would lie on the diagonal.
@ map044
: Figure 3. Each cell covers 0.0025 on each axis. Dashed lines mark 0.0233. The vertical line tests the history. The horizontal line tests the score. Counts below use the original values before grouping.
At 5,690 peaks the history was short. All 5,690 finished above the target. At another 30,462 peaks G was negative. In all those cases the history could absorb the loss. The correction −Kr alone moved 72 histories across the target before I included G.
There are 2(i−p)−1 integers after 2p+1 through 2i. In §19 I used 2(i−p) as the reference growth. Using the literal length moves K from M to G. The number of shortfalls rises to 5,692. The score stays exactly the same.
### 22 | If I assume RH
Under RH, Schoenfeld [13] gives |θ(t)−t| < √t (log t)²/(8π) for t ≥ 599. Replacing each later θ(2i) by its lower bound gave a sufficient score only at p = 503 among 2,659 peaks with p ≥ 300 in the direct scan through five million. All 2,659 observed scores passed. That calculation tests one use of the bound. It leaves the signed estimate open.
~ [13] L. Schoenfeld, Sharper bounds for the Chebyshev functions θ(x) and ψ(x). II, Mathematics of Computation 30 (1976), inequality (6.3). | https://electronicsandbooks.com/edt/manual/Magazine/M/Mathematics%20of%20Computation/1960-2002/pdf/1976_v030_n134/2005976.pdf
---
# Do the two windows help each other?
### 23 | The extension through eight billion
The earlier calculation suggested two questions. If I am behind, do I recover at least one and a half times the deficit? If I am ahead, can I lose more than three quarters of the surplus? I recorded those tests before extending the range. In the notation of §20 they are
= G ≥ 1.5 D_{need}  if D_{need} > 0,       G ≥ 0.75 D_{need}  if D_{need} < 0.
At equality of history and target I would need G ≥ 0. Each proposed bound is at least as demanding as the exact condition in §20.
| Peaks above 17 | Deficits | Surpluses | Total
| Through four billion | 5,690 | 98,500 | 104,190
| Added range through eight billion | 2,312 | 26,270 | 28,582
| Combined | 8,002 | 124,770 | 132,772
: Table 6. Both tests held at all the recorded peaks in their respective groups. Only the middle row extends the original range. The last detected peak was 7,185,184,883.
The smallest recovery was about 1.65 times the deficit, at 27,466,501. The largest loss consumed 65.37% of the surplus, at 1,497,662,317. I would still need a bound for the actual prime weights beyond any finite scan.
### 24 | The lowest combined score after 17
@ windows045
: Figure 4. At p = 595,876,661 each window includes its own history. The combined score is two thirds of the short score plus one third of the wide score. Both windows start at p+1.
The short score fell below 0.0233 at 1,749 peaks above 17. The combined score cleared the target at all of them. The windows overlap, so these are paired measurements.
~ [14] J. Ward, Deficit and surplus at prime peaks, Study 045. Floating-point scan with a second evaluation at the selected indices. See Review/history.py. The sufficient implications in Lean assume the required bounds.
---
# Two checks on the interpretation
### 25 | What a midpoint test can establish
In this section F(x) denotes the squared magnitude below. Let ξ(s) be the entire completion s(s − 1)Γ(s/2)ζ(s)/(2π^{s/2}) and fix a real height t. Put F(x) = |ξ(1/2 + x + it)|². At x ± h write the two complex values as m ± d. The exact identity
= [F(x − h) + F(x + h)]/2 − F(x) = |m|² + |d|² − F(x)
shows the term lost when one averages before squaring. A nonnegative right side for all x, h and t would suffice for RH. Indeed, symmetry makes F even. If F(x) vanishes, the test at zero gives F(0) = 0. Testing midway between 0 and x then gives F(x/2) = 0. Repeated halving for x ≠ 0 would make zeros accumulate, impossible since ξ is entire and ξ(0) = 1/2. The identity alone leaves the sign undecided [10].
### 26 | A harmonic control with a composite index
For q(θ) = Σ_{j=1}^N sin(jθ)/(2j), the cosine coefficient of q² at odd k > N is the negative sum of 1/(4ij) over i < j ≤ N with i + j = k. This follows from the product-to-sum formula. For k = 2m + 1 the first possible pair is (m,m + 1). Its coefficient is −1/(k² − 1) for every such k, including 15.
| Index k | First pair | Before (mm) | At onset (mm) | Reversed (mm)
| 11 | 5 + 6 | −0.234 | +0.462 | −0.844
| 13 | 6 + 7 | −0.199 | +0.298 | −0.633
| 15 | 7 + 8 | −0.171 | +0.201 | −0.497
| 17 | 8 + 9 | −0.150 | +0.140 | −0.404
| 19 | 9 + 10 | −0.133 | +0.100 | −0.336
: Table 7. Simulated cosine coefficients of a rotating mark’s height, before adding the new input, after adding it, and after shifting that input by π. These are heights in the model, distinct from the coefficients of q².
The model reads 100 cos(a) cos(b) mm, where a and b are π/3 times the stored even and odd fits to normalized ξ changes at t = 10 [11]. The control tests harmonic mixing in a fitted rotation. It supplies no estimate for L at future prime peaks.
~ [10] J. Ward, Three-point Tests for the Riemann Xi Function, v3, pp. 1-3. | https://doi.org/10.5281/zenodo.25216906
~ [11] J. Ward, Five Harmonics of a Rotating Ball, study 015, phase comparison, 16 December 2026.
