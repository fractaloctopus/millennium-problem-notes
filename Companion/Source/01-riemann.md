# A prime-peak test for zeta zeros
## Riemann Hypothesis
Abstract. A large positive value of a smoothed prime error would eventually have to give way to smaller values. This observation gives a conditional test for the Riemann Hypothesis. The test compares a peak chosen with primes alone to two later readings that count all prime powers. We derive a sufficient lower bound and isolate the analytic argument it requires. The lower bound remains unproved.
### 01 | The two readings
Use natural logarithms. Let θ(t) sum log q over primes q ≤ t. Let ψ(t) sum log q for each prime power q^k ≤ t, k ≥ 1. For a positive integer n and either counting function A, define
= V_A(n) = Σ_{j=n}^{2n−1} [A(j) − j] / [j(j+1)] + 1/(16n²).
Write V = V_θ. A peak is an integer p ≥ 2 with V(p) at least as large as both adjacent values. Choose x = ⌈5p/4⌉ and y = ⌈3p/2⌉ and define
= M_A(p) = [2V_A(x) + V_A(y)]/3 − V_A(p).
The two quantities to compare are L = √p M_ψ and E = √p (M_ψ − M_θ). Their difference is exactly the scaled prime-only margin. Both are sampled at the same peaks of V.
! Conditional proposition. | If L(p) ≥ −1/16 at every sufficiently large peak of V, then every nontrivial zero of the Riemann zeta function has real part 1/2.
Put a_j = θ(j) − θ(j − 1) and S_n = 2n(n+1)[V(n+1) − V(n)]. Cancelling the overlapping sums and using a_{2n} = 0 for n ≥ 2 gives
= S_n − S_{n−1} = −2a_n + n a_{2n−1}/(2n−1) + n a_{2n+1}/(2n+1)
= + 3/[4(n²−1)(4n²−1)].
A composite index gives a strictly positive jump. Since a peak requires S_{n−1} ≥ 0 ≥ S_n, every peak is prime.
### 02 | A peak that cannot rise again
The prime number theorem gives θ(t)/t → 1 [2]. Bounding the error relative to j uniformly over n ≤ j < 2n shows V(n) → 0. Suppose V takes both signs arbitrarily late. Choose a negative reading after any proposed cutoff, then a positive one. The maximum from the negative reading onward exists since the distant tail falls below the chosen positive value.
Take the last occurrence p of that maximum. It has a left neighbor in the chosen tail, and every later reading is strictly smaller. Thus p is a peak with M_θ(p) < 0. We will show that the proposed bound forces the opposite sign and that a zero off the critical line would force both signs arbitrarily late.
---
# What prime powers contribute
### 03 | The correction has a limiting size
The weight 1/[j(j+1)] is exactly the integral of t^{−2} over [j,j+1]. Replacing θ by ψ therefore adds a sum of integrals. Its leading term comes from squares.
= V_ψ(n) − V(n) = ∫_{n}^{2n} Σ_{k≥2} θ(t^{1/k}) dt/t².
By the prime number theorem, the k = 2 term is asymptotic to α/√n, with α = 2(1 − 1/√2). For k ≥ 3 use θ(u) ≤ Cu and at most log₂(2n) terms. Their total is O(n^{−2/3} log n). Since x/p and y/p tend to 5/4 and 3/2, respectively, we obtain
= E(p) → −c,     c = α [1 − (2√(4/5) + √(2/3))/3].
Squaring shows that √(1/2), √(4/5) and √(2/3) are strictly below 0.71, 0.90 and 0.82. Hence c > 551/7500 > 1/16. At all sufficiently large peaks the proposed lower bound would give L ≥ −1/16 > E, so M_θ > 0. This excludes the last maximum constructed on page 1.
### 04 | Where the numerical threshold came from
The threshold was chosen after examining the data [4]. At the 14,869 retained peaks with 100 ≤ p ≤ 100,000,000 the largest recorded E lay below the threshold and the smallest L lay above it. The extrema occurred at different indices.
@ separator
: Figure 1. The two inner extremes in the saved intervals flank −1/16. Each dot identifies one extremum. The horizontal line is a scale, not a fitted distribution.
The separation E < −1/16 < L failed below 100 at 5, 7, 13, 17, 19, 73 and 83. The prime-only margin was positive at all seven. This is why the quantifier in the proposition starts at an unspecified sufficiently large index.
---
# Why an off-line zero would matter
### 05 | A transform that retains integer sampling
For real x ≥ 1 put F(x) = ∫_{x}^{2x} [θ(t) − ⌊t⌋] dt/t² + 1/(16x²) and f(x) = V(⌊x⌋). The two endpoints move by at most two on taking the floor. The integrand is O(1/t), so f − F = O(1/x). Its transform A(s) = ∫₁^∞ (f − F)x^{−s} dx is holomorphic for Re s > 0 by local uniform domination.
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
: Table 1. Peak locations always use θ. At p = 43 the two margins are about +0.01172 and −0.00161. A negative restored margin can still satisfy the scaled lower bound.
It remains to bound L uniformly from below at late peaks by some fixed d > −c. The argument permits any such d. It does not justify d = −c or establish necessity. The recorded formal checks cover seven sequence statements only. The transform argument and its application require independent mathematical review.
~ [1] E. Bombieri, The Riemann Hypothesis, Clay Mathematics Institute. | https://www.claymath.org/wp-content/uploads/2022/05/riemann.pdf
~ [2] J. Goodman, The Prime Number Theorem, Courant Institute, 2017. | https://math.nyu.edu/~goodman/teaching/NumberTheory/notes/PrimeNumberTheorem.pdf
~ [3] NIST Digital Library of Mathematical Functions, §§25.2, 25.10 and 27.4. | https://dlmf.nist.gov/25.10
~ [4] J. Ward, prime correction 012 and separator 013, research records, 16 December 2026.
---
# Two checks on the interpretation
### 09 | What a midpoint test can establish
Let ξ(s) be the entire completion s(s − 1)Γ(s/2)ζ(s)/(2π^{s/2}) and fix a real height t. Put F(x) = |ξ(1/2 + x + it)|². At x ± h write the two complex values as m ± d. The exact identity
= [F(x − h) + F(x + h)]/2 − F(x) = |m|² + |d|² − F(x)
shows the term lost when one averages before squaring. A nonnegative right side for all x, h and t would suffice for RH. Indeed, symmetry makes F even. If F(x) vanishes, the test at zero gives F(0) = 0. Testing midway between 0 and x then gives F(x/2) = 0. Repeated halving for x ≠ 0 would make zeros accumulate, impossible since ξ is entire and ξ(0) = 1/2. The identity alone leaves the sign undecided [5].
### 10 | A harmonic control with a composite index
For q(θ) = Σ_{j=1}^N sin(jθ)/(2j), the cosine coefficient of q² at odd k > N is the negative sum of 1/(4ij) over i < j ≤ N with i + j = k. This follows from the product-to-sum formula. For k = 2m + 1 the first possible pair is (m,m + 1). Its coefficient is −1/(k² − 1) for every such k, including 15.
| Index k | First pair | Before (mm) | At onset (mm) | Reversed (mm)
| 11 | 5 + 6 | −0.234 | +0.462 | −0.844
| 13 | 6 + 7 | −0.199 | +0.298 | −0.633
| 15 | 7 + 8 | −0.171 | +0.201 | −0.497
| 17 | 8 + 9 | −0.150 | +0.140 | −0.404
| 19 | 9 + 10 | −0.133 | +0.100 | −0.336
: Table 2. Simulated cosine coefficients of a rotating mark’s height, before adding the new input, after adding it, and after shifting that input by π. These are heights in the model, distinct from the coefficients of q².
The model reads 100 cos(a) cos(b) mm, where a and b are π/3 times the stored even and odd fits to normalized ξ changes at t = 10 [6]. The control tests harmonic mixing in a fitted rotation. It supplies no estimate for L at future prime peaks.
~ [5] J. Ward, Three-point Tests for the Riemann Xi Function, v3, pp. 1-3. | https://doi.org/10.5281/zenodo.25216906
~ [6] J. Ward, Five Harmonics of a Rotating Ball, study 015, phase comparison, 16 December 2026.
