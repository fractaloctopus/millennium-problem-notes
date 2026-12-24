# The primes a finite panel misses
## Birch and Swinnerton-Dyer Conjecture
Abstract. Can I decide whether an elliptic curve has infinitely many rational points if I only see its reductions at finitely many primes above three? With unrestricted coefficients I can construct two curves that agree throughout the panel and give opposite answers. With a fixed list of candidates, I can sometimes decide the question while two equations still fit.
### 01 | The same local equations
For each positive integer n write F_n for y² = x³ − 432n² with its point at infinity. The discriminant is −432³n⁴, so primes above three that do not divide n are good for the displayed model. Let S be the prescribed set of primes. Choose k > 1 divisible by every member of S and with k ≡ 1 modulo 4. For example, take k to be the square of the product of 3 and all primes in S. This works for the empty set as well.
Set n = k³ + 1. For every p in S we have n ≡ 1 modulo p. Thus F₁ and F_n have identical good reductions there. To see a concrete instance take S = {5,7,11} and k = 385. Then n = 57,066,626.
@ local
: Figure 1. Counts include the point at infinity. At 13 the counts separate. At 17 the counts agree again although the equations differ modulo 17. The two extra primes were outside the chosen panel.
### 02 | The finite side
A rational affine point on F₁ has x ≠ 0. Substitution into the following identity converts the problem to a sum of cubes.
= (36 + y)³ + (36 − y)³ = (6x)³.
Fermat’s theorem for exponent three [2], after clearing denominators, forces one summand on the left to vanish. Thus y = ±36 and x = 12. Both signs indeed give points, so adjoining infinity gives exactly three.
---
# A denominator that keeps growing
### 03 | Producing infinitely many points
Put d = k² − k + 1, so n = (k + 1)d. The point
= P = (12d, 36(k − 1)d)
lies on F_n. Dividing the equation by 432d² reduces it to 3(k − 1)² = 4d − (k + 1)². Write k = 4h + 1 with h a positive integer. The tangent formula gives
= x(2P) = [9d² − 96dh²] / (4h²).
The numerator is odd and the denominator even. No cancellation can remove its factor of two. More generally, on y² = x³ + B take x(Q) = a/b in lowest terms with odd a and even b. Substitution into the tangent slope 3x²/(2y) gives
= x(2Q) = (a⁴ − 8Bab³) / [4b(a³ + Bb³)].
Both the numerator and the parenthesis in the denominator are odd. In particular y is nonzero, so doubling is defined and stays affine. The exponent of two in the reduced denominator increases by exactly two. Iteration from 2P produces infinitely many distinct rational x-coordinates. In the numerical example they start as follows.
| Point | 2P | 4P | 8P | 16P | 32P
| Exponent of 2 in denominator | 12 | 14 | 16 | 18 | 20
### 04 | A precise limit on observation
A deterministic rule that stops on F₁ after finitely many queries to reductions at primes above three has the same transcript on the curve constructed from those primes. If those answers are its only input, it cannot always decide whether the rational point set is finite. The argument also covers adaptive queries by induction along the terminal transcript.
The Mordell-Weil theorem translates the distinction into rank zero versus positive rank. The rank statement in the Birch and Swinnerton-Dyer conjecture equates that rank with the order of vanishing at s = 1 [1, 5]. No such order is computed here. A procedure given the global coefficients or a height bound has additional information and falls outside this obstruction.
~ [1] A. Wiles, The Birch and Swinnerton-Dyer Conjecture, Clay Mathematics Institute. | https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf
~ [2] Mathlib, Fermat’s Last Theorem for exponent three, fermatLastTheoremThree. | https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/FLT/Three.html
~ [3] J. Ward, BSD 001, finite prime observations, cubic family and doubling argument, December 2026.
---
# When can I stop asking?
### 05 | Change the list of possible curves
In §1 the equations could have arbitrarily large coefficients. Suppose instead that I am told the equation is one of the 112 models in the good-reduction list in [4]. Each has the form y² = x³ + Ax + B. Three equations survive the readings 8, 8 and 12 at 5, 7 and 11. They all have B = 0. I kept the point at infinity in every count.
| A | At 5 | At 7 | At 11 | At 13 | At 17 | Rational points
| −6 | 8 | 8 | 12 | 18 | 10 | Infinitely many
| −1 | 8 | 8 | 12 | 8 | 16 | Finitely many
| +4 | 8 | 8 | 12 | 8 | 16 | Finitely many
: Table 1. Three survivors from the bounded list in 06A. The last column uses the rank evidence in that supplement. The local counts can be recomputed by enumeration.
If I ask for the count at 17 and get 10, only the first equation fits. If I get 16, two equations still fit. Both have rank zero. Do I need to tell them apart? I can stop if all I need to know is whether the rational point set is finite.
At 13 the same three equations also split by rank. In the unrestricted example in §1 the first three counts were 6, 9 and 12. There, the two equations gave 9 and 21 at 13 and both gave 18 at 17. An extra prime can answer different questions depending on the list I started with.
### 06 | A result about a specified curve
OpenAI reports the rank equality over the rationals for a given elliptic curve, with separate checks recorded by Sutherland [5, 6]. The order of vanishing and the leading coefficient are different data. That rank result leaves the general leading-coefficient formula over the rationals undetermined.
My question concerns an unknown input. Even knowing the rank equality for each candidate does not tell me which candidate produced a finite list of reductions. The argument in §4 still applies to a rule that sees only those reductions.
~ [4] J. Ward, Can Three Primes Reveal Infinity?, supplement 06A, pp. 3, 9–11. | https://doi.org/10.5281/zenodo.25483211
~ [5] OpenAI, family 386, rank over the rationals and scope of the leading-coefficient result. | https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/history.md
~ [6] A. Sutherland, MIT, Lean exports and comparisons for weak BSD. | https://math.mit.edu/~drew/openai-bsd/
