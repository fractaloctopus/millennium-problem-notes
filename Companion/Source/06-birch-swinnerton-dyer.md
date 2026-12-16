# The primes a finite panel misses
## Birch and Swinnerton-Dyer Conjecture
Abstract. Choose any finite list of primes greater than three. We construct two elliptic curves over the rationals with identical equations after reduction at every listed prime. One curve has only three rational points, including the point at infinity. The other has infinitely many. The construction identifies a limitation of finite local observations when no bound on the coefficients is given.
### 01 | The same local equations
For each positive integer n write F_n for y² = x³ − 432n² with its point at infinity. The discriminant is −432³n⁴, so primes above three that do not divide n are good for the displayed model. Let S be the prescribed set of primes. Choose k > 1 divisible by every member of S and with k ≡ 1 modulo 4. The square of three times the product of the listed primes works, including when S is empty.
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
The Mordell-Weil theorem translates the distinction into rank zero versus positive rank. The Birch and Swinnerton-Dyer conjecture compares that rank with the order of vanishing of the L-function at s = 1 [1]. No such order is computed here. A procedure given the global coefficients or a height bound has additional information and falls outside this obstruction.
~ [1] A. Wiles, The Birch and Swinnerton-Dyer Conjecture, Clay Mathematics Institute. | https://www.claymath.org/wp-content/uploads/2022/05/birchswin.pdf
~ [2] Mathlib, Fermat’s Last Theorem for exponent three, fermatLastTheoremThree. | https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/FLT/Three.html
~ [3] J. Ward, BSD 001, finite prime observations, cubic family and doubling argument, December 2026.
