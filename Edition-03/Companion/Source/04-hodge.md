# Two directions from one surface
## Hodge Conjecture
Abstract. If I apply a second multiplier to the same class, do I get another direction or just a multiple of the first? On the fourth power of the Gaussian elliptic curve I isolate a two-dimensional space of Weil classes. A diagonal surface supplies a component in this plane. Two choices of multiplier give different answers, which I check with an intersection determinant.
### 01 | The chosen Hodge classes
Take E = ℂ/(ℤ + iℤ) and A = E⁴. Use z_j = x_j + i y_j on the universal cover and let w_j denote its complex conjugate. Each real coordinate has period one. For a nonzero Gaussian integer a and its conjugate ā define
= f_a(p,q,r,s) = (ap, aq, ā r, ā s),       Z = {(p,q,p,q) ∈ A}.
The forms dz₁, dz₂, dw₃, dw₄ span one eigenspace for the Gaussian action in degree one. Their conjugates span the other. In the exterior algebra of the first cohomology [2] form
= α = dz₁ ∧ dz₂ ∧ dw₃ ∧ dw₄,       u = Re α,       v = Im α.
Both u and v are rational, since expansion in the real coordinate forms has integral real and imaginary coefficients. Each has type (2,2). I seek algebraic representatives for their rational span W. This is a particular two-dimensional subspace on a selected abelian fourfold.
### 02 | Detecting a component of the diagonal
The surface Z is the kernel of the split map (p,q,r,s) ↦ (r − p,s − q). It is algebraic. Pair cohomology classes by integrating their wedge product with the complex orientation. On Z the last two coordinates repeat the first two. Moving dw₁ past dz₂ contributes a minus sign. Thus
= ⟨[Z], α⟩ = ∫_Z α = −(−2i)² = 4.
Any exterior monomial containing one of the four factors of α vanishes when wedged with α. Only the conjugate line can contribute. The nonzero pairing detects that component, and complex conjugation detects the other. The next step removes all the remaining directions.
---
# Separating the two lines
### 03 | An integral polynomial in the pullback
Write F for pullback by f_{2+i} and G for pullback by f_{2i}. If a degree-four monomial has j factors from the first eigenspace, its F eigenvalue is (2+i)^j (2−i)^{4−j}. There are binom(4,j)² such monomials.
| Number j | Eigenvalues | Dimensions
| 0 and 4 | −7 − 24i, −7 + 24i | 1 + 1
| 1 and 3 | 15 − 20i, 15 + 20i | 16 + 16
| 2 | 25 | 36
Set P(T) = (T − 25)(T² − 30T + 625). Its action kills the 68 mixed monomials and is invertible on W. The resulting nonzero class
= C = F³[Z] − 55F²[Z] + 1375F[Z] − 15625[Z]
and its pullback FC are algebraic because an isogeny is finite flat and the coefficients are integral. The polynomial T² + 14T + 625 annihilates F on W and has no rational root. Hence FC cannot be a rational multiple of C. Together they span W.
@ weil
: Figure 1. In the basis (C, JC), with J = (F + 7I)/24 on W, one has J² = −I. The two images are FC = (−7,24) and GC = (16,0). Both fourth powers (±2i)⁴ equal 16.
### 04 | Intersection check
With μ = −7 − 24i the pairings against α are 4P(μ) and 4μP(μ). Their real and imaginary parts are (61,952, −164,736) and (−4,387,328, −333,696). The determinant is −743,424,000,000. The wedge product of the stored coordinates gives the same integer. This checks independence for these rows. Their identification with the cycles uses §§1–3. Hodge150b covers the rational plane algebra. Extending this construction would require other cycles and endomorphisms on general varieties [1].
~ [1] P. Deligne, The Hodge Conjecture, Clay Mathematics Institute, p. 1. | https://www.claymath.org/wp-content/uploads/2022/06/hodge.pdf
~ [2] A. Polishchuk, Abelian Varieties, Theta Functions and the Fourier Transform, ch. 1. | https://assets.cambridge.org/97805218/08040/excerpt/9780521808040_excerpt.pdf
~ [3] J. Ward, Two Weil Classes from a Diagonal Surface, v1.0, §§2-4, 14 December 2026. Exposition of a known case. | https://doi.org/10.5281/zenodo.25226740
~ [4] OpenAI, The rational Hodge conjecture for CM abelian varieties. The general setting includes this CM fourfold. The coordinate calculation here stands separately. | https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-rational-Hodge-conjecture-for-CM-abelian-varieties-October-6-2026/paper.pdf
