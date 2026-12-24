# A gap without a visible transition
## Yang-Mills existence and mass gap
Abstract. If I never see a transition, can I conclude that the first excitation costs no energy? On a square with four binary links I can hold the spacing fixed while the transition probability changes from zero to one. I then ask how much a finite SU(2) lattice tells me as I increase its size. The estimate weakens with volume.
### 01 | One invariant bit
Put one bit on each edge of a square. A transformation at a corner toggles the two incident edges. The composition of all four transformations is the identity. Any subset acting trivially must choose either both endpoints or neither endpoint of every edge. Connectivity leaves only the empty and full subsets. The group therefore has eight elements acting freely on the sixteen words.
For a word b with w(b) ones, the sign Φ(b) = (−1)^{w(b)} is invariant. Its two level sets are the two orbits, each of size eight. If the state is uniform inside either orbit, the observed distribution of any three links is uniform. The omitted bit is forced by parity.
### 02 | Two states with the same spacing
Let Φ also denote the diagonal sign operator and X_e the flip of link e. At J,h ≥ 0 take
= H = (J/2)(I − Φ) + (h/2) Σ_e (I − X_e).
The normalized uniform vectors on the two orbits form a basis for invariant states. Each X_e exchanges them. The restricted matrix has diagonal entries 2h and J + 2h, and both off-diagonal entries are −2h. The eigenvalue spacing is D = √(J² + 16h²). After subtracting half the trace times I, its square is D²I/4. Exponentiation at ℏ = 1 gives, for D > 0,
= Pr(even → odd at t) = (16h²/D²) sin²(Dt/2).
@ gap
: Figure 1. The spacing is 4 for both settings. At (J,h) = (4,0) the transition probability stays at zero. At (0,1) it reaches one at t = π/4. The calculation checks all 16 binary configurations.
---
# A finite nonabelian comparison
### 03 | A separate SU(2) model
On a finite open rectangular cubic lattice with N ≥ 1 elementary squares, put SU(2) on its links with normalized product Haar measure. Restrict to gauge-invariant functions, with no external charges. In electric units use the Hamiltonian
= H(x) = H₀ + xV,       V = Σ_f [1 − Tr(U_f)/2],       x ≥ 0.
Here U_f is the ordered product around a square, with inverse links on reversed edges. The electric operator H₀ charges j(j+1) on a link of spin j. We use the usual spin decomposition of the link spaces and the vertex singlet constraint [2]. The constant vacuum has energy zero. A nonempty spin support cannot have a vertex of degree one, since one nontrivial spin contains no invariant vector. Thus it contains a cycle with at least four edges. Each costs at least 3/4. A fundamental trace around a square attains energy 3.
! Finite estimate. | Write γ for the spacing between the first two eigenvalues counted with multiplicity. For N ≥ 1 we have 3 − Nx ≤ γ(x) ≤ 3 + 2Nx. For N ≥ 2 the upper bound improves to 3 + Nx.
For the lower bound, V ≥ 0 and the min-max principle imply that the second eigenvalue is at least 3. Testing the ground energy on the normalized constant gives at most Nx. Each trace averages to zero by multiplying a single link by the central element −I, which preserves Haar measure.
### 04 | The role of a cross term
For the first upper bound take the span of the constant and one normalized square trace. Each unit vector has electric expectation at most 3. The pointwise bound 0 ≤ V ≤ 2N gives the estimate 3 + 2Nx by min-max, since the ground energy is nonnegative. The spectrum is discrete on the finite product of compact groups, and adding a bounded potential preserves compact resolvent.
It would be tempting to use the potential mean N on both basis vectors. This misses a cross term. Multiplication by the trace of that square couples the constant to the trace vector with a nonzero integral of a square. The next argument chooses two excited vectors instead.
---
# What survives as the grid grows?
### 05 | A volume-dependent bound
For N ≥ 2 the first excited electric eigenspace contains two distinct normalized elementary traces. They are orthogonal since an edge belongs to one square alone. In their span there is a unit vector orthogonal to the ground state. Every diagonal and off-diagonal matrix element of any single fundamental face trace within that span vanishes. Indeed a product of three elementary traces is odd in some link. When two faces coincide, the unmatched third has an odd edge. When all three are different, the first square has an edge outside the other two, since distinct unit squares share at most one edge.
It follows that this trial vector has potential expectation N. The second eigenvalue is at most 3 + Nx. Subtracting a nonnegative ground energy preserves the upper bound. In the single-face case the two-trace construction is unavailable, and the bound to retain without further argument is 3 + 2x.
| Grid | N | Lower bound at x = 1/512 | Upper bound
| Two squares | 2 | 2.996094 | 3.003906
| One cube | 6 | 2.988281 | 3.011719
| Two joined cubes | 11 | 2.978516 | 3.021484
: Table 1. The interval 3 ± N/512 widens as I add faces. These are bounds rounded to six decimal places. The calculation checks substitution in the estimate. The argument about the operator is in §§3–5.
### 06 | The missing scale
For any fixed x > 0, increasing N eventually makes the elementary lower bound nonpositive. This does not imply that the actual gap closes. Even a size-independent bound in lattice units would still require control of the physical scale in a continuum limit and a construction of the quantum field theory. The problem in [1] requires existence and a positive mass gap on four-dimensional Euclidean space for every compact simple gauge group.
What have I lost by increasing N? Here it is the guarantee supplied by the estimate. A chosen observable may miss an excitation. A valid finite-volume estimate may lose all force as volume increases.
~ [1] A. Jaffe and E. Witten, Quantum Yang-Mills Theory, Clay Mathematics Institute, §4. | https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf
~ [2] J. Kogut and L. Susskind, Hamiltonian formulation of Wilson’s lattice gauge theories, Physical Review D 11 (1975), 395. | https://doi.org/10.1103/PhysRevD.11.395
~ [3] J. Ward, binary square calculation and Shared Links, finite-lattice research records, December 2026. The elementary two-trace argument is a derivation for this edition.
~ [4] J. Ward, Energy traces and spectral gaps in finite binary lattice gauge models. The SU(2) calculation is separate. | https://doi.org/10.5281/zenodo.25217100
