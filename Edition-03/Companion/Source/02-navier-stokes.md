# Which way does vorticity turn?
## Navier-Stokes existence and smoothness
Abstract. If I reverse the initial velocity, every quadratic product of its components stays the same. What changes in the first instant? For the periodic family below, one enstrophy rate is positive and the other negative. I give the attainable pairs of rates and explain why both flows remain smooth. A separate forced example distinguishes local stretching from growth in a moving region.
### 01 | The reading that reverses
On the torus with period 2π in each direction, let brackets denote normalized spatial mean. Take a smooth unforced solution at viscosity ν > 0, with velocity u, vorticity ω = ∇ × u and pressure p. Write E = ⟨|u|²⟩/2 and Z = ⟨|ω|²⟩/2. The equations and balances are
= ∂_t u + (u · ∇)u = −∇p + νΔu,       ∇ · u = 0,
= E′ = −2νZ,       Z′ = P − νD,
= P = ⟨ω · ((ω · ∇)u)⟩,       D = ⟨|Δu|²⟩.
For the first identity take the velocity inner product. For the second take the curl and pair with ω. Transport integrates to zero by incompressibility. Periodicity removes boundary terms. Since Δu = −∇ × ω and ∇ · ω = 0, integration by parts gives ⟨|∇ω|²⟩ = D.
Reverse the initial velocity and evolve both data forward. The three factors in P change sign, while D is invariant. At the initial instant the two rates therefore obey
= (Z′₊ + Z′₋)/2 = −νD,       (Z′₊ − Z′₋)/2 = P.
@ flow
: Figure 1. Both branches lose energy at rate 216. A common viscous contribution of −288 and a signed contribution of ±432 give opposite initial signs for the enstrophy rate. No time reversal is involved.
---
# A pair with identical quadratic data
### 02 | Constructing the initial velocities
For a, b, c > 0 let U = a sin y and W = b sin x − c cos x sin y. Use the two signs of (U, 0, W) as initial data. Both have zero mean and zero divergence. They agree in every product u_i u_j, and the squared modulus of each Fourier coefficient is the same.
For the positive branch ω = (W_y, −W_x, −U_y). In the vertical component of (ω · ∇)u the two cross terms cancel. This gives
= P = −⟨U_y W_x W_y⟩ = abc/4.
Indeed W_x = b cos x + c sin x sin y and W_y = −c cos x cos y. The mixed sine-cosine term integrates to zero and the mean of cos² x cos² y is 1/4. Orthogonality gives
= E = (a² + b²)/4 + c²/8,       Z = (a² + b² + c²)/4,
= D = (a² + b²)/2 + c².
At a = b = c = 12 and ν = 1, the rates are +144 and −720. The same quadratic data permit opposite initial rates.
: Verification note. FactorNS056 uses 4c² in the numerator of D and −abc/4 for transfer. The formulas above use 2c² and +abc/4. The gradient calculation in Review/checks.py checks this field. The Lean file treats a different scalar model.
### 03 | Solving the inverse problem
! Proposition. | For given r, s > 0 this family realizes Z′₊ = r and Z′₋ = −s precisely when s > r and D³ ≥ 27(s + r)², where D = (s − r)/(2ν).
The two rates require P = (s + r)/2. The three positive numbers a²/2, b²/2 and c² have sum D and product 4P². The arithmetic-geometric mean inequality gives D³ ≥ 108P². Conversely put a = b = √(D − c²). As c increases from 0 to √(D/3), stretching c(D − c²)/4 increases continuously from zero to D^{3/2}/(6√3). Every admissible positive target is reached.
| At D = 288, ν = 1 | c = 4 | c = 8 | c = 12 | c = 16
| Stretching P | 272 | 448 | 432 | 128
| Rate P − D | −16 | +160 | +144 | −160
: Table 1. Redistributing a fixed derivative budget changes the sign twice. The threshold D > 108ν² for some pair to straddle zero is specific to these fields.
---
# What an initial increase leaves open
### 04 | Why both examples remain regular
The fields have three velocity components but no dependence on z. With the appropriate initial signs take the first component U(t,y) = ±a exp(−νt) sin y and a spatially constant pressure. The third component obeys
= ∂_t W + U(t,y) ∂_x W = ν(∂_{xx}W + ∂_{yy}W).
The first component solves the heat equation. Substitution verifies the other equations. The scalar equation has smooth prescribed drift on every finite interval. Differentiating up to order m, the top transport term integrates to zero. Every commutator term contains a bounded derivative of U and at most m derivatives of W. Cauchy-Schwarz consequently gives
= dY_m/dt ≤ C_m B_m Y_m.
Here Y_m sums the squared L² norms of derivatives of W through order m, and B_m sums the supremum norms of derivatives of U through that order. Grönwall bounds each norm on finite intervals. Equivalently, the same bounds on Fourier truncations extend the linear parabolic solution globally. Short-time growth of Z in these fields is compatible with smoothness for all time.
### 05 | What a second observation would need to do
For two smooth solutions let m be the half-sum of velocities and d the half-difference. Expanding the transport terms in their mean equation gives
= [(u₊ · ∇)u₊ + (u₋ · ∇)u₋]/2 = (m · ∇)m + (d · ∇)d.
An evolution using the mean alone loses the last term. In the initial sign pair m vanishes and this term carries all the mean advection. Its component along gradients can be absorbed into the pressure. Only the divergence-free projection drives the mean velocity.
The general periodic question in [1] allows all three coordinates to enter. This reduction to a prescribed drift need no longer hold. A useful extension would bound the time integral of positive stretching in terms of controlled quantities as the two fields evolve. The initial two-rate identity supplies no such bound. The separate fourth-moment study [3] concerns a different velocity family.
~ [1] C. L. Fefferman, Existence and Smoothness of the Navier-Stokes Equation, Clay Mathematics Institute, pp. 1-3. | https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf
~ [2] J. Ward, Which Way Is It Turning?, working note, §§1-4, December 2026.
~ [3] J. Ward, Harmonics and a Bound on Transient Growth, NS 065-066, 14 December 2026.
---
# Where is the vorticity growing?
### 06 | A fixed point in a forced flow
The two periodic flows made me ask a second question. If squared vorticity is increasing where I am measuring it, must the vortex be stretching there?
I use a different example for this question. Take the selected forced whole-space velocity in [4], at viscosity one, and set τ = 1−t. For its profile exponent h and exterior cutoff X, fix 0 < a < b with a² > 4X. For sufficiently small positive τ consider the closed cylindrical shell
= a√τ ≤ r ≤ b√τ,        |z| ≤ (τ/2)^{1/2−h},        r² = x² + y².
In a neighborhood of each point the exterior field has the form (−y g(r²), x g(r²), 0) at fixed time. Its curl points along the axis, and the velocity is constant along that direction. Thus (ω · ∇)u = 0 there. With e = |ω|²/2 and D_{loc} the sum of the nine squared spatial derivatives of the curl components, the profile calculation in [5] yields
= ∂_t e = Δe − D_{loc} = ω_z Δω_z > 0.
The equality Δe − D_{loc} = ω · Δω follows from the product rule. The time derivative and the strict sign use the selected solution, including agreement with the profile for nearby times. A spatial snapshot alone would be insufficient.
### 07 | A moving shell
Let M be the integral of e over that shell, using ordinary volume. The squared curl at fixed scaled coordinates varies as τ^{−2−2h}. The volume varies as τ^{3/2−h}. Consequently M varies as τ^{−1/2−3h} and
= dM/dt = (1/2 + 3h) M/(1−t) > 0.
Holding the walls fixed gives a field contribution. Holding the field fixed gives a wall contribution. Their sum gives the displayed derivative. Its sign alone does not determine the wall term or give a global upper rate. The calculation concerns one forced construction. The periodic pair in §§1–5 remains smooth.
~ [4] OpenAI, Navier–Stokes and Euler results. See the forced whole-space construction. | https://github.com/openai/NavierStokesAndEuler
~ [5] J. Ward, Where does the vorticity grow?, revision 018, pp. 18–20 and 25. See What changes when I move the reference?, §10. | https://doi.org/10.5281/zenodo.25586277
~ [6] A. Bouzekri, Local Reynolds number criteria, §5.3, for prior leading-order analysis of the global exponent. | https://arxiv.org/abs/2611.31565
~ [7] L. Alpöge and T. Buckmaster, separate profile and certificate hypotheses. | https://github.com/tristanbuckmaster/navier-stokes/blob/main/lean/README.md
