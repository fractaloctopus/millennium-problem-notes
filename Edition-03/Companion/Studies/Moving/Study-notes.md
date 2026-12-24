# 1 · Where does the vorticity grow?
James Ward   /   Navier–Stokes comparisons   /   Supporting study 021

This is the working record through revision 021. Page numbers refer to the original study. I used the Factor ForWard architecture and the WardXI engine to follow the comparison across fields. OpenAI ChatGPT and Codex assisted with the mathematics, code, checks and writing.

> If I see the rotation getting stronger in one part of a fluid, can I tell whether the fluid is stretching the vortex there?

My earlier example put two flows side by side. They began with the same energy and the same amount of squared vorticity, yet their initial enstrophy rates had opposite signs [1]. Here I ask what a measurement would see inside a developing singularity.

## One measurement across three flows

Write Z for half the integral of squared vorticity, τ for time remaining to a chosen finite endpoint and R = √τ Z. On the periodic example I use a spatial mean. Changing a fixed volume convention multiplies R by a constant and leaves the three limits below distinct.

| Flow | Behavior of R | Basis |
| Ward sign pair | Tends to zero | Smooth at any finite endpoint |
| Alpöge–Buckmaster | Bounded above and away from zero | Given their profile and rate |
| OpenAI | Diverges at least as fast as τ^(−3h) | Exact exterior swirl, h > 0 |

The comparison uses the whole-space versions of the two singular constructions. These results concern the particular solutions described by the authors. They do not classify forced and unforced flows in general.

## The surprising location

An annular region of OpenAI’s solution already forces the third conclusion. Lean verifies that the full stretching vector vanishes there (page 18). At a fixed point while it lies inside that region, the squared vorticity increases. Pages 19–20 verify that diffusion exceeds local gradient dissipation.

Two circular velocity measurements give a lower bound for enstrophy. Pages 5–14 connect this calculation to the velocity selected in OpenAI’s Lean construction. Bouzekri already gives the global exponent [7]. The question on page 17 is how much of that growth we can prove from the shell alone.

---


# 2 · What changes when I reverse the flow?

For a smooth incompressible velocity u, let ω = curl u. Take brackets to mean the normalized integral on the 2π-periodic cube or the integral over all space with sufficient decay. Write f for a body force and ν > 0 for viscosity.

= E = ⟨|u|²⟩/2        Z = ⟨|ω|²⟩/2        D = ⟨|Δu|²⟩
= P = ⟨ω · ((ω · ∇)u)⟩        J = ⟨ω · curl f⟩
= Z′ = P − νD + J

The curl equation paired with ω gives the last line. Incompressibility removes transport after integration. Integration by parts gives the loss because the integrated squared gradient of ω equals D. These global cancellations need not hold inside a small region.

## A calibration with known signs

Use the initial data ±(a sin y, 0, b sin x − c cos x sin y) from Note 02 [1]. Reversing velocity leaves the quadratic products and D unchanged. It reverses the cubic P. With zero force and the plus field defining P, direct averaging gives

= Z = (a² + b² + c²)/4        D = (a² + b²)/2 + c²        P = abc/4.

At a = b = c = 12 and ν = 1, both fields have E = 90, Z = 108 and E′ = −216. The two initial enstrophy rates are 432 − 288 = 144 and −432 − 288 = −720. Their mean recovers the signed loss and their half-difference recovers stretching.

These fields stay smooth. The horizontal shear solves a heat equation and the vertical component is advected by that prescribed smooth shear. Large positive initial production alone gives no singularity test.

## A normalization check

The archived FactorNS056 module [2] uses (a² + b² + 4c²)/2 for loss and −abc/4 for transfer. With the same inputs it would give D = 432 and P = −432. This paper uses Note 02 throughout. Its formulas were checked directly by trigonometric averaging. The historical Lean module cannot certify those coefficients as written.

---


# 3 · A region with no stretching

OpenAI constructs a flow starting from rest with a smooth compactly supported force [3]. Take viscosity one and τ = 1 − t. The following calculation uses the exact exterior of the local solution within the neighborhood where the final cutoff is one. The word exterior refers to a similarity coordinate. This region still approaches the origin.

## The formula to check

Use cylindrical radius r, height z and azimuthal unit vector eθ. Equations (3.2), (3.5), (10.7) and (A.32) of [3] give, for 0 < h < 1/100,

= u = K eθ        K = B r^(−1−2h) Q(b)        b = 4τ/r²
= Q(b) = ∫ (1+bv)^(−h) dμ(v)        dμ = exp(−v) v^(h) dv / Γ(1+h).

Here B = 2^(1/2+h) c∞ > 0, v runs from zero to infinity and μ has mass one. The exterior condition is X = r²/(2q) > Xext, where q − z² q^(2h) = τ. Proposition 10.1 preserves this field near the origin for all sufficiently late times.

## A signed measurement

The only vorticity component is axial. Differentiate rK and divide by r. The factor Q + bQ′/h simplifies inside the integral. With G(b) = ∫ (1+bv)^(−h−1) dμ(v),

= ωz = −2h B r^(−2−2h) G(b)
= ∂t ωz = −8h(1+h) B r^(−4−2h) ∫ v(1+bv)^(−h−2) dμ(v).

Both signs are strictly negative. Exponential decay justifies differentiation. At fixed r and z, ∂t(|ω|²/2) = ωz ∂t ωz > 0. This statement holds only while the point lies in the stated open region.

Since u is independent of z, (ω · ∇)u = 0. Since ω is axial and independent of angle, (u · ∇)ω = 0 as well. The local residual is zero by (3.5). The radial heat equation gives ∂t ω = Δω here. Equivalently, Δ(|ω|²/2) exceeds |∇ω|². Diffusion can increase a local value while dissipating the global integral. Nothing here assigns the origin of the entire singularity to diffusion.

---


# 4 · How much can a shrinking shell hold?

Take a fixed R₀ large enough that R₀²/4 > Xext. Write d = 1/2 − h. Choose the moving cylindrical shell

= R₀√τ < r < 2R₀√τ        |z| < (τ/2)^(d).

The coordinates in [3] satisfy τ = q(1 − η²) and z = q^(d) η, so q ≥ τ. If q > 2τ then η² > 1/2, hence z² > (2τ)^(2d) / 2 ≥ (τ/2)^(2d), since d ≥ 1/4. This contradicts the height restriction. Thus q ≤ 2τ, including at the boundary.

Consequently X > R₀²/4 and the shell lies in the exact exterior for all sufficiently small τ. Its dimensions shrink to zero, so the spatial and temporal cutoffs leave it unchanged. The parameter b stays between 1/R₀² and 4/R₀². Both H and G are positive and bounded away from zero on this compact interval.

## Proposition 1   /   A lower bound from one shell

The shell volume is proportional to τ^(3/2−h). Squaring the velocity and vorticity on page 3 and multiplying by that volume gives

| Shell quantity | Power of τ | Limit |
| Kinetic energy | 1/2 − 3h | Zero |
| Enstrophy | −1/2 − 3h | Infinity |
| Integrated stretching | Identically zero | Zero |

In fact the first two are exact powers times fixed positive constants. Substitute r = √τ ρ and z = τ^(d) ζ. The integration region becomes fixed and b = 4/ρ². The global enstrophy dominates the shell integral by nonnegativity. For some c > 0,

= √τ Z(t) ≥ c τ^(−3h) → ∞.

This is a lower bound. Faster growth elsewhere remains possible. The moving integral and the fixed-point derivative on page 3 are separate calculations. Page 25 separates the moving boundary term from the field change.

---


# 5 · What can two circles tell us?

> Suppose I can measure the velocity at just the two edges of the shell. How little enstrophy could the fluid between them have?

Take a = R₀ and b = 2R₀. The strict exterior margin on page 4 also covers the edges. At each permitted height, orient both circles counterclockwise as viewed from above. Write Γ(r) = 2πrK for the circulation. Absorb the power of r into the heat factor on page 3 and set r = ρ√τ.

= rK = B ∫ (r² + 4τv)^(−h) dμ = B τ^(−h) M(ρ)
= M(ρ) = ∫ (ρ² + 4v)^(−h) dμ        δ = M(a) − M(b) > 0.

The integrand of M strictly decreases in ρ for h > 0. Set F = 2πBδ, A = π(b² − a²) and H = 2^(1−d). The horizontal area is Aτ and the full height is Hτ^(d).

## From circulation to a lower bound

Radial integration gives the signed axial flux, as shown on page 6. Subtract the inner circulation from the outer circulation.

= ∫ ωz dA = Γ(b√τ) − Γ(a√τ) = −F τ^(−h).

Fix a height. Write m for the mean axial vorticity on that section. Integrating (ωz − m)² ≥ 0 gives ∫ ωz² dA ≥ (∫ ωz dA)² / (Aτ). The same flux passes through every section. Integrate over height and divide by two. Since the vorticity is axial here, the shell enstrophy satisfies

= Z_S ≥ [H F² / (2A)] τ^(−1/2−3h).

## A constant without quadrature

Integrate h(s + 4v)^(−h−1) from a² to b² and bound it below by its value at b² times the interval length. The resulting function of v is convex. Jensen’s inequality and the mean 1 + h of μ give

= δ ≥ h(b² − a²) [b² + 4(1 + h)]^(−h−1).

This route needs no time derivative or pointwise curl sign. At h = 0 the two circulations agree and the bound becomes zero.

---


# 6 · From velocity to circulation

> Why can two circles tell me anything about the fluid between them?

Freeze time and height inside the shell. Write s = x² + y² and g(s) = K(√s)/√s for s > 0. The inner radius is positive, so the value assigned at the axis is irrelevant. At this instant the horizontal velocity components are

= u₁(x,y) = −y g(s)        u₂(x,y) = x g(s).

## Two ways to measure rotation

First, move once around a circle of radius r along γ(θ) = (r cos θ, r sin θ), with θ increasing from 0 to 2π. The velocity is tangent to the circle. Its dot product with γ′ is constant, so the line integral is

= Γ(r) = ∫ u(γ(θ)) · γ′(θ) dθ = 2πr²g(r²) = 2πrK(r).

Second, differentiate the Cartesian components. The axial curl depends only on radius. Below, ωz(r) denotes its value at (r, 0).

= ωz = ∂x u₂ − ∂y u₁ = 2g(s) + 2s g′(s)
= dΓ/dr = 2πr [2g(r²) + 2r²g′(r²)] = 2πr ωz(r).

## The signed flux

Let r₁ = a√τ and r₂ = b√τ denote the physical radii from page 5. Integrate the last derivative between the two edges. The fundamental theorem of calculus gives

= ∫ from r₁ to r₂  2πr ωz(r) dr = Γ(r₂) − Γ(r₁).

The factor 2πr comes from integrating the polar area element r dθ dr. For the squared curl, the same angular integral gives 2πr ωz(r)². This explains why a one-dimensional integral captures the entire cross-section.

The proof uses differentiability of g at the squared radii and integrability of the weighted curl. It never crosses the axis. Reversing the order of the edges changes the sign of the flux. Squaring the flux in the next step removes that sign, so checking the orientation here matters.

---


# 7 · From one shell to all of space

> How much do I need to know about the fluid outside the two circles?

At each fixed regular time write W(x,y,z) = |ω(x,y,z)|². Assume W is integrable over all space. On the shell, the pure swirl on page 6 gives W = ωz(r)². We need only nonnegativity and integrability elsewhere.

## The Cartesian shell

Use r = √(x² + y²) and heights z₁ < z₂. Let S consist of points satisfying r₁ < r ≤ r₂ and z₁ < z ≤ z₂. The half-open convention gives the same integral as the open shell because its boundary has zero volume. Page 4 gives a strict exterior margin even at the edges.

For any integrable radial density f on the annulus, multiply by its indicator and use x = r cos θ and y = r sin θ. The Jacobian is r. Mathlib’s polar theorem integrates from −π to π and accounts for the omitted ray, which has zero area. The angular integral supplies the other factor, 2π.

= ∫ over the annulus f(r) dx dy = ∫ from r₁ to r₂  2πr f(r) dr.

The density in the shell is independent of height. Product integration therefore gives

= ∫ over S W dx dy dz = (z₂ − z₁) ∫ from r₁ to r₂  2πr ωz(r)² dr.

## The global lower bound

Set π(r₂² − r₁²) = Aτ and z₂ − z₁ = Hτ^(1/2−h). Suppose the outer circulation minus the inner circulation is −Fτ^(−h). Applying the radial inequality and then using W ≥ 0 gives

= Z(1 − τ) ≥ ½ ∫ over S W ≥ [HF² / (2A)] τ^(−1/2−3h).

For fixed positive A, H, F and h, this implies √τ Z(1 − τ) → +∞ if the hypotheses hold at every sufficiently late time. The inequality gives no upper bound on what the rest of the fluid contributes.

---


# 8 · Why the two circulations differ

> Could the scaling be right and the coefficient still vanish?

The answer depends on h. When h = 0, both circles have the same circulation. For h > 0, the heat profile gives a strict difference at every pair of distinct positive radii.

## The integral in the source

Equation (A.32) of [3] uses the probability density e^(−v) v^(h) / Γ(1+h) on v > 0. Write μ for this measure. To keep the heat factor distinct from the height coefficient H, denote it here by Q. Introduce a second integral I for positive x and nonnegative z.

= I(x,z) = ∫ (x + zv)^(−h) dμ(v)        Q(z) = I(1,z).

The integrand is bounded above by x^(−h). The gamma integral is finite, so I converges. In particular Q(0) = 1 and Q(z) > 0. Taking x outside the power gives I(x,4) = x^(−h) Q(4/x).

## The circulation at a moving radius

Let s = r² as on page 6. The source uses r²/2 as its radial variable. With B = 2^(1/2+h) c∞ the two conventions give the same velocity K = r g(s), where

= g(s) = B s^(−h) Q(4τ/s) / s.

The circle formula on page 6 gives Γ(r) = 2πs g(s). Put r = ρ√τ. Then 4τ/s = 4/ρ² and all the time dependence factors out.

= Γ(ρ√τ) = 2πB τ^(−h) I(ρ²,4).

For 0 < a < b, the integrand at x = a² strictly exceeds the one at x = b² for every v > 0. The difference is integrable and positive on a set of positive measure. Thus for B > 0,

= F = 2πB [I(a²,4) − I(b²,4)] > 0
= Γ(b√τ) − Γ(a√τ) = −F τ^(−h).

The coefficient is independent of τ. This proves the sign and scaling used on page 7 without numerical integration.

---


# 9 · Differentiating the heat integral

> The shell moves toward the axis. Can we justify the curl integrals at each time without a bound that stays finite all the way to the endpoint?

Keep h > 0. Write Q with its parameter displayed as Qₕ, since differentiating the integral changes that parameter. Write kₕ for the integrand before division by Γ(1+h).

= kₕ(z,v) = exp(−v) v^(h) (1 + zv)^(−h).

## A single bound for all positive z

For v > 0 and z > 0, direct differentiation gives

= ∂z kₕ(z,v) = −h exp(−v) v^(h+1) (1 + zv)^(−h−1).
= |∂z kₕ(z,v)| ≤ h exp(−v) v^(h+1).

The right side integrates to h Γ(h+2). This bound permits differentiation under the integral sign. The differentiated integrand equals −h times the original kernel with parameter h+1. Dividing by Γ(1+h) and using Γ(h+2) = (h+1)Γ(h+1) gives

= Qₕ′(z) = −h(1+h) Qₕ₊₁(z).

The shifted profile is continuous for positive z because the same argument proves its differentiability. At zero, dominated convergence gives Qₕ₊₁(0) = 1 as the right limit. The derivative therefore extends from the right with value −h(1+h). The source gives the corresponding derivative formulas in [3], equations (A.34–35).

## Why both curl integrals exist

Fix τ > 0. The formula for g on page 8 now gives a continuously differentiable function of s > 0. By page 6 the axial curl is continuous on every closed interval of radii with 0 < r₁ ≤ r₂. The weight 2πr is continuous there as well. Consequently both integrals are finite.

= ∫ from r₁ to r₂  2πr |ωz(r)| dr        ∫ from r₁ to r₂  2πr ωz(r)² dr

These are statements at each fixed time. Their bounds may grow as the inner radius shrinks. That is consistent with the divergence on page 7.

---


# 10 · Where the cutoff leaves the swirl intact

> Two fields can agree at a point and have different curls there. How much agreement do we actually need?

Fix a time and work in Cartesian space. In the notation of [3], A is the vector potential, B is the azimuthal coefficient and χ is the combined spatial and temporal cutoff. These symbols are local to this page. Equation (10.4) gives

= U = curl(χ A) + (χ B) eθ.

The cutoff acts on the potential before differentiation. A derivative of χ can contribute where the cutoff changes. We need to show that each point of the closed shell has a neighborhood where that contribution vanishes.

## Why the edges are safe

Take 0 < a < b with a² > 4Xext. Use the full closed shell between a√τ and b√τ with |z| ≤ (τ/2)^(1/2−h). The argument on page 4 gives q ≤ 2τ, hence

= X = r²/(2q) ≥ a²/4 > Xext.

For all sufficiently small positive τ, we also have 2τ < q* and the entire shell lies strictly inside the fixed box where χ = 1. The coordinate q is positive and continuous in z at fixed τ. Thus the inequalities r > 0, q < q* and X > Xext persist in a neighborhood of each point, even at the two circles and the top and bottom faces.

## From the potential to the full curl

The exterior data in (3.5) give A = 0 and B = K throughout that neighborhood. The localized potential χ A vanishes there, so its curl vanishes too. The remaining term K eθ is the explicit swirl on pages 6 and 8.

Take each of the six Cartesian partial derivatives in the curl formula along its coordinate line. Local equality gives equality of each derivative. The swirl has zero vertical velocity and no height dependence. Consequently,

= U = (−y g(s), x g(s), 0)        curl U = (0, 0, ωz)
= |curl U|² = ωz²        s = x² + y².

The neighborhood may depend on the point and time. The time threshold works for the whole shell.

---


# 11 · What Lean checked

The proof starts with the exterior data and cutoff representation in [3]. It derives velocity and curl agreement on the shrinking shell. The comparison with global enstrophy uses nonnegativity outside the shell.

| Lean theorem | Verified step |
| thetaVelocity and cutoffLocal | Convert K eθ into Cartesian components and eliminate the curl of the locally zero potential. |
| shellAgreement and lateAgreement | Establish neighborhood equality at every point of the closed shell for all sufficiently late times. |
| curlLocal and swirlCurl | Transfer all six partial derivatives used by curl and compute the three components. |
| physicalShell | Verify spatial differentiability of both fields on the shell, equality of velocity and equality of the full curls. |
| finiteVorticity and localizedLimit | Derive finite enstrophy from continuous curl and compact velocity support, then apply the shell estimate. |

## What is supplied by the source?

The predicate sourceSlices records the coordinate relations in (3.2), positivity and continuity of q, and the exterior formulas for A and B in (3.5). It also records the cutoff representation (10.4) with a fixed box where the cutoff is one. It does not assume that the localized velocity or its curl agrees with the swirl on the shell.

For the limit, assume positive c∞, 0 < h < 1/100 and the positive thresholds on page 10. Choose 0 < a < b with a² > 4Xext. For each sufficiently late time, assume continuous curl and compact spatial support of the velocity, as supplied by smoothness and support in Proposition 10.1. Outside the velocity support the field vanishes locally, so its curl vanishes there too. The squared curl is continuous with compact support and has finite integral. Lean concludes

= √τ Z(1 − τ) → +∞.

## Scope of the audit

In edition 010 we compared 91 theorem statements with separate specifications using shared definitions. The final theorem uses only propext, Classical.choice and Quot.sound. This count covers our work. The imported library and source theorems were not separately replayed. The Jensen estimate and the unforced comparison remain paper arguments.

---


# 12 · Which assumptions can we check directly?

I wanted to know whether the swirl I used is the one in OpenAI’s code. If the two formulas differ by a power of the radius, the estimate could change as the shell shrinks.

## The same coordinates and heat profile

I used OpenAI’s NavierStokesAndEuler at revision f9e8bc5b38b6 with Lean 4.34.0-rc2 and its pinned Mathlib. We write τ for time left, so we evaluate their field at time 1 − τ. Their radial energy is r²/2.

| Lean result | What it checks |
| coordsOA and scaleAt | Their scale q obeys both coordinate identities used to bound the height of the shell. |
| profileOA and amplitudeOA | Their radial heat profile at parameter 1 + h gives our formula, including the factor of 2 in the radial scale. |
| velocityAt and lateOA | Off the axis the heat velocity has the stated Cartesian components. Given the exterior and local agreement, the two velocities agree near each shell point. |
| regularOA and candidateLimit | Their whole-space candidate conditions give continuous curl and compact support in our coordinates. With the local hypotheses and positive normalization, √τ Z tends to infinity. |

## How do we keep track of the field?

OpenAI’s construction uses a sequence of choices called a schedule. The sequence determines the local fields and the velocity after the cutoff. If we pick a new sequence at each step, we have no reason to expect the two velocities to agree.

The joint theorem gives both fields together. It names a coefficient C without giving its sign in the statement. I went back to the choice of profile for the sign, then used one schedule for the entire calculation.

> Is the velocity in the enstrophy estimate the one OpenAI constructs? Pages 13 and 14 follow the coefficient and the field separately and then put them together.

---


# 13 · Why the coefficient is positive

If C were zero, both circulations on page 8 would vanish. I wanted to know where its sign comes from and whether we were using the same C in both calculations.

## What cancels at the switch?

Write L > 0 for the control radius, s for the logarithmic switch location, α = 1/2 + h and B for the outgoing power constant. OpenAI proves B > 0 in OutgoingTail.powerConstant_pos. Their heat edit starts with amplitude B exp(−αs). The physical switch radius is K = L exp(s). Their normalization multiplies the amplitude by K^(α).

= C = B exp(−αs) (L exp(s))^(α)

  = C = B L^(α) exp(−αs + αs) = B L^(α) > 0.

The two explicit factors involving s cancel. This calculation holds B, L and h fixed. It does not say that changing the construction leaves those quantities unchanged.

OpenAI already proves the cancellation for the outgoing profile in RenormalizedHeatMoment.outgoing_amplitude_eq_heat. We check it directly for the tail data to use it in the enstrophy estimate.

## Where the same field enters

In Lean, simplifyOA checks the cancellation. The theorem witnessPositive takes OpenAI’s NominalProfile.Witness and gets L > 0 from its controls. We no longer have to supply a radius or assume the sign of C.

The theorem witnessGrowth uses the coefficient from that record in the exterior velocity. The compact velocity u has to agree with the local velocity v near the origin. The conclusion is about that same u.

= C > 0  and  √τ Z(u, 1 − τ) → +∞.

The theorem sourceIdentity checks by direct reduction that our C equals BaseExterior.nominalHeatNormalization. The theorem actualSign applies the sign proof to ActualPrimary.nominal, the profile used in the construction.

> Lean proves C > 0 for the actual profile without any extra assumptions. How do we know the compact velocity uses that profile?

---


# 14 · One schedule for both velocities

I started with a question about two flows that could give us the same measurements. Here I needed to check the reverse. Could I follow one flow through several formulas and still be measuring the same thing?

## The selection in Lean

The theorem selectedGrowth chooses one schedule a and one force f. The schedule comes from LocalResidualFlatness.selected_schedule. We use that choice twice.

| Source result | What it supplies |
| selected_compact_candidate | The compact velocity u, pressure and force satisfy the whole-space candidate conditions at viscosity one. |
| properties_of_schedule | The local velocity v has the required decomposition and exterior formula for the same a and the coefficient on page 13. |
| localized_eq_raw | From time 3/4 until time 1 the two velocities agree on a fixed open neighborhood of the origin. |

For sufficiently small τ > 0 the whole shell fits inside that neighborhood. Its circulation gives the bound on page 7. Since squared vorticity is nonnegative, the rest of the fluid cannot lower that bound.

= √τ Z(u, 1 − τ) → +∞  as τ → 0 from above.

The conclusion is an existence statement for the constructed fields. The proof does not require the reader to supply a velocity or assume its exterior behavior. Z uses our Cartesian curl and product volume in the coordinates of page 12. We have not proved a separate measure conversion to another definition of enstrophy.

## Build record

The earlier build compiled the 535 project modules needed here in a separate environment. In separate copies of ComparatorDefinitions and ComparatorBridge, we changed only imports to load a smaller part of Mathlib. The definitions and proofs match the pinned source. Page 17 gives the fresh check of selectedGrowth.

---


# 15 · What a full cycle can tell us

Alpöge and Buckmaster study an unforced flow starting with smooth data [4]. Given a nonzero recurrent similarity profile, their Theorem 1.1, equation (1.6), gives the following estimates on the whole space for viscosity one, T = 1 and some κ > 0.

= ‖∇u‖₂ ≍ τ^(−1/4)        ‖∇(u − u*)‖₂ = O(τ^(κ−1/4)).

Here ≍ means the ratio stays between positive constants. We write u* = τ^(−1/2) W(s,x/√τ), with s = log(1/τ). After a period L in s, the profile repeats up to an orthogonal transformation. Such a transformation preserves the integrated squared gradient.

## Proposition 2   /   A check at matching phases

For the finite-energy divergence-free solution, 2Z = ‖∇u‖₂². A change of variables and the triangle inequality give

= √τ Z(t) = A(s) + O(τ^(κ))        A(s) = ‖∇W(s)‖₂²/2.

Indeed the scaled gradient norms differ by O(τ^(κ)) and both are bounded, so their squares have the same error order. A is periodic and bounded away from zero by (1.6) and recurrence. At a fixed phase s₀ put τₙ = exp(−s₀−nL) and tₙ = 1 − τₙ. Then Z(tₙ₊₁)/Z(tₙ) tends to exp(L/2). Since J = 0,

= ∫ from tₙ to tₙ₊₁ (P − νD)/Z dt → L/2.

The integral is the log ratio of endpoint enstrophies. It records the net excess of stretching over loss. The rate estimate alone does not imply pointwise growth at every time. The stronger phase conclusion uses gradient convergence.

## What separates the two examples

In [4] the rescaled quantity stays between positive constants. In [3] even the pure-swirl shell makes it unbounded. This difference survives fixed changes of units. It does not show that forcing causes the different rates. The authors also use different geometries and initial data.

---


# 16 · Separating the force from stretching

A sign reversal has a blind spot when a force is present. At a fixed instant evaluate the enstrophy rate for initial velocity a u, keeping the same instantaneous force f. Each probe evaluates a separate initial condition. Write Q(a) for the rate and O(a) for its odd part.

= Q(a) = a³P − νa²D + aJ        O(a) = [Q(a) − Q(−a)]/2.

At one amplitude, O(1) measures P + J. A second amplitude separates the two. Solving the two linear equations gives

= P = [O(2) − 2O(1)]/6        J = [8O(1) − O(2)]/6.

This extends the original diagnostic by elementary interpolation. It needs four rate evaluations with fixed forcing. It cannot recover both terms from one observed rate. The distinction matters for comparing a forced solution with an unforced one.

## A global check on the local result

Let Z₀ > 0 be a fixed reference enstrophy and define B(t) as the integral of (P − νD)/(Z₀ + Z) from a fixed regular time t₀ to t. The contribution of smooth forcing to the log balance is bounded on this finite time interval, since

= |J|/(Z₀ + Z) ≤ √(2Z) ‖curl f‖₂/(Z₀ + Z) ≤ ‖curl f‖₂/√(2Z₀).

Thus B(t) differs from log[(Z₀ + Z(t))/(Z₀ + Z(t₀))] by a bounded amount. Dividing by log(1/τ) as τ tends to zero gives three tests.

| Example | Limiting normalized integral |
| Ward, fixed finite endpoint | 0 |
| Alpöge–Buckmaster, assuming (1.6) | 1/2 |
| OpenAI, from the shell | Lower limit at least 1/2 + 3h |

So global stretching must accumulate in excess of dissipation even though the shell has zero stretching. This argument does not locate the contributing region or exclude indirect effects of the force.

---


# 17 · How much was already known?

Ali Bouzekri already states this exponent [7]. At the end of §5.3 on page 24 he gives the size of the integral of squared vorticity for OpenAI’s forced solution. His integral is twice what I call Z.

= 2Z(1 − τ)  has order  τ^(−1/2−3h).

Taking that estimate as written, multiplying by √τ and dividing by two gives order τ^(−3h). Since h is positive, the limit on page 14 follows. The factor of two has no effect on that conclusion.

## What is left to check?

On page 22 Bouzekri says that §5 gives leading-order calculations and leaves the proofs incomplete. He also flags logarithmic factors for the oscillatory pulses. The displayed comparison for squared vorticity has no explicit logarithm.

My question is narrower. Suppose I keep only the part of the flow where the exterior formula is exact. How much can I tell from the two circles there?

= Z(1 − τ) ≥ [HF² / (2A)] τ^(−1/2−3h).

The bound on page 7 uses the circulation difference, the area and the height. There is no need to decide which region contributes the most. Even if I discard the rest of the integral, this shell gives enough for divergence. The stretching density is zero there by the calculation on page 3. An upper bound on the whole integral would take more work.

## A fresh check of the proof

In edition 011 we rebuilt the ten Lean files for the growth proof from source. A separate statement checked that the same schedule supplies the candidate and the local formulas, that the coefficient is positive and that the limit uses the compact velocity at time 1 − τ. Lean then replayed all 178 declarations from the ten compiled files together, including generated declarations.

This check used the same Lean kernel and existing upstream libraries. The final theorem states the limit. The quantitative inequality appears in globalFromEdges under the shell hypotheses. Page 18 adds the proof of zero stretching.

The literature search did not turn up the same two-circle proof for this solution. That leaves priority for the argument open.

---


# 18 · Is the vortex stretching there?

The two circles tell me how much rotation the shell has to contain. They do not tell me whether the velocity changes along the vortex. For that I need to look in the direction the vorticity points.

## The statement for the selected flow

Use the velocity, schedule and force on page 14. Fix any 0 < a < b with a² > 4Xext. For all sufficiently small τ > 0, at every point p in the closed shell

= a√τ ≤ r ≤ b√τ,  |z| ≤ (τ/2)^(1/2−h),

the spatial derivative exists. Write U(p) = u(1 − τ, p) and ω = curl U(p). The stretching vector and its contribution to the enstrophy equation both vanish.

= DU(p) ω = 0,  ω · [DU(p) ω] = 0.

The time threshold can depend on a and b. Once they are fixed, the same threshold works for the whole shell, including the inner and outer walls and the top and bottom faces. Taking a = R₀ and b = 2R₀ covers the shell on page 4.

## Why the vector vanishes

Near p the velocity has the form (−y g(x²+y²), x g(x²+y²), 0). Its curl points along the z axis or is zero. Hold ω fixed at its value at p and follow the straight line

= L(s) = p + s ω.

The first two coordinates stay fixed. For small enough |s|, the exterior formula holds along the line, so U(L(s)) is constant. Its derivative at zero is DU(p) ω by the chain rule. This also explains why equality in a neighborhood matters at the boundary. A value on one face alone would not determine the derivative across it.

## What Lean verified

swirlNoStretch proves the local argument. selectedNoStretch applies it to the same compact field for which √τ Z diverges. Both statements were checked against separate specifications and replayed in Lean.

The statement is local in space. It allows stretching elsewhere. Page 19 checks the time derivative and diffusion at a fixed point.

---


# 19 · What changes at a fixed point?

If I move the measuring point inward with the shell, I might just be finding stronger rotation closer to the axis. What happens if I leave it where it is?

## A derivative in physical time

At any sufficiently late time t, pick any point p in the closed shell on page 18. Hold p fixed as time varies. Write ωz for the axial vorticity there and Δ for the sum of the three Cartesian second derivatives. For the selected field at viscosity one, Lean gives

= ωz < 0,  ∂t ωz = Δωz < 0,
= ∂t |ω|² = 2ωz Δωz > 0.

The sign matters. The axial component becomes more negative, so its square increases. The other two components vanish locally. The stretching vector vanishes at the same point. The local growth rate of half the squared vorticity is exactly ωz Δωz.

## How to check the signs

Put s = x² + y², b = 4(1 − t)/s and F(b) = hQ(b) + bQ′(b), using Q on page 3. Write Fₕ for F at parameter h. The slope bound for Q gives Fₕ > 0. Differentiating Q gives −h(1 + h) times Q at h + 1. Hence Fₕ′ = −h(1 + h) Fₕ₊₁ < 0.

= ωz = −2B s^(−h−1) F(b),  ∂t ωz = 8B s^(−h−2) F′(b).

The profile equation gives (h + 1)F + bF′ = −Q′. Thus s ∂ωz/∂s = −2B s^(−h−1) Q′. Differentiating this last expression in s and multiplying by four gives exactly ∂t ωz. The factor four comes from adding the x and y second derivatives, as checked in radialLap. The z derivative is zero.

## Why a boundary point works

The exterior and cutoff conditions still hold near the point for a short interval of time, even if the moving shell passes it. temporalOA supplies this agreement. selectedDiffusion combines it with the growth and zero-stretching results for one schedule.

The claim concerns the instantaneous rate. A fixed point need not remain inside the shell up to time one. The calculation neither locates the global stretching nor identifies the cause of the entire singularity.

---


# 20 · How much does diffusion contribute?

If viscosity dissipates enstrophy, how can the squared vorticity be increasing where there is no stretching? I want to compare the two terms at the same point.

## The local balance

Write e = |ω|²/2 and let D be the sum of the squares of all nine spatial derivatives of the three components of ω. At viscosity one, Δe is the local contribution from diffusion of e, and D is the gradient dissipation. On the closed shell of page 18, Lean verifies

= 0 ≤ D < Δe,
= ∂t e = Δe − D = ωz Δωz > 0.

Both factors on the right are negative by page 19. This gives the exact amount by which diffusion exceeds the gradient loss. It does not give a uniform positive lower bound independent of the point or the time.

## Why all nine terms count

Near each point the first two components of curl vanish, so all six of their spatial derivatives vanish there. This step needs agreement in a neighborhood. Knowing the two values at one point would leave their derivatives undetermined.

For the remaining component, write w = ωz. On a line parallel to any coordinate axis, the ordinary product rule gives

= (w²/2)″ = (w′)² + w w″.

Adding the three coordinate identities gives Δe = D + w Δw. In Lean, halfSecond and lapHalf give the product rule, flatGrad handles the zero components and shellBalance joins the results. selectedBalance uses the same velocity, force and schedule as the enstrophy limit.

## A point and a region answer different questions

The Laplacian redistributes enstrophy. Its integral over all space vanishes for a smooth compactly supported field. Over a smaller region, the boundary flux matters. The inequality here is pointwise. Page 25 accounts for the motion of the boundary.

---


# 21 · What carries over to prime sums?

In the fluid calculation I squared a signed quantity and differentiated twice. What changes if I take three consecutive readings from the prime calculation instead?

## A discrete product rule

For a real sequence f, write δ²f(n) = f(n + 1) − 2f(n) + f(n − 1). Let A be the step into n and B the step out. Set C = (A² + B²)/2. Expanding the squares gives

= δ²(f²/2)(n) − C = f(n) δ²f(n).

This is the same product rule in difference form. C uses the two individual steps. Squaring their average would give a different answer. The index n counts integers. There is no physical time derivative in this calculation.

## The prime-only reading

Take a(k) = log k for a prime k and zero otherwise. Following the prime-only reading in the FACTOR notes, put

= R(n) = ∑ over 1 ≤ k ≤ n of (a(k) − 1)/(2k).

The incoming step is (a(n) − 1)/(2n). Subtract it from the next step and clear the positive denominator.

= 2n(n + 1) δ²R(n) = 1 + n a(n + 1) − (n + 1) a(n).

For a prime n ≥ 3, the next integer is even and exceeds two. The right side becomes 1 − (n + 1) log n < 0. At a composite n ≥ 3 it is at least one. This reading assigns zero weight even to composite prime powers such as 8 and 9.

## What sets the sign?

When R(n) is negative, the difference δ²(R²/2)(n) − C is positive exactly at a prime n ≥ 3. If the reading is positive, the signs reverse. At zero the difference vanishes. Lean checks the product rule, both curvature signs and the negative-reading equivalence in PrimeDifference.

The prime weights already specify which integers are prime. This result describes the effect of those weights on the neighboring readings. It supplies no independent prediction of the next prime.

---


# 22 · What happens if I move the zero?

Adding a constant to all three readings leaves both steps unchanged. It also leaves δ²R unchanged. But the factor R(n) in the product rule changes. I can test the effect by measuring all three values from the same past average.

## Hold the past average fixed

Let H(n) be the average of R(0) through R(n − 1), with R(0) = 0. Write θ(n) for the sum of log p over primes p ≤ n. Counting how often each step enters the past average gives

= 2n [R(n) − H(n)] = θ(n) − n.

Fix n and set g(j) = R(j) − H(n) for all three neighboring indices j. Because the offset is constant, C and δ²R are unchanged. Lean combines the two identities for every n ≥ 1.

= 2n [δ²(g²/2)(n) − C] = [θ(n) − n] δ²R(n).

At a prime n ≥ 3, the left side is positive exactly when θ(n) < n. This is an equivalence. It leaves the sign of θ(n) − n to be determined separately. Page 23 lets H change at each index and recalculates both steps.

## Five readings before centering

| n | R(n) | δ²R(n) | δ²(R²/2) − C |
| 7 | −0.640102 | −0.130065 | +0.083255 |
| 8 | −0.702602 | +0.006944 | −0.004879 |
| 9 | −0.758158 | +0.005556 | −0.004212 |
| 10 | −0.808158 | +0.113541 | −0.091759 |
| 11 | −0.744617 | −0.105207 | +0.078339 |

The last column uses the original R. The change at 10 reflects the prime weight about to enter at 11. These rounded examples illustrate the algebra. The Lean proofs do not use numerical samples.

The common step in both problems is to subtract the squared-gradient term and inspect the signed product that remains. The fluid sign comes from the heat profile. The arithmetic sign comes from the weights and the choice of reference level.

---


# 23 · Let the history move

What if I update the average every time I take a reading? I have to change both steps in the squared-difference term. Otherwise I would be comparing two different measurements.

## The correction at one integer

Keep the prime-only reading R and past average H from pages 21–22. Set Y(n) = R(n) − H(n). For any sequence f, let E(f,n) denote δ²(f²/2)(n) minus the average of the two squared steps of f. Page 21 gives E(f,n) = f(n) δ²f(n).

At index n, the fixed comparison uses g(j) = R(j) − H(n) at all three positions. In the moving comparison each position uses its own average. Since Y(n) = g(n),

= E(Y,n) − E(g,n) = −Y(n) δ²H(n).

The mean itself moves by H(n + 1) − H(n) = Y(n)/(n + 1). So a change in the slope of the mean matters even when both readings agree at the center.

## Does the sign change?

For n ≥ 3, substitute Y(n) = [θ(n) − n]/(2n) at each of the three indices. Lean gives the exact second difference, with a(n) the prime-only log weight.

= 2n(n + 1) δ²Y(n) = 2θ(n − 1)/(n − 1) + n a(n + 1) − (n + 2) a(n).

At a composite n the final term vanishes. The past sum already contains log 2, so the right side is positive. At a prime n the next weight vanishes, and θ(n − 1)/(n − 1) ≤ log n. This leaves a strictly negative result.

The constant 1 in the numerator on page 21 has become twice the previous average log weight. The coefficient multiplying −a(n) has increased by one. These changes preserve the curvature signs. At a prime n ≥ 3, E(Y,n) is positive exactly when θ(n) < n. The same test worked with the frozen average. Neither version decides that last inequality for us.

---


# 24 · What survives over a window?

The correction can be positive at one index and negative at the next. I wanted to know what was left after adding them.

## A weight from the average update

Write d(n) = H(n + 1) − H(n). Let C(n) be the moving excess minus the frozen excess on page 23, multiplied by 2/(n + 1). This weight cancels the factor n + 1 in Y(n) = (n + 1)d(n). For n ≥ 1,

= C(n) = 2d(n)[d(n − 1) − d(n)]
= C(n) = d(n − 1)² − d(n)² − [d(n) − d(n − 1)]².

Adding from k + 1 through k + N cancels all the intermediate squares in the first difference. The squared changes remain.

= ∑ C(n) = d(k)² − d(k + N)² − ∑ [d(n) − d(n − 1)]².

This part uses only the average update. The prime weights enter through the particular values of the steps.

## Where the window starts matters

For the prime-only reading, R(0) = 0 and R(1) = −1/2. Thus d(0) = 0 and d(1) = −1/4. For every N ≥ 1 the first squared change alone gives

= ∑ from n = 1 to N of C(n) ≤ −1/16 − d(N)² < 0.

| n | Frozen excess | Moving excess | C(n) |
| 2 | −0.030433 | +0.015665 | +0.030732 |
| 3 | +0.028481 | +0.040274 | +0.005896 |
| 4 | −0.051326 | −0.052668 | −0.000537 |
| 5 | +0.023067 | +0.027633 | +0.001522 |

At 2 the sign actually changes. It is followed by another prime. This is why the sign result starts at 3. The negative sum includes index 1 and the stated weight. Pages 27–30 check later windows with the same weight.

---


# 25 · Move the walls independently

I can freeze the fluid and move the shell. I can also freeze the shell and let the fluid evolve. How do those two measurements add up when both move together?

## Two time arguments

Let τ = 1 − t and d = 1/2 − h. Write M(τ,u) for the integral of |ω|²/2 at physical time 1 − τ over a shell with radii a√u and b√u and half-height (u/2)^(d). The actual moving shell has u = τ. Use the same a, b and velocity as on page 18.

Write K(r) = πr times the square of the model axial vorticity at unit time remaining. This is the explicit swirl profile evaluated at scale one, without assuming that the compact flow has that form at time zero. Put J(v) = ∫ from av to bv of K(r) dr. Then

= M(τ,u) = 2(1/2)^(d) u^(d) τ^(−1−2h) J(√(u/τ)).

Lean verifies this for a neighborhood of each sufficiently late pair (τ,τ). Equality just on the diagonal would not justify differentiating one argument at a time.

## Three physical-time rates

At u = τ write J = J(1), L = J′(1) = bK(b) − aK(a) and P = 2(1/2)^(d) τ^(−3/2−3h). As physical time increases, the varying time remaining decreases at unit speed.

| What changes | Rate of change |
| Field only, walls fixed | I = P [(1 + 2h)J + L/2] |
| Walls only, field fixed | W = P [−dJ − L/2] |
| Field and walls together | I + W = (1/2 + 3h) M(τ,τ)/τ > 0 |

The height change gives −dPJ in W. The inner and outer radial walls give −PL/2. The opposite radial term in I comes from rescaling the profile. They cancel in the sum. The shell volume shrinks at relative rate (3/2 − h)/τ. At fixed scaled coordinates the squared curl grows at relative rate (2 + 2h)/τ. Subtracting gives the same net coefficient 1/2 + 3h. The whole-space upper bound remains open.

selectedTransport retains the local diffusion inequality and zero stretching for the same schedule. It does not assign a separate sign to W.

---


# 26 · The common step and its limits

What do I hold fixed when I compare two measurements? In both calculations I can recover the change I missed by writing down the reference separately.

## Where the boundary terms go

| Prime history | Shrinking shell |
| Freeze H(n) across the three readings, then update H at each index. | Freeze the walls while the field changes, then freeze the field while the walls move. |
| The correction involves the second difference of H. | The wall rate involves the height and both radial edges. |
| Across a weighted window the endpoint squares remain, less a sum of squared changes. | The radial edge terms cancel between two simultaneous rates. The height term remains. |

The squared changes on page 24 resemble a dissipation term because they are nonnegative and are subtracted. They come from averaging and the discrete product rule. No fluid equation was used to prove the prime identities, and the shell proof uses no claim about primes.

## Checks in edition 015

Lean checked 26 theorem statements against separate specifications and replayed 72 declarations, including helpers. The moving history proofs use the prime-only weights from page 21. The shell proof uses the same compatible build of the forced construction as page 14.

An independent numerical calculation formed both excesses from the three readings at each index through 1,000. The weighted sum through 1,000 was approximately −0.0871443431. The four rows on page 24 are rounded values.

The shell check used direct radial integration and varied each time argument separately and together. Two quadrature orders gave 72 rate comparisons in all. The largest observed relative discrepancy was below 2.1 × 10^(−10). Those were illustrative model parameters, not a numerical determination of the construction’s cutoff. These checks do not certify rounding errors.

---


# 27 · Was the first reading deciding the sign?

The weighted sum on page 24 was negative every time I started at 1. What if I leave out the first contribution and keep everything else the same?

Write S(a,b) for the sum of C(n) from a through b, inclusive. I keep the full past average H at each index. Moving the start changes which corrections I add. It does not erase any observations used to form H.

| First index | Result proved in Lean |
| 1 | S(1,b) < 0 for every b ≥ 1. |
| 2 | S(2,b) ≥ 7/576 + 1/(32b) > 0 for every b ≥ 2. |
| 3 | S(3,b) > 0 for every b ≥ 3. |
| 4 | S(4,4) < 0 and S(4,5) > 0. |
| 20 | S(20,b) < 0 for every b ≥ 20. |

## Two ways to remove the initial contribution

The first correction is −1/8. One half comes from the change in the endpoint square and the other half from the squared change of the step. If I remove just the first squared loss, S(1,b) + 1/16 stays strictly negative. Removing the entire correction reverses the sign.

## Why the gain at 2 holds up

Let a(n) be the prime-only log weight from page 21 and d(n) the step of H. Completing a square gives, for n ≥ 2,

= 16(n − 1)n² C(n) = [8n d(n) − (a(n) − 1)]² − (a(n) − 1)².

The elementary bound log n ≤ √(n/2) + 1 gives (a(n) − 1)² ≤ n/2. Dropping the nonnegative square therefore gives

= C(n) ≥ 1/(32n) − 1/[32(n − 1)].

Sum from 3 through b. The terms in between cancel. Since C(2) ≥ 1/36, the result is at least 1/36 − 1/64 + 1/(32b). This proves the second row without estimating the distribution of primes.

---


# 28 · How far do I have to check?

If a window ends negative today, extending it can still change the sign. The question is how much of a change the endpoint can allow.

## An upper limit on any future gain

For a fixed start a and current end b define

= F(a,b) = S(a,b) + d(b)².

From page 24, appending one more correction gives

= F(a,b + 1) = F(a,b) − [d(b + 1) − d(b)]².

So F never increases. Since S(a,b) ≤ F(a,b), once F is negative no later endpoint can make the sum positive or zero. In the other direction, page 27 shows that if S(a,b) ≥ 1/(32b), every extension stays positive.

## Starting at 20

The finite scan suggested this starting point. Lean checks every endpoint from 20 through 41 using rational bounds. At 41 the upper bound for F(20,41) is already negative.

= F(20,41) ≤ −79,705,096,532 / 10^(18).

This is a conservative bound. To enclose log p, find k with 2^(k) ≤ p^(128) ≤ 2^(k+1), take logs and divide by 128. The proof uses rational bounds for log 2 and sums the resulting intervals. It then uses

= 2n(n + 1)d(n) = θ(n) − n

to enclose the steps. The minimum separation of two consecutive intervals gives a lower bound for each squared change. Overlapping intervals contribute a lower bound of zero. The endpoint argument finishes all b beyond 41.

For every start from 2 through 19, Lean verifies a positive window ending by 19. That makes 20 the earliest start after 1 for which every extension is negative.

## Starting at 3

Lean bounds C(3) below by 0.0057, C(4) below by −0.0007 and C(5) below by 0.0014. The first two partial sums are positive and the third is at least 0.0064, above 1/160. The positive extension test now covers every later endpoint.

---


# 29 · How often does either sign occur?

The scan covered every nonempty interval contained in the integers from 3 to 100,000. The starting and ending indices vary independently. The intervals overlap and share the same history.

| All 4,999,850,001 windows | Count |
| Negative | 4,616,108,423 |
| Positive | 383,741,578 |
| Zero or unresolved | 0 |

## Hold the length fixed

| Length | Positive | Negative | Total |
| 1 | 9,591 | 90,407 | 99,998 |
| 8 | 59,172 | 40,819 | 99,991 |
| 100 | 48,217 | 51,682 | 99,899 |
| 1,000 | 39,758 | 59,241 | 98,999 |
| 10,000 | 9,952 | 80,047 | 89,999 |
| 50,000 | 1,285 | 48,714 | 49,999 |

Most windows were negative overall. At length eight, more were positive. Even at length 100 I get opposite signs by moving from the interval 10,000–10,099 to 50,000–50,099. These counts depend on the cutoff and the choice of windows. They do not establish a limiting frequency.

## How the count was checked

Each sum is the difference of two cumulative readings. Integer intervals enclosed each reading using a convergent series for the logarithms. All the intervals for the cumulative readings were disjoint, so ordering them decided every sign. Two counting algorithms agreed. A separate calculation using direct readings checked the first 1,000 corrections.

These are finite computational checks. The all-endpoint results on pages 27–28 have separate Lean proofs. The scan suggested 20. The proof of its minimality uses the earlier positive windows.

---


# 30 · What was hidden by the reference?

When I change the position, timing or reference of a measurement, what information can I recover that I could not see in the original number?

## An exact recovery test

Take any reading f and any reference H. Add the same offset c to the moving and frozen references. At index n, call the difference of the two excesses A(c). Using the product rule on page 21 gives

= A(c) = −[f(n) − H(n) − c] δ²H(n).

If I choose c = f(n) − H(n), I always read zero. That can happen even when the reference changes sharply. Now take two distinct offsets a and b.

= [A(b) − A(a)] / (b − a) = δ²H(n).

Lean verifies this for arbitrary real sequences. The difference recovers the second difference of the reference. It does not determine its absolute level or its first difference. In the prime calculation the original readings already determine H. This is another way to isolate information in those data.

## The comparison with the shell

On page 25 the inner and outer edge contributions cancel between the two rates. The total rate alone cannot tell me either part. By holding the walls fixed in one calculation and the field fixed in another, I can measure them separately.

The arithmetic experiment changes an offset. The fluid experiment changes which variable moves. In both cases the second measurement is useful because I know exactly how I changed the first one. Neither calculation establishes a physical law for prime numbers.

## Checks in editions 016 and 017

For edition 016 Lean compared 164 statements with specifications and replayed 197 declarations including helpers. For the reset tests on pages 31–32, Lean checked another 116 statements and replayed 152 declarations across four modules. Most checks concern rational bounds.

---


# 31 · What if I start the history over?

I kept the same primes in the same positions. I changed how far back the average could see. Then I asked a second question. Should the weight count from the beginning of the data or from the beginning of the window?

## The first reading

Start the corrections at k + 1. The three-point calculation needs the reading at k. I use that reading as the baseline and discard everything earlier. Write r(j) = R(k + j) − R(k). Let h(0) = 0 and let h(j) average r(0) through r(j − 1) for j ≥ 1. In the original units the new reference is R(k) + h(j).

= (k + j)H(k + j) = kH(k) + j[R(k) + h(j)].

This tells me exactly what I removed. For j > 0 the old mean differs from the restarted one by k/(k + j) times the gap between the two group means. I can recover that gap from the two references when k > 0.

## When the weight starts over too

Write dⱼ = h(j + 1) − h(j). Let Aⱼ be the moving excess minus the frozen excess using r and h as on page 23. With j running from 1 to m, Lean gives

= ∑ 2Aⱼ/(j + 1) = −dₘ² − ∑ (dⱼ − dⱼ₋₁)².

The initial step d₀ is zero. The first update is d₁ = [a(k + 1) − 1]/[4(k + 1)], where a(n) is the prime log weight. This cannot vanish. A nonprime has weight zero, log 2 < 1 and log 3 > 1. Every nonempty sum is strictly negative.

The negative sign comes from the initial condition and the averaging rule. The prime calculation ensures the first change is nonzero. The same argument works for any reading with a nonzero first increment.

At starts 2 and 3 every retained sum was positive. After this reset every one is negative. At 20 both stay negative. So even when the sign agrees, it can have a different explanation.

---


# 32 · Which change reversed the sign?

I ran the calculation again with the reference restarted and the original weight left in place. The three calculations use exactly the same indices.

## A window from 114 through 127

| History and weight | Weighted sum |
| Retain both | −0.000000188800 |
| Reset history only | +0.000000104319 |
| Reset both | −0.000007045498 |

Lean proves all three signs. The decimal values are rounded. The first thirteen indices are composite. The last is prime. Resetting just the history changes the sign here. Restarting the weight changes it back.

## Where the positive term comes from

The original weight multiplies each locally weighted term by wⱼ = (j + 1)/(k + j + 1). Call the resulting sum B. With j from 1 to m, summation by parts gives

= B + wₘ₊₁ dₘ² = ∑ [(wⱼ₊₁ − wⱼ)dⱼ² − wⱼ(dⱼ − dⱼ₋₁)²].

Each weight increase is k/[(k + j + 1)(k + j + 2)]. When k > 0 this adds a positive contribution wherever the step is nonzero. In this window it covers both the squared changes and the final term. With the local weight the multiplier is constant and that contribution disappears.

## How often did this happen?

Among all 500,500 windows in 1 through 1,000, the retained sum was positive in 313,649. Restarting only the history made all those negative. It also made 67 previously negative windows positive. The other 186,784 stayed negative. Restarting both gave no positive windows.

I also checked every length from 1 to 8 inside 3 through 100,000. Both resets gave negative sums throughout that test. At length 8 the retained sum was positive in 59,172 of 99,991 windows. These counts are computational. The windows overlap.

The distinction matters for the shell comparison. Changing what I average and changing how I weight it are separate decisions. A matching sign alone cannot tell me which one mattered.

---


# 33 · What did the 67 windows share?

I counted a reversal when the original sum was negative and the sum with the history reset was positive. I kept the original weights in both. How many different events was I actually looking at?

## Nineteen starts around six primes

The 67 windows had 19 distinct starts. Each began with 11 to 19 consecutive composites. For each start the first reversal came at the first prime. Grouping every window by that prime gives

| First prime | Windows |
| 127 | 13 |
| 211 | 1 |
| 307 | 3 |
| 331 | 3 |
| 541 | 21 |
| 907 | 26 |

Take 115 as the start. The sign reverses at 127, 128 and 129, drops out at 130 and returns at 131. Counting all four as separate prime arrivals would give the wrong impression. Some windows end on composites.

## A separate test farther out

I fixed the rules on the next page before checking starts from 1,001 through 10,000. I took every length up to 64 that ended by 10,000. Among 573,984 windows I found 4,038 reversals. These came from 483 starts around 79 first primes. The initial composite runs ranged from 15 to 35.

Again the first reversal for each of those starts came at its first prime. There were also thousands of starts where the first prime gave no reversal. Page 37 gives counterexamples farther out.

Two programs agreed on the locations. One used interval bounds on the updates. The other formed both excesses directly from the readings. The windows overlap, and the second test says nothing about longer windows outside its length limit.

---


# 34 · Can I tell before the window ends?

Suppose I know the readings through n − 1. I can ask two questions about n without looking up whether it is prime. What happens if its weight is zero? What happens if its weight is log n?

## An exact one-step test

Let m be the proposed length, n = k + m and x the proposed prime weight. Write d for the last reset step and D for the last retained step. The next steps are

= z = [(m − 1)d + (x − 1)/(2n)]/(m + 1),
= Z = [θ(n − 1) + x − n]/[2n(n + 1)].

Add 2Z(D − Z) to the retained sum and 2z(d − z)(m + 1)/(n + 1) to the reset sum. Lean verifies that agreement between the two cases decides the reversal. If they disagree I still need the endpoint information. Since 2z(d − z) ≤ d²/2, I can also rule out a reversal whenever even this maximum weighted gain leaves the reset sum nonpositive.

For 114 through 128 both cases give a reversal using data through 127. For 114 through 127 only the prime case works. The distinction held throughout the tests. Both cases certified 12 of the 67 reversals and 1,931 of the later 4,038. All these guarantees were for continuations. No first reversal was certain by this test. Both cases ruled out reversal in 567,248 later windows. They disagreed in 4,805.

## A shorter conditional estimate

Suppose m ≥ 2, the first m − 1 indices are composite and the last is prime. Replace n in 1/(2n) and n + 1 in the weight denominator by the start a throughout the model. In units of 1/(4a), the reset step stays at −1 after its first update, then moves to −1 + 2 log n/(m + 1). Multiplying the sum by 16a³ gives an initial loss of 4. Lean simplifies the positive sign test for this model to

= (m + 1)(log n − 1) > 2(log n)².

At first primes after at least one composite this flagged 17 of 19 original onsets and 480 of 483 later ones, with no false positives in that restricted test (7,912 later candidates). With the last index hidden, the same rule raised 2,440 later alerts. Only 480 succeeded. It estimates how long a gap may need to last for a prime to change the sign. It does not tell me when that prime will arrive.

---


# 35 · How early can I rule it out?

I can put a bound on the measurement before I know the next prime. There are two levels to this. One uses only the start and the length of a run. The second uses the history I have already measured.

## A bound from the length alone

Start at a. Suppose r ≥ 1 consecutive composites have passed and n = a + r is next. Put A = 1/(4a) and let d be the last reset step. The composite update on page 34 gives

= 1/[4(n − 1)] ≤ −d ≤ A.

The first step is −A. Every further composite in this initial run moves the step closer to zero. That change adds a strictly positive amount to the reset sum. Lean proves both the bound and the direction of the change.

The first weighted cost is 4A²/(a + 1). Each later gain is bounded by the drop in the squared step times the current weight. I can replace each weight by the larger next weight w = (r + 2)/(n + 1). The most I can gain on the next reading itself is wd²/2. Combining those bounds and dividing by A² gives this exclusion test.

= If w[1 − a²/(2(n − 1)²)] ≤ 4/(a + 1), reversal at n is impossible.

It applies even if the next reading is a prime. For the twenty starts examined on pages 36–37 it rules out proposed lengths 2 through 6. Failing the test leaves the question open.

## An exact test for the next weight x

Let B be the reset sum so far. Set q = n(r + 2) and c = 1 − 2nrd. The new step is (x − c)/(2q). Completing the square gives a necessary and sufficient condition for the new reset sum to be positive.

= w(x − c − qd)² < (2B + wd²)q².

For the retained sum use its own B and d, w = 1, q = n(n + 1) and c = n − θ(n − 1). Require the opposite strict inequality. Both conditions must hold. Lean verifies the two tests. If the candidate is prime I put x = log n. The tests say what that arrival would do.

---


# 36 · Why did the estimate miss three?

I went back to the three first primes the shorter formula missed. I changed one denominator at a time. In each row the final reading is prime. The numbers below are reset sums multiplied by 16a³, which preserves the sign.

## The denominator in the reading

The estimate treated the denominator 2i in each increment as 2a. It also replaced i + 1 in the weight by a. Restoring the reading denominator while keeping the weight simplified was enough to change all three signs.

| Start and end | Frozen, reading restored, both restored |
| 2,563 to 2,579 | −0.003146, +0.090395, +0.065187 |
| 4,310 to 4,327 | −0.025662, +0.039180, +0.023386 |
| 7,133 to 7,151 | −0.006273, +0.038582, +0.028447 |

Restoring only the weight gave −0.027922, −0.041263 and −0.016322. Rational interval calculations checked all twelve signs. The retained sum was negative in all three original windows.

In the frozen calculation every composite after the first leaves the step unchanged. That removes the small positive contributions on page 35. In the middle example, the frozen prefix was −4. The actual prefix was about −3.947505. Even though the final gain fell from 3.974338 to 3.970892, the smaller loss was enough to reverse the result.

## Could I have seen it before the run?

I took only the retained history through a − 1. At each proposed length from 1 through 64, I put log n at the endpoint and zero at every earlier position in the window. I checked both signs. To test the next length I continued from the zero-weight case.

For these three starts the first lengths passing both tests were 17, 18 and 19 respectively. Those were exactly the actual arrival lengths. This is a retrospective check on selected misses. The calculation scores hypothetical weights, including at positions where a prime is impossible. It uses no later prime table to set the threshold.

---


# 37 · The first prime can be too early

The first-prime pattern on page 33 breaks farther out. The earliest delayed example I found starts at 14,088. Its first prime is 14,107, at length 20. The first reversal comes at 14,153, at length 66.

## Following the same start

Both sums below are multiplied by 10¹⁴. The rows show the first four primes. I checked the composite endpoints between them as well.

| Prime | Retained and reset sums |
| 14,107 | −1.709 and −1.197 |
| 14,143 | −6.546 and −15.880 |
| 14,149 | −5.860 and −0.538 |
| 14,153 | −4.819 and +2.530 |

For this start the hypothetical first-arrival test on page 36 begins to pass at length 21. The actual first prime came one step earlier. After it arrived, the assumption of an unbroken composite run was over. The later calculation has to include that prime.

## Two searches

I checked all 50,005,000 windows within 1 through 10,000. The first-prime observation held for all 502 starts that reversed. There were 4,830 reversing windows, including 725 longer than 64. The longest was 203.

I then checked every length through 256 contained in 10,001 through 100,000. Of 23,007,360 windows, 96,814 reversed. Of the 5,860 starts with a reversal, 17 first reversed after their first prime. Two of those delays fit within length 64. Extending the range mattered as well as extending the window.

In all 17 cases the first prime arrived before the first passing length in the hypothetical test. Both sums were negative at that prime. The eventual first reversal came at the third through the fifteenth prime, depending on the start. The retained sum was still negative and the reset sum had become positive.

These are finite interval calculations. A second program reproduced the per-start summaries. Direct high-precision calculations checked all 17 delayed paths. Lean verifies the bounds on page 35. The enumeration and the particular counterexamples were checked numerically.

---


# 38 · Is there just one threshold?

The three misses and the seventeen delayed starts were selected because of what happened. I wanted to check the shape of the test without selecting starts that way.

## Before looking up the next prime

I used each start from 1 through 99,937. I kept all of the actual history before that start. Then I tested each length from 1 through 64 as if the endpoint carried log n and all earlier weights inside the window were zero. A length passes when the retained sum is negative and the reset sum is positive.

| Shape of the passing lengths | Starts |
| No length passed | 16 |
| One interval ending before 64 | 13 |
| One interval reaching 64 | 99,908 |
| Two or more separate intervals | 0 |

For example, at start 14 the passing lengths were 11 through 36. At start 14,088 they were 21 through 64. So a lower threshold alone can miss a second boundary. Reaching 64 tells me nothing about what happens beyond the test.

## Where the actual first prime landed

I looked up the first prime only after calculating the passing lengths for each start. In 837 cases it arrived at the first passing length. In 5,515 more it arrived later inside the interval. In 93,561 it arrived before the interval. Sixteen starts had no passing length and eight had no prime in the 64 positions.

These counts include windows crossing 10,000. The separate searches on page 37 stop at the boundary of each range. The counts answer different questions.

This test deliberately allows weights at positions that cannot be prime. At start 14,088 the lower boundary corresponds to 14,108, an even number. The threshold describes the response of the measurement. Arithmetic determines which positions can actually supply the weight. Once a prime arrives, I have to update the history before asking about the next one.

The single interval is an observation over 6,395,968 hypothetical windows. I have no proof that it stays connected for arbitrary lengths.

---


# 39 · Can I skip the middle?

If I find a passing length and a failing length, I could search halfway between them. But how do I know the sign did not change twice in the part I skipped?

I kept the hypothetical experiment from page 38. At start a I kept the actual history through a − 1. Every position in the window before the proposed endpoint has zero prime weight. The endpoint n carries log n. Write m = n − a + 1. The question is whether all passing integer lengths m are consecutive.

## What I could establish

For the first 2,000 starts I used interval bounds to cover all positive lengths. I found 16 empty sets and 1,984 single intervals. The endpoints below are lengths, inclusive.

| Start | First through last passing length |
| 14 | 11 through 36 |
| 20 | 10 through 95 |
| 114 | 11 through 2,431 |
| 1,628 | 17 through 125,875 |
| 2,000 | 17 through 65,932 |

At start 1,628 the calculation checked 104 initial lengths individually. Only three more lengths needed individual tests. Whole ranges accounted for the rest. A separate, slower calculation checked every length through 130,000 at every start. It agreed on all first and last lengths and counts.

I also checked two larger starts separately, increasing the tail cutoff as needed. At 14,088 the interval ran from 21 to 1,672,224. At 99,937 it ran from 25 to 36,302,572. The range method needed 783 individual tests for the latter. Direct summation confirmed both examples.

## Where the proof stops

The argument on the next two pages explains how to check the intervals without assuming they are connected. Lean verifies the algebra and rules for combining ranges. The numerical bounds for the 2,000 starts were computed outside Lean. They include a bound on the remaining infinite tail.

The claim for every starting position is still open. A new start could have no passing lengths, a single interval, more than one interval or no finite upper boundary. The procedure must check the tail before reporting a finite last length.

---


# 40 · Two different reasons to stop

I used different tests for the two sums. The reset calculation can settle its sign early. For the retained sum I need to know how much is left after the squared changes have been deducted.

## The reset calculation

After j zero weights write B for the reset sum and d for its step. Each further zero weight moves the negative step closer to zero. The sum increases, but B + d² cannot increase. Even the final proposed update can add at most d². So when B + d² is strictly negative, no later length can pass.

There is also a stopping test in the other direction. At the proposed endpoint n = a + j, suppose B > 0, n ≥ 3 and j ≥ 2 log n. The proposed step z satisfies

= (j + 2)z = jd + (log n − 1)/(2n).

Using d ≤ −1/(4n) gives d ≤ z ≤ 0. The extra term has nonnegative sign. At the next position j grows by one while 2 log n grows by less than one. The reset sum therefore stays positive for every later proposal.

## The retained calculation

Keep t = θ(a − 1) fixed. Under the zero weights let D(i) = (t − i)/[2i(i + 1)]. At the proposed position replace D(n) by Z = D(n) + log n/[2n(n + 1)]. Here a ≥ 2. Write

= F(n) = D(a − 1)² − ∑ [D(i) − D(i − 1)]²,
= C(n) = Z² + [Z − D(n − 1)]².

The sum runs from a through n − 1. The retained test is F(n) < C(n). The key is that F can only decrease. I do not need to assume the same of C.

For an entire range from p to q, compare F(p) with a lower bound on C. If F(p) is smaller, the whole range passes this test. If F(q) is at least an upper bound on C, the whole range fails. I split only the ranges left undecided. Adjacent passing pieces can be joined without losing a gap.

---


# 41 · How I checked the far boundary

Checking F at a distant point would save little if I still had to add every term between here and there. The zero weights make the step difference a rational function of the index.

= D(i) − D(i − 1) = (i − 1 − 2t)/[2(i − 1)i(i + 1)].

## Evaluating the sum at a distance

After squaring and expanding in partial fractions, the first powers cancel in successive differences. The remaining terms are multiples of reciprocal squares at i − 1, i and i + 1. For any integer x ≥ 1, let T(x) be the sum of 1/i² from x onward. I used

= L(x) = 1/x + 1/(2x²) + 1/(6x³) − 1/(30x⁵),
= L(x) ≤ T(x) ≤ L(x) + 1/(42x⁷).

Lean verifies the partial fractions and the one-step inequalities behind these bounds. Subtract each approximation at x + 1 from its value at x. The two differences bracket 1/x². Both approximations tend to zero. Adding the inequalities gives the displayed bounds. I tightened them at small indices by working backward from 4,096 once for all starts.

## Ruling out a return

For the first 2,000 starts set N = 600,000. Beyond N the remaining squared changes total less than 1/(N − 2)³. Indeed, for the starts that reach this test, 2t < N − 1. The squared difference above is at most 1/i⁴ for i ≥ N. Summing by comparison with an integral gives the stated bound.

For n ≥ N both Z and D(n − 1) are nonpositive with magnitude at most 1/(n − 1). This follows from t < (N − 1)/2 and log n ≤ n/2. So C(n) ≤ 2/(N − 1)². I checked that

= F(N) > 1/(N − 2)³ + 2/(N − 1)²

at every start still under consideration. This excludes every later position in one step. For the two larger examples I repeated this test, multiplying N by ten until the bound held.

---


# 42 · When is an exit permanent?

On page 41 I bounded every remaining change. Can I stop as soon as I see the retained sum cross zero? There is a point beyond which I can.

Keep the starting position a fixed. Let t = θ(a − 1). The experiment is the same as on page 39. When I move the proposed prime from n to n + 1, its old position receives zero weight. I am comparing two possible first arrivals.

## A rule for any start

Write S(n) = F(n) − C(n) for the retained sum from page 40. Lean proves that S(n + 1) > S(n) whenever

= n ≥ 8    and    n ≥ 2[t + log n].

These two inequalities continue to hold at every later position. If S(n) ≥ 0 there, the retained sum stays nonnegative. Eligibility requires a strictly negative retained sum. Nothing the reset calculation does later can bring eligibility back.

## Where the sign comes from

Write o = D(n − 1), d = D(n), z = Z(n) and y = Z(n + 1), using the zero and proposed steps on page 40. Put p = z − d = log n/[2n(n + 1)]. Subtracting the two retained sums gives

= S(n + 1) − S(n) = 2[(−y − p)(y − z) + p(d − o)].

Under the two inequalities above, d > o and p > 0. Also y ≥ z and −y ≥ p. The first product is nonnegative and the second is strictly positive.

The comparison between y and z uses log(n + 1) ≥ log n. The other bounds use 3 log n ≤ n and log(n + 1) − log n ≤ 1/2 for n ≥ 8. Lean verifies these estimates and the sign calculation.

This tells me why the upper boundary can be permanent even though F and C both decrease in some ranges. It is their difference that decides the retained sign.

---


# 43 · Can the reset side bring it back?

There is a second way to lose eligibility. The reset sum can fail to be positive while the retained sum is still negative. I needed to separate those two reasons for an exit.

## A test using the prefix

Let j = n − a be the number of zero weights before the proposed arrival. Write Bⱼ for their reset sum and dⱼ for the last step. At n ≥ 8 the conditions below guarantee that the reset test passes from this point onward.

= Bⱼ > 0,    dⱼ ≤ −1/(4n),    j ≥ 2 log n.

Page 40 gives the argument. Lean now proves that all three conditions persist under each zero update. Once they hold together with the two inequalities on page 42, any failure of eligibility is permanent.

## Checking the observed exits

I reran the first 2,000 starts and the two larger examples using the increasing retained sum. After checking the early part I doubled the proposed endpoint until the retained sign failed, then halved the remaining search range to locate the first failure.

| Start | Last passing length | First excluded n |
| 14 | 36 | 50 |
| 15 | 19 | 34 |
| 114 | 2,431 | 2,545 |
| 1,628 | 125,875 | 127,503 |
| 14,088 | 1,672,224 | 1,686,312 |
| 99,937 | 36,302,572 | 36,402,509 |

For each of the 1,986 nonempty sets, the first position after the upper boundary met the retained no-return test. The additional reset certificate was already available in 1,985 cases. At start 15 it became available at 36. The retained test alone had already ruled out a return at 34.

The positions are numerical checks using outward bounds. The proof applies whenever its inequalities hold. It does not require a numerical cutoff of 600,000.

---


# 44 · A cutoff I can set in advance

Can I put a limit on how far I need to look for a gap, using only the start and the history before it? For a ≥ 144 I get the following sufficient cutoff in absolute position.

= N = max{9a, ⌈6θ(a − 1)⌉}.

At or beyond N, once a proposed position fails it cannot pass again later. The cutoff can be much larger than necessary. It bounds where a gap might begin. It does not say that the last passing position is at or before N.

## Why the reset sum settles

Write Mⱼ = −dⱼ for the magnitude of the reset step after j zero weights. For j ≥ 1 the update gives

= 1/[4(a + j)] ≤ Mⱼ ≤ 1/[2(j + 1)].

The magnitudes decrease. In particular M at a ≥ 1/(8a) and M at 8a is at most 1/(16a). From j = a through 8a − 1 the weight is at least one half and the next magnitude is at least 1/(36a). Each gain is at least the drop in magnitude times 1/(36a).

Adding gives a gain of at least 1/(576a²). The first cost is 1/[4a²(a + 1)], which is strictly smaller when a ≥ 144. Everything between the first reading and this stretch contributes a nonnegative amount. This proves B at 8a is positive.

At that point n = 9a. The log bound on page 42 supplies the remaining reset condition. The reset test continues to pass. For n ≥ 6t, where t = θ(a − 1), the same log bound gives n ≥ 2(t + log n). The retained no-return rule now applies as well.

## The remaining question

Lean proves a finite reduction. For any such start, proving that there is no gap through N, including N itself, is sufficient to prove there is no gap anywhere. The argument covers the possibility of no passing lengths. It does not assume that an upper endpoint exists.

What remains is a general argument for the early part. The checks on page 39 cover the smaller starts numerically. They do not supply that argument for every a.

---


# 45 · Evidence and scope

## What was checked

The original checks covered 729 signed triples in the Ward family, 1,521 fixed-force identities and 18 finite-difference probes of the heat profile. The largest relative discrepancy in those probes was below 6 × 10^(−9).

A second program compared circulation at the two edges with integrated curl. Across 64 runs at two quadrature orders, two radii, four times and four h values, the largest relative flux discrepancy for h > 0 was below 1.70 × 10^(−12). At h = 0 the computed curl vanished. These floating-point tests use illustrative parameters. They give no certified numerical error bound or cutoff location.

A further 64 tests compared the original velocity formula (A.33) with a direct integral of the gap. For positive h the largest relative discrepancy was below 3.24 × 10^(−12). The h = 0 controls gave zero gap within rounding error.

## What still needs review

The formal results on pages 6–14, 18–25, 27–28, 30–32, 34–35 and 39–44 concern our deductions. We have not independently audited either full construction or the numerical certificate. The Alpöge–Buckmaster repository distinguishes conditional formal statements from profile convergence and the rate assumed on page 15 [5].

Newton, Gibbon and Sreenivasan [6] discuss vortex geometry, vanishing core energy and the unforced gradient rate. For the forced rate see Bouzekri [7] and page 17. This paper makes no independent claim to resolve the Millennium problem.

## Sources and working record

[1] James Ward, Which way does vorticity turn? Mathematical Notes, Note 02, pp. 6–8 (2026). DOI 10.5281/zenodo.25296853.
[2] Ward, Reading the seven Millennium notes, Note 02 and FactorNS056. DOI 10.5281/zenodo.25516724.
[3] OpenAI, Finite time blowup for Navier–Stokes (2026). Theorem 3.1, (3.2), (3.5), (4.28–29), Proposition 10.1, (10.4), (10.7), Appendix A, (A.32–35), Lemma A.6.
[4] L. Alpöge and T. Buckmaster, Finite-time blow-up for the Navier–Stokes equations, 20 November 2026. Theorem 1.1, pp. 2–3.
[5] Alpöge and Buckmaster, Lean package README, sections on Theorem 1.1 and Appendix B.
[6] P. K. Newton, J. D. Gibbon and K. R. Sreenivasan, Recent AI Constructions of Navier–Stokes Singularities Viewed in the Light of Classical Vortex Dynamics, arXiv 2612.09131, pp. 34–35 and 48.

[7] A. Bouzekri, Local Reynolds number criteria for the regularity of the three-dimensional Navier–Stokes equations, and their consistency with forced finite-time blow-up, arXiv 2611.31565v1 (23 November 2026), §5, pp. 22–24.
