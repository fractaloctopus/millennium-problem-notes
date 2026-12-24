# Recovering the signed history

*James Ward  •  Study 040  /  Factor ForWard architecture and WardXI*

> All 1,460 earlier disagreements disappeared when I accounted for both signs in proportion to their histories. The full calculation recovers the answer exactly. How often could a partial reading tell us it needed more information?

## Test the old successes as well

I replayed the 104,192 peaks from Study 039 through four billion using only their indices as input. Two had zero signed contribution. The table counts wrong directions among the other 104,190. Each row includes the corrections above it.

|Reading|Errors on the 1,460 old misses|Errors on all nonzero cases|
|---|---|---|
|Original midpoint|1,460|1,460|
|Move the starting point|1,450|1,455|
|Use reciprocal weights|2|3|
|Balance both histories|0|0|

## What changed

The first correction fixed ten old misses and introduced five new ones. With reciprocal weights, two old misses remained and one previously correct case was wrong. Balancing both histories removed all three errors. The independent path calculation agreed with the earlier signed scores to within 1.1 × 10⁻¹³.

## When to check again

A conservative error test flagged six nonzero cases for review, including all three wrong signs. The other 104,184 signs agreed with the full calculation. At 13 and 19 the exact contribution was zero. These cases are handled separately.

## How close to the target?

The smallest calculated lower estimate after 17 was 0.03823270 at p = 595,876,661. Only 17 missed the target of 0.0233 in this replay. A proof for every sufficiently late peak still requires an independent estimate of the prime sums.

Study date • 23 December 2026 UTC. Numerical results use floating point. Lean verified the real-number identities and implications. No Riemann Hypothesis assumption was used.

# How the correction works

*James Ward  •  Study 040  /  What cancels and what remains*

> Each side can travel a different distance. Remove the same total amount from both and the straight lines between their endpoints cancel.

## Start at the correct boundary

Let x = ⌈5p/4⌉ and y = ⌈3p/2⌉. The old estimate averaged the balance over x through y − 1, then subtracted the midpoint of the balances at x − 1 and y − 1. Move the left endpoint to x by subtracting half the signed jump there. A pause at x requires no change.

## Give the early movement its proper weight

Accumulate rises and absolute falls separately after x. Their final totals are U and V. At each position i, subtract the straight line joining that side’s endpoints. Multiply each difference by √p / (6i(i + 1)) and sum over the window. Call the two results A and D. Their difference h = A − D is the intermediate estimate.

## Compare equal shares of the two histories

Set m = min(U,V), α = m/U and β = m/V, taking a zero share when the denominator is zero. Since αU = βV, the two scaled straight lines coincide. Lean verifies the cancellation at every position and the resulting identities.

> C = αA − βD     •     F = B + C

Here B is the reference score after proportional removal. Writing e = |(α − 1)A| + |(β − 1)D| gives |C − h| ≤ e. This supplies a lower estimate for the score, F ≥ B + h − e. If that estimate eventually clears 0.0233 at every peak, the desired result follows.

## Why the proof stops here

Reconstructing F exactly also reconstructs any failure. At p = 17 the correction recovers the negative direction and F stays below the target. This early exception is compatible with an eventual theorem. We still need an arithmetic estimate for later peaks.

Lean scope • centeredPath, recoverScore, recoverDirection, errorControl, certifiedFloor, eventualCorrected and lateFromFloor. No Riemann Hypothesis assumption is used.
