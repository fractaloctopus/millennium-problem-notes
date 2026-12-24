# What do the peak slopes tell us?

*James Ward  •  Factor ForWard architecture and WardXI  /  Study 043*

> Two slopes tell me where the peak sits between two limits. If I keep only their signs, I lose some of that information. Keeping the actual readings recovers the reference from either side.

## Start with the history

At each position from x = ceil(5p/4) through y − 1 = ceil(3p/2) − 1, compare the cumulative arrivals of each sign with a straight line between its endpoints. The difference is zero at both endpoints. The new calculation removes the worst-case loss previously allowed there.

Let T be the smaller of the reciprocal allowance from Study 042 and the new endpoint allowance. B is the reference left after removing shared arrivals, h the difference of the two centered areas. For p ≥ 13 the measured lower bound is

> F(p) ≥ B + h − T.

## Add the real peak conditions

Call the slope before the peak l and the slope at the peak r. The peak conditions give l ≥ 0 and r ≤ 0. Moving the reference changes all weighted contributions by a common amount. Let K be their total weight, with the inner interval counted at full weight and the outer one at one third.

> B + Kr + h − T ≤ F(p) ≤ B + Kl + h + T.

The lower expression loses K times the magnitude of r. The upper expression gains K times l. Both are valid, but the slope signs alone widen the range. Using the actual slope values recovers B from either side.

Pairs.lean contains the exact definitions. peakEnvelope uses both peak conditions. measuredAnchor recovers B. measuredFloor gives the stronger estimate. The eventual threshold remains open.

# Six estimates fell short

*Prime history  /  104,192 archived peaks through 3,999,236,081*

> After 17, six lower estimates fell below 0.0233 when I kept only the signs. All six cleared the threshold when I kept the measured slopes. The actual scores cleared it in both comparisons.

|Peak|Signs only|Measured floor|Actual F|
|---|---|---|---|
|19|0.00858789|0.07966441|0.08821064|
|2,821,733|0.02322145|0.02333780|0.04819459|
|2,821,771|0.02260191|0.02467790|0.05016314|
|595,876,661|0.02926354|0.02927744|0.03823318|

## What did the endpoints add?

At 2,821,733 the endpoint refinement raised the previous floor from 0.02333768 to 0.02333780. Discarding the slope magnitude cost about 0.00011635. The gain from the endpoints was far smaller.

## What remains open?

For the measured route, prove that beyond some N every peak has B + h ≥ 0.0233 + T. We need a statement about the distribution of the arrivals after the peak. The two measured slopes identify the same reference, so recovering it twice gives a consistency check.

The score at 17 was negative. A finite exception does not decide the eventual question. Equally, a finite run of successes cannot establish it. The archive originally calculated B using F. The numerical replay is retrospective.

The numerical tables use floating point. Lean verifies the symbolic estimates. The theorem lateEndpoint assumes the required sign-based floor and proves the implication only. No Riemann hypothesis assumption was used.
