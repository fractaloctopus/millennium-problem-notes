# How much must the later primes add?

*James Ward  •  Factor ForWard architecture and WardXI  /  Study 044*

> I wanted to know whether measuring both sides of a peak tells us enough about the primes that come next. The two readings agree on the starting point. The missing step is a lower bound on what arrives after it.

## Put the boundary at 2p + 1

Write θ(n) for the sum of the natural logarithms of the primes through n. Both slope measurements are available by 2p + 1. The score also uses later values of θ. We can separate the two parts exactly.

Let H be the weighted history through the boundary, measured from the right slope threshold. Let r be the right slope, K the total weight and U the weighted contribution of later arrivals. Here U is local to this note. At a peak, r ≤ 0.

> F = H − Kr + U.   The exact requirement is U ≥ 0.0233 − H + Kr.

For each index i in the two windows, the later contribution is θ(2i) − θ(2p + 1) − 2(i − p). It can have either sign. The weights and both endpoints are unchanged from Study 043.

## How to read the weights

Set x = ceil(5p/4) and y = ceil(3p/2). Each index i from p+1 to x−1 has weight √p / [2i(i+1)]. From x to y−1 the weight drops to one third of that formula. Their sum is K. In this range i stays below 2p+1, so every θ(i) term belongs to the known history.

## Does measuring both slopes double the evidence?

The left reading recovers the right reading once the change of reference is included. The correction −Kr converts H to the measured reference. Adding another correction from the other side would count the same information twice.

Lean checked 54 statements and replayed 185 declarations. splitHistory, bothReadings and lateObligation use no RH assumption. The eventual threshold remains open.

# The cases that needed help

*Direct recomputation at 104,192 archived indices  /  Last p = 3,999,236,081*

> In 5,690 of the 104,190 sampled peaks after 17, the measured history was short of the target. The later primes covered every one of those shortfalls.

|At p = 27,466,501|Value|Interpretation|
|---|---|---|
|History H|−0.02093138|Before the correction|
|Slope correction|+0.00002913|Moves the starting point|
|Needed from later primes|+0.04420225|Largest need in the sample|
|Received from later primes|+0.07293848|Computed from prime arrivals|
|Final F|0.05203623|Above 0.0233|

## It can go the other way

At 30,462 peaks after 17 the later contribution was negative. The retained part had enough margin in every sampled case. A rule that assumes the future always helps would fail on those examples.

The correction alone moved 72 histories from below to at least the threshold before later arrivals were included. This count depends on the chosen reference. It measures the effect of changing the reference.

Counting the later interval by its literal length shifts one unit between the two parts at each index. That changes the number of shortfalls from 5,690 to 5,692. The final score stays the same.

## Checks on the calculation

The segmented sieve used archived indices and recomputed both parts from primes. A second program scanned all integer candidates from 13 through five million. The 2,674 shared cases agreed to within 0.000000000001 on the compared components.

At 17 the original score is negative. A finite exception is compatible with an eventual theorem. These computations use floating point and are separate from the Lean checks.

# What changes if we assume RH?

*Conditional test  /  Prime counting versus signed compensation*

> RH gives us an error bound to try. Using that bound separately at every future index cleared only one of 2,659 eligible peaks in the direct scan. The actual scores cleared all 2,659.

## The conditional calculation

Assuming RH, Schoenfeld’s inequality (6.3) bounds |θ(t) − t| by √t (log t)² / (8π) for t ≥ 599. I kept the measured history and replaced each future θ(2i) by the lower end of that interval. Only p = 503 cleared 0.0233 under this conservative test.

Lean verified how any valid pointwise error bound transfers to the score, provided the resulting lower estimate clears the threshold. Schoenfeld’s theorem is an external input. The numerical test does not determine everything that follows from RH.

## Why a bound on size can miss the sign

Lean also checked a control sequence with cumulative total n plus one half at n congruent to 1 modulo 4, and exactly n elsewhere. Its arrivals are nonnegative. Its total always stays within half a unit of n.

Every index congruent to 3 modulo 4 passes both peak conditions for that sequence, yet its score is at most zero. This artificial sequence does not obey the prime rule. It shows what would be lost by replacing prime arithmetic with a small unsigned error alone.

## What is still needed?

Control the signed sum of later primes at the same peaks where the history is weak. Even when history is strong we need to rule out an excessive negative contribution.

L. Schoenfeld, Sharper bounds for the Chebyshev functions θ(x) and ψ(x). II, Mathematics of Computation 30 (1976), (6.3). James Ward proposed the investigation. OpenAI Codex assisted with formalization, testing and drafting.
