# Deficit and surplus at prime peaks

*James Ward   /   Factor ForWard architecture and WardXI   /   Study 045*

> If we know how far behind or ahead we are at a peak, how much can the next primes change the result?

## What the history tells us

Keep the log weights of all primes through 2p + 1. Use the reference growth of two units per step after that point. Call the amount still needed to reach 0.0233 under this reference D. A positive D means a deficit. A negative D means we have room to lose ground.

Call the weighted difference between actual later growth and reference growth U. The history split in Study 044 gives an exact test.

> F(p) = 0.0233 + U − D. The target holds exactly when U ≥ D.

## What if later arrivals stop?

A control keeps the entire history through 2p + 1, including the two measured slopes at the peak. It then sets every later weight to zero. Lean checks that for p ≥ 100,000,000 the resulting score is at most 0.0025.

So a passing score there requires at least 0.0208 in raw weighted arrivals. That is the amount before subtracting reference growth. U measures the difference after subtraction.

The control changes the sequence. It shows what the past and slope readings preserve under that change. It cannot settle what the actual primes must do.

# How much came back?

*Numerical test   /   Candidate peaks scanned from 13 through 8 billion*

> All 8,002 deficits after 17 recovered. The smallest recovery was about 1.65 times the amount needed, at p = 27,466,501.

## Two predictions recorded before extending the scan

|Starting position|Test for U|Observed after 17|
|---|---|---|
|Deficit|U ≥ 1.5 D|8,002 of 8,002 passed|
|Surplus|U ≥ 0.75 D|124,770 of 124,770 passed|

A surplus leaves room for a loss. U was positive 85,795 times and negative 38,975 times. The largest loss consumed 65.37% of the surplus at p = 1,497,662,317. The proposed rule allows up to 75%.

## Checking new ground

The 28,582 peaks above four billion included 2,312 deficits. The smallest recovery there was about 2.78 times the deficit. The largest loss used 44.84% of a surplus. Both tests held across this additional range.

## Keep the exception

At p = 13 the score passed. At p = 17 it was about −0.005299. The exception matters because any claim covering every peak from 13 would fail.

These are floating-point observations. A second calculation checked the window values at the selected peaks. Neither calculation certifies rounding bounds or the infinite tail.

# Where the two windows help

*Checking the lowest combined score after 17   /   p = 595,876,661*

> The short window missed the target here. Giving the wider window one third of the weight brought the combined score to 0.038233.

|Window|Score|Weight|
|---|---|---|
|Through ceil(5p/4) − 1|0.01467135|2/3|
|Through ceil(3p/2) − 1|0.08535685|1/3|
|Combined|0.03823318|1|

Both windows start at p + 1. They overlap. The short score fell below 0.0233 at 1,749 peaks after 17. The wider score covered every one in the combination. Each separate score here includes its own history term.

## What Lean checked

Lean verified that the two predictions on page 2 would suffice if they held at every sufficiently late peak. A weaker condition U ≥ D would also suffice. We still need an estimate for actual primes that holds beyond every finite scan.

## What can change with evidence?

The recovery factors are proposals we can revise when new data arrive. The Riemann hypothesis makes a precise statement about zeta zeros. This test uses no RH assumption and gives no proof of RH.

James Ward proposed testing the accumulated deficit and surplus. OpenAI Codex assisted with the formalization, numerical analysis, verification and drafting. See Pairs.lean, plan.txt and the saved audit summary in verification.json.
