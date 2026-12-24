# What does the lower estimate ask for?

*James Ward  •  Factor ForWard architecture and WardXI  /  Study 041*

> If I keep both sides of the prime history, can I tell how far the estimate can move? Lean checked that the error allowance is exact. That also tells me why the lower estimate is a harder test to pass.

## What Lean checked

Write Z = B + h. B is the reference after removing the shared part of the two histories. The signed area h is the difference between their deviations from straight lines. F is the full weighted score. For every integer p ≥ 13, the error allowance e equals |F − Z|.

Subtract that distance from Z. If F falls below Z we land on F. If F sits above Z we land just as far below Z. That second value is 2Z − F. For any threshold t the test becomes

> Z − e ≥ t    if and only if    t ≤ F ≤ 2Z − t.

## Why the error is exact

The shared amount is the smaller of the two totals. One side keeps all its weight. If that side has no arrivals, its area is zero. Either way only one of the two corrections can contribute to the error. Lean checks the zero case in fullSide, the equality in exactRadius and the two inequalities in reflectedTest.

|Check|Result|Scope|
|---|---|---|
|Lean audit|22 statements matched|99 declarations replayed|
|Assumptions|Standard Lean axioms only|No RH assumption|
|Eventual lower estimate|Open|No independent late bound|

The numerical peak list and floating-point calculations sit outside the Lean proof. The proof uses the peak and score definitions in Pairs.lean. It does not establish RH.

# How much history do we need?

*Study 041  /  104,192 archived peaks through p = 3,999,236,081*

> The estimate failed at 17. All 104,190 sampled peaks after 17 passed. The smallest floor was 0.0382327002 at 595,876,661. Can we use less detail and still clear 0.0233?

## Three ways to limit the loss

Let x = ceil(5p/4), y = ceil(3p/2). Let U and V total the positive and absolute negative jumps after x through y − 1. Set R = |U − V| √p (1/x − 1/y) / 6. The table keeps Z fixed and replaces e with a more conservative allowance.

|Allowance|Misses after 17|Smallest lower estimate|
|---|---|---|
|Full imbalance R|8,195|0.0013421244|
|Triangle R y/(2x)|9|0.0200758632|
|Weighted R (1 − L)|0|0.0233376835|

## Why duration matters

The fraction of arrivals seen so far lies between zero and one. Subtract the straight line c = (i − x)/(y − 1 − x). The worst loss in either direction is bounded by the larger weighted average of c and 1 − c, times R. Using the maximum weight on either triangle gives the second row.

The weights 1/(i(i+1)) decrease, so the average of c is at most half. Summing the weighted numerator gives the sum of 1/j from x+1 through y, less (y−x)/y. Bounding that sum below by an integral gives a lower bound on the average of c.

> L = [log((y+1)/(x+1)) − (y−x)/y] / [(y−1−x)(1/x−1/y)].

The closest case was 2,821,733. Only 0.00003768 remained above the cutoff. The archive derives B from F. A separate sieve reproduced all nine tight cases directly. This test alone cannot establish a bound on Z for future peaks.

These three estimates are pen-and-paper reasoning with numerical tests. They have not been formalized in Lean.
