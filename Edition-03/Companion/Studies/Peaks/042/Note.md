# How much can timing change the score?

*James Ward  •  Factor ForWard architecture and WardXI  /  Study 042*

> If I know how much arrived on each side, how much can I lose by getting the timing wrong? The reciprocal weights give a limit on that loss for every integer p ≥ 13. The eventual prime peak question remains open.

## The result

Let U and V be the totals of positive and absolute negative arrivals. Let B be the score after removing the shared part of the histories, and h their signed area relative to straight lines. Write Z = B + h. Study 041 established that the error e equals |F − Z|.

For x = ceil(5p/4) and y = ceil(3p/2), put D = 1/x − 1/y. The fraction L below is a lower bound on the weighted mean position in the interval.

> L = [log((y+1)/(x+1)) − xD] / [(y−1−x)D].

The new allowance is R = |U − V| √p D (1 − L) / 6. In Lean the expression is expanded so there is no division by D.

> e ≤ R,   so   F ≥ Z − R.

## Where the bound comes from

At each position, take the fraction of arrivals seen so far and subtract the fraction of elapsed time. If elapsed time is c, that difference lies between −c and 1−c. Pairing opposite times shows that early positions carry more weight. A logarithm bounds the sum of reciprocals from below.

One side keeps all its weight. Only the excess on the other side can contribute to the error. The proof includes empty histories.

Pairs.lean defines the complete score and peak test. reciprocalHistory controls e and reciprocalFloor controls F. Neither uses RH. Lean checked 32 statements and replayed 124 declarations. The proof of lateReciprocal explicitly requires the eventual lower estimate.

# Where the evidence stops

*104,192 archived peaks  /  Last recorded p = 3,999,236,081*

> All 104,190 sampled peaks after 17 cleared the reciprocal test. Five came within 0.001 of the threshold. The closest estimate and the smallest actual score occurred at different peaks.

|Peak|Estimated floor|Actual score F|
|---|---|---|
|17|−0.01626317|−0.00529897|
|2,821,733|0.02333768|0.04819459|
|595,876,661|0.02927744|0.03823318|

## What happened at 2,821,733?

The estimate before subtracting the allowance was 0.04817646. The actual error was about 0.00001812. We allowed 0.02483878. The narrow margin came from allowing nearly the worst timing possible. We saw much less movement in the actual history.

## What remains to prove

The argument so far works even without using the neighboring slopes that define a peak. To finish by this route we need a single cutoff N beyond which every peak satisfies B + h ≥ 0.0233 + R. A lower bound for B and h together could exploit their shared history. Bounding them independently may lose too much.

The archive reconstructed B using F. Study 041 also recomputed B directly at the nine cases missed by the triangular estimate. This provides a cross-check on those calculations. It cannot certify an infinite sequence.

The table uses floating-point arithmetic. The kernel checks concern the real-valued inequalities. They do not certify the sieve, the sample or rounding. See prime.py and nine.py for the two checks.
