# What changes when I move the reference?
## Running averages, prime peaks and a moving fluid boundary
Abstract. I kept the integers from 114 through 127 in the same order and added the correction three ways. The answer was negative, then positive, then negative again. I separate the effect of restarting a running average from the effect of restarting its weights. One convention gives a strict sign at every length. For the other two I compare a two-case decision rule with a shorter estimate. At 17 starts the first reversal came after the first prime. At a prime peak I separate the measured history from later arrivals. In a fluid I separate changes in the field from changes in the boundary.
### 01 | The same fourteen integers
The first thirteen integers in this window are composite. The last is prime. If I carry the earlier readings into the average, the accumulated correction is negative. What if I start the average again at the window? I still have to decide where to start counting the weights.
| Past used in the average | Index used for the weight | Correction
| All past readings | Original index | −0.000000188800
| Restart at the window | Original index | +0.000000104319
| Restart at the window | Count from one | −0.000007045498
: Table 1. Rounded sums for 114–127. All three signs have separate support in the saved Lean result threeWays [2]. The first new increment uses the reading at 113 as its baseline.
I started with this example because a sign by itself can conceal the reason for it. Only the third row has the same strict sign for every nonempty window.
! Question | If I change what I remember and how I weight it in the same calculation, which change was responsible for the answer?
Here a reversal means that the first sum is negative and the second positive at the same endpoint. For a given start I call the earliest such endpoint the first reversal. The distinction matters when several overlapping windows record the same event.
For each start a ≥ 144 I can also give a cutoff beyond which a failed hypothetical position cannot be followed by a pass. The prime indicator is part of the input.
~ James Ward · I used the Factor ForWard architecture and the WardXI engine to follow the same question across fields. OpenAI ChatGPT and Codex assisted with derivations, code, verification and drafting.
---
# What the moving average contributes
### 02 | Subtract the same value or update it?
Write a(n) = log n if n is prime and 0 otherwise. Set θ(n) = Σ_{i=1}^n a(i). Starting with R(0) = H(0) = 0, let
= R(n) = Σ_{i=1}^n [a(i)−1]/(2i),     H(n) = (1/n) Σ_{i=0}^{n−1} R(i).
The present reading is excluded from its own average. Put Y(n) = R(n) − H(n). Summing the increments of R with their multiplicities gives 2nY(n) = θ(n) − n for n ≥ 1.
For a sequence f write δ²f(n) = f(n+1) − 2f(n) + f(n−1). From the second difference of f²/2 subtract half the sum of the two squared adjacent changes in f. Call the result E(f,n). Expanding both squares gives
= E(f,n) = f(n) δ²f(n).
At the center n, set g(j) = R(j) − H(n) for all three readings. Then g(n) = Y(n). When I move the reference at both neighbors and recompute both squared changes, the difference is exactly
= A(n) = E(Y,n) − E(g,n) = −Y(n) δ²H(n).
The curvature of H is invisible in this comparison if Y(n) happens to vanish. With an additional constant offset c subtracted in both readings, the contrast is A_c(n) = −[Y(n)−c] δ²H(n). Two distinct offsets recover the curvature.
= [A_b(n) − A_c(n)] / (b−c) = δ²H(n),       b ≠ c.
### 03 | The beginning and end of a window
Put d_n = H(n+1) − H(n). Updating the mean gives Y(n) = (n+1)d_n. I weight A(n) by 2/(n+1) to cancel that factor. With C(n) = 2A(n)/(n+1),
= C(n) = 2d_n(d_{n−1}−d_n) = d_{n−1}² − d_n² − (d_n−d_{n−1})².
Let S(a,b) be the sum from n = a through b. Cancellation leaves
= S(a,b) = d_{a−1}² − d_b² − Σ_{n=a}^b (d_n−d_{n−1})².
The first square is the contribution I would lose by treating every starting point as a fresh start. The last sum records every change in the step, even when the endpoints agree.
---
# Leaving out the first correction
### 04 | The past is still there
I can begin adding at 2 and leave the average alone. Or I can reconstruct the average without the earlier readings. The first operation changes the lower limit in §3. The second changes the terms themselves.
Because d₀ = 0 and d₁ = −1/4, C(1) = −1/8. Half of this first loss is the change in the endpoint square. The rest is the square of the change in the step. Removing just that first squared change leaves the sum strictly negative. Removing the whole correction gives a positive sum at every endpoint from 2 onwards.
| Start a | Result with the original history | Reason
| 1 | Negative for every b ≥ 1 | Zero initial step
| 2 | Positive for every b ≥ 2 | Lower bound below
| 3 | Positive for every b ≥ 3 | Bound after b = 5
| 4 | Negative at 4, positive at 5 | Direct comparison
| 20 | Negative for every b ≥ 20 | Upper bound at 41
: Table 2. These are statements about a fixed start and varying endpoints. Starting at 20 has no implication for the sign at every later starting position.
For n ≥ 2 substitute 2n(n+1)d_n = θ(n) − n into C(n) and complete the square.
= 16(n−1)n²C(n) = [8n d_n − (a(n)−1)]² − (a(n)−1)².
For n ≥ 2, (a(n)−1)² ≤ n/2. For primes use log n ≤ 1 + √(n/2), obtained by minimizing the difference on the positive reals, and log n ≥ 0. For nonprimes use a(n) = 0. Dropping the square gives C(n) ≥ 1/(32n) − 1/[32(n−1)]. Since C(2) ≥ 1/36,
= S(2,b) ≥ 1/36 − 1/64 + 1/(32b) = 7/576 + 1/(32b).
For start 3 the first three contributions exceed 0.0057, −0.0007 and 0.0014 respectively. Their sum exceeds 1/160, enough to cover every later loss by the same telescoping bound.
For any fixed start, S(a,b) + d_b² never increases. At a = 20 this quantity is negative by b = 41. Rational enclosures check the earlier endpoints. Each start from 2 to 19 has a positive witness. Thus 20 is the first start after 1 that stays negative for every extension. [1]
---
# Start the average again
### 05 | Two clocks for the same readings
Start at a = k+1. I use the reading at k as the new baseline. Write r_j = R(k+j) − R(k), with r₀ = 0. Let h₀ = 0 and h_j be the average of r₀ through r_{j−1} for j ≥ 1. Splitting the original sum at k gives the exact relation
= (k+j)H(k+j) = kH(k) + j[R(k) + h_j].
Write u_j = h_{j+1} − h_j and let A′_j be the moving contrast computed from r and h. The prime weight still uses the original integer k+j. Only the reference and the weight on the contrast can change.
! Proposition | For every k ≥ 0 and every length m ≥ 1, restarting both the history and the weights gives a strictly negative sum.
The proof is the identity of §3 with u₀ = 0. Calling this sum Q_m, I get
= Q_m = Σ_{j=1}^m 2A′_j/(j+1) = −u_m² − Σ_{j=1}^m (u_j−u_{j−1})².
Here u₁ = [a(k+1)−1]/[4(k+1)] is nonzero. Indeed, a nonprime has weight zero, log 2 < 1 and log 3 > 1. The first squared change is strictly positive. This argument only needs a nonzero first increment, so the strict sign also holds for many other sequences.
### 06 | Keep the original weight
Let B_m be the sum using the restarted average and the original weights 2/(k+j+1). Each local term is now multiplied by w_j = (j+1)/(k+j+1). Summation by parts gives
= B_m + w_{m+1} u_m²
= = Σ_{j=1}^m [(w_{j+1}−w_j) u_j² − w_j (u_j−u_{j−1})²].
The increase w_{j+1}−w_j equals k/[(k+j+1)(k+j+2)]. For k > 0 it can contribute enough to offset both losses. That is what happens in the middle row of Table 1. With local weights the multiplier is constant and this positive term disappears.
The distinction is observable even if I do not know the whole trajectory. Two offsets recover a second difference in §2. Here I have to specify which past and which weighting rule produced the observation. [2]
---
# How many events did I see?
### 07 | Count the first reversal separately
Start at 115. The retained sum S is negative and B is positive at 127, 128 and 129. The reversal disappears at 130 and returns at 131. Four windows meet the test. They all have the same start. Their first reversal is at 127.
@ history
: Figure 1. Endpoints for the fixed start 115. A filled circle means S < 0 and B > 0. A composite endpoint can prolong a reversal. The event at 131 follows a gap.
| Quantity | Integers 1–1,000 | Integers 1,001–10,000
| Maximum length | 1,000 | 64
| Windows examined | 500,500 | 573,984
| Windows with S < 0 < B | 67 | 4,038
| Distinct starts with a reversal | 19 | 483
| Distinct first primes at those starts | 6 | 79
| First reversal at the first prime | 19 of 19 | 483 of 483
: Table 3. Windows lie wholly inside their respective ranges. The counts overlap within each range. These are deterministic calculations, not independent statistical trials.
The 67 original windows were grouped around 127, 211, 307, 331, 541 and 907. They contributed 13, 1, 3, 3, 21 and 26 windows respectively. In the later test the initial run of composites at a reversing start had length 15 to 35.
The two columns suggest a question. If a reversal has failed to appear by the first prime, can I stop? The longer calculation on the next page gives a reason to keep looking.
~ The rule and the later range were recorded before the second comparison in [3]. Some short lengths had already been examined in [2]. The two tests used different maximum lengths.
---
# Can I stop at the first prime?
### 08 | Following one start past the first arrival
At 14,088 I would have stopped too soon. The first prime is 14,107. At that point both sums are negative. I kept the same start, extended the calculation one integer at a time and included the effect of each prime as I came to it.
| Endpoint | Length | Retained S × 10¹⁴ | Restarted B × 10¹⁴
| 14,107 | 20 | −1.709 | −1.197
| 14,143 | 56 | −6.546 | −15.880
| 14,149 | 62 | −5.860 | −0.538
| 14,152 | 65 | −6.444 | −6.871
| 14,153 | 66 | −4.819 | +2.530
: Table 4. The first four primes and the composite just before the fourth. Every endpoint through 14,153 was checked. The positive scale factor keeps the signs.
@ trace
: Figure 2. Both sums from 14,088 to each successive endpoint. The dashed curve stays negative. The solid curve crosses zero at the last reading. Points on the curves mark primes.
A length limit of 64 would have missed the reversal at 66. I went back to see what a longer window changed, and what happened when I moved to larger integers.
---
# Which limit mattered?
| Later calculation [4] | 1–10,000 | 10,001–100,000
| Maximum permitted length | 10,000 | 256
| Windows examined | 50,005,000 | 23,007,360
| Windows with a reversal | 4,830 | 96,814
| Starts with a reversal | 502 | 5,860
| First reversal later than the first prime | 0 | 17
: Table 5. Each window fits inside the stated range. The 1–10,000 column includes previously examined windows. It cannot be added to Table 3.
In the first range, removing the length restriction left the observation about the first prime intact. Farther out, two of the 17 delays fit inside 64 readings. At 33,226 the first prime is 33,247 and the first reversal comes at 33,289, exactly at length 64.
Seven of the 17 delayed starts run from 58,809 through 58,815. They share 58,831 as their first prime. Four first reverse at 58,897. The other three first reverse at 58,901. Counting the starts gives a different answer from counting the distinct primes.
In these delayed cases the first reversal came as early as the third prime and as late as the fifteenth. At 14,088 it came at the fourth. The history already contained the first three when I reached that reading.
! What the example settles! What the example settles | The first prime need not be the first reversal. It is enough to follow one start to establish that distinction. Counting the other starts tells me how often I saw it within these limits.
~ Tables 4 and 5 use the follow-up to [3]. The checks supplied here recompute the 17 reported paths through their first reversals. The full count in Table 5 is from [4].
---
# What can I tell one reading earlier?
### 8a | Try both possible weights
Suppose I have everything through n−1. The proposed endpoint n = k+m can contribute x = 0 or x = log n. I can ask what each would do to both sums. Write d = d_{n−1} and u = u_{m−1}. The next steps, with the original and restarted histories respectively, are
= Z = [θ(n−1) + x − n]/[2n(n+1)],
= z = [(m−1)u + (x−1)/(2n)]/(m+1).
Add 2Z(d−Z) to the retained sum and 2w_m z(u−z) to the restarted sum. Test S < 0 < B in each case. If the answers agree, I can give that answer before using the endpoint weight. Otherwise I leave it open. For n = 1 the two proposed weights coincide.
| Result with the endpoint hidden | 1–1,000 | 1,001–10,000
| Both give a reversal | 12 | 1,931
| Both exclude a reversal | 500,397 | 567,248
| Answers differ | 91 | 4,805
: Table 6. The ranges and length limits are those of Table 3. An agreement refers to the joint sign test. It need not give the same numerical answer in both cases.
For 114–127 the prime case alone works. At 114–128 I already have 127 in the history. Either weight at 128 will work. Every guaranteed reversal in the two searches followed an earlier reversal at that start. I never identified the first one by agreement. [3]
There is a quicker exclusion. Completing the square gives
= 2z(u−z) = u²/2 − 2(z−u/2)² ≤ u²/2.
If B_{m−1} + w_m u²/2 ≤ 0, the new sum cannot be positive. This test does not require the next logarithm.
! What is being decided? | Agreement answers a question about the two signs. It gives no test for which of the two weights will occur.
---
# What did the shorter estimate miss?
### 8b | Put a prime at the end of a composite run
Suppose m ≥ 2. Start at a, put zero at the first m−1 positions and log n at the last. In each increment replace 2i by 2a, and in the external weight replace i+1 by a. In units of 1/(4a) the first restarted step is −1. It stays there through the composites. The proposed prime moves it to −1 + 2 log n/(m+1).
Multiplying the sum by 16a³ gives an initial loss of 4. Write L = log n. The last gain is 4L[1−2L/(m+1)]. For the restarted sum in this simplified calculation to be positive I need exactly
= (m+1)(L−1) > 2L².
At known first primes following a composite run, this selected 17 of the 19 original starts and 480 of the 483 later starts. None of the 7,912 later candidates was a false positive under that condition. When I removed the requirement that I already knew the last position was prime, there were 2,440 alerts. Only 480 were right. [3]
### 8c | Put one denominator back at a time
| Start to end | Frozen | Restore 2i | Restore i + 1 | Restore both
| 2,563–2,579 | −0.003146 | +0.090395 | −0.027922 | +0.065187
| 4,310–4,327 | −0.025662 | +0.039180 | −0.041263 | +0.023386
| 7,133–7,151 | −0.006273 | +0.038582 | −0.016322 | +0.028447
: Table 7. The three misses in the later range. Entries are restarted sums multiplied by 16a³. The original retained sums are negative. Values from [4].
At 4,310 I might have expected a larger gain at the last reading. It actually fell from about 3.974338 to 3.970892. The earlier loss fell farther, from 4 to about 3.947505. Holding the step fixed during the composite run had removed a series of small gains.
In each of these three examples restoring just the reading denominator changed the sign. I chose these windows because the estimate missed them. They explain those misses. They cannot tell me how often the estimate will work farther out.
---
# How long would the gap have to be?
### 8d | Keep the past and vary the next arrival
I went back to the reading just before the start. This time I kept the real history up to that point and tried possible lengths without looking up the next prime. I used zero for each earlier weight in the window and log n at the proposed endpoint n.
Let r = m−1 and u be the last restarted step. Write B for the restarted sum before the proposed reading, q = n(r+2), c = 1−2nru and w = (r+2)/(n+1). By §8a the new step is z = (x−c)/(2q). Substituting and completing the square gives
= B + 2wz(u−z) > 0    ⇔    w(x−c−qu)² < (2B+wu²)q².
For the retained history use its own preceding sum and step, w = 1, q = n(n+1) and c = n−θ(n−1). Reverse the strict inequality to require a negative result. Both tests must pass. To try the next length I carry forward the zero-weight case. [4]
| Lengths passing both tests, from 1 through 64 | Starts
| None | 16
| One interval ending before 64 | 13
| One interval reaching 64 | 99,908
| Two or more separate intervals | 0
: Table 8. There were 99,937 starts and 6,395,968 hypothetical windows. This calculation allowed windows across 10,000. Its counts are separate from the observed windows in Table 5.
Through length 64, the passing lengths were 11–36 at start 14 and 21–64 at start 14,088. The first eligible position in that second example would be 14,108. It is even. The real prime at 14,107 came one reading earlier, and once it arrived the history changed.
! What the scan leaves open | Must the passing lengths form one interval whenever any length passes? I found no split within these limits. The inequality tests one proposed reading at a time. It gives no general proof of connectedness.
~ The follow-up also bounds the gain after a run of composites. Its length-only exclusion is sufficient. The two exact tests above use the measured prefix as well.
---
# How far beyond 64?
### 8e | Check the rest of the interval
At 14,088 the last length I tried in Table 8 was 64. It passed. If I had printed 64 as the upper endpoint, I would have been out by more than a million readings.
In the follow-up [9] I kept the same hypothetical experiment and let the proposed endpoint move farther away. The history before the window is real. Within the window every earlier prime weight is set to zero. That is why the eligible length at this start can reach 1,672,224 even though the first real prime arrives at length 20.
@ intervals
: Figure 3. Inclusive ranges for six starts. Each tick multiplies the length by ten. The two rightmost ticks represent one million and ten million readings. Both dots belong to the range.
### 8f | Why stop at the right endpoint?
The test needs both signs. For blocks of consecutive lengths, upper and lower bounds can settle one or both comparisons at once. If they do not settle the joint answer I subdivide the block. A finite last length also needs an estimate excluding every later one.
For starts 1 through 2,000 the interval calculations covered all positive lengths. Sixteen sets were empty and 1,984 were single intervals. Separately, testing every length through 130,000 reproduced the endpoints and counts. The exclusion of the remaining infinite tail uses bounds, beyond that direct enumeration.
The two largest starts in the figure were checked separately. At 99,937 the last passing length was 36,302,572. Covering whole ranges reduced the individual tests to 783 for that start.
! What the range checks leave open | Once the test stops passing, can it ever pass again? The range checks answer that question for the starts just listed. The next page gives a general condition for ruling out a return.
~ [9] J. Ward, Where does the vorticity grow?, revision 020, pp. 39–41. Lean covers the recurrence, algebra and rules for joining bounds. The numerical intervals and tail evaluations were checked outside Lean.
---
# Can a failed length pass again later?
### 8g | A point beyond which I can stop
The upper endpoint in §8e came from checking ranges. I can now give a sufficient stopping rule in advance for every start a ≥ 144. Let t = θ(a−1). Use n for the proposed position and j = n−a for the number of preceding zero weights. The proposed length is j+1.
! No return beyond the cutoff | Put N = max(9a, ⌈6t⌉). If any proposed position n ≥ N fails the joint test in §8d, every larger proposed position fails as well. [12]
This is a cutoff for a possible return. It need not be the last position that passes. At a = 1,628 I can use N = 14,652. The last passing length was 125,875. The first position excluded after that run was 127,503.
### 8h | Why the two signs matter
For each proposed position, put log n there and zero at all earlier positions in the window. Moving to n+1 replaces the old proposed weight by zero. The retained sum strictly increases once n ≥ 8 and n ≥ 2(t+log n). Beyond that point, a nonnegative retained sum cannot turn negative again.
I also need to know that the restarted sum will keep passing. After j zero weights let B_j and u_j be its sum and step before the proposed update. At n ≥ 8 a sufficient set of conditions is
= B_j > 0,       u_j ≤ −1/(4n),       j ≥ 2 log n.
The zero updates preserve these conditions. For a ≥ 144 they hold by j = 8a. The gain from the steps with j from a through 8a−1 is at least 1/(576a²). This exceeds the first cost 1/[4a²(a+1)]. The intervening gains are nonnegative. At N both the retained and restarted conditions apply.
### 8i | What that leaves to prove
For each such a it is enough to rule out a gap in the passing positions from a through N, including N. A gap extending across N would force a failure followed by a pass at or beyond N, or a gap in that initial segment. The proof given here leaves the initial segment as a separate condition for each a.
~ [12] J. Ward, Where does the vorticity grow?, revision 021, pp. 42–44. See permanentExit, uniformSuffix and finiteReduction. The statement concerns hypothetical arrivals. It gives no location for the next prime.
---
# What survives at a prime peak?
### 09 | The size of a slope I had already measured
In Study 043 I asked what I lose if I keep the fact that I reached a peak and throw away the two slopes. The average in §2 does not enter this calculation. Here the reference is a single measured value.
Let U(i) = θ(2i) − 2θ(i), x = ⌈5p/4⌉ and y = ⌈3p/2⌉. Put b_i = 1 up to but excluding x and 1/3 thereafter. I use the score from Note 01, with p selected as a peak there.
= F_{peak} = √p Σ_{p ≤ i < y} b_i [U(i) − U(p)]/[2i(i+1)].
Leave the zero term at p alone. At every later position subtract q in place of U(p). The score changes by K[U(p)−q], where the sum of the remaining weights telescopes to
= K = √p [(1/(p+1) − 1/x)/2 + (1/x − 1/y)/6].
This same shift passes through the lower estimate in Note 01, §§13–18, because the jump sizes and their relative positions stay fixed. Write r ≤ 0 for the scaled right slope defined there. If all I keep is the peak condition, the upper endpoint for the reference is U(p)−r. The lower estimate therefore changes by Kr.
| Peak p | Signs only | Keep the slopes | Actual score
| 19 | 0.00858789 | 0.07966441 | 0.08821064
| 2,821,733 | 0.02322145 | 0.02333780 | 0.04819459
: Table 9. Study 043 [5]. The numerical comparison level is 0.0233. The first column of estimates falls short in both rows. Both scores exceed it.
At 2,821,733, omitting two zero endpoint deviations improved the bound by about 0.00000011. Keeping the measured slope recovered about 0.00011635. I had more to lose by discarding a measurement than I could gain by that refinement of the bound.
Here I can say exactly how much was lost. I still need a bound that holds for every sufficiently late peak. Nothing about the running average supplies that estimate.
---
# Where does the history end?
### 9a | Keep both slopes and stop at 2p + 1
At a peak I can read both slopes once I know the primes through 2p+1. What part of the final score can I already calculate? Study 044 [10] let me put a number on the part I still needed.
Use ⟨f⟩ for the weighted sum in §9 over p < i < y, including √p, so ⟨1⟩ = K. Each i is below the boundary 2p+1. Each 2i is beyond it. I can keep the earlier prime weights and put in two units of reference growth for each step after p. That gives a measured history M and a signed later contribution G.
= M = ⟨θ(2p+1) − 2θ(i) + 2(i−p) − U(p)⟩,
= G = ⟨θ(2i) − θ(2p+1) − 2(i−p)⟩.
Adding gives F_{peak} = M+G. In the study I first measure the history from the upper anchor U(p)−r, obtaining H₀. That makes M = H₀−Kr. Using the other slope gives the same M. There is only one correction to apply.
@ twopeaks
: Figure 4. The open circle includes the slope correction. The filled circle includes the later weights. The top arrow ends to the left of zero. The bottom one crosses the target in the other direction.
At 17 the history looked sufficient by about 0.00002571. The later loss was 0.02862468. At 27,466,501 the history needed another 0.04420225. The later primes contributed 0.07293848. In each case I had both slopes before I knew the final answer.
### 9b | Change the convention without changing the score
There are 2(i−p)−1 integers in the later interval. Using that length in both lines subtracts K from M and adds K to G. Among the 104,190 sampled peaks above 17 in Study 044, the number starting below 0.0233 changes from 5,690 to 5,692. Every final score stays fixed.
~ [10] J. Ward, How much must the later primes add?, Study 044. See Note 01, §§19–22. The symbol G here denotes the later contribution called U in that study.
---
# How much room did I have?
### 9c | A shortfall or a surplus
If M is short of 0.0233, the later primes have to make up the difference. If M is already above it, the question is how much I can afford to lose. Write D = 0.0233−M. The same test covers both situations.
= F_{peak} ≥ 0.0233    ⇔    G ≥ D.
In Study 044 the later sum was negative at 30,462 of the 104,190 archived peaks above 17. The measured history had enough room for every one of those losses. At the 5,690 peaks where M was short, the later sum covered the difference every time.
### 9d | Extend the range
| Study | Peaks above 17 | Shortfalls | Recovered
| 044 through four billion | 104,190 | 5,690 | 5,690
| 045 added range to eight billion | 28,582 | 2,312 | 2,312
| Combined | 132,772 | 8,002 | 8,002
: Table 10. The second row contains only the added range. These are floating-point calculations. The peak at 17 is shown separately in Figure 4.
The smallest recovery was about 1.65 times what was needed. It occurred at 27,466,501, the lower example in Figure 4. The largest loss consumed 65.37% of the available surplus. Those ratios describe the sample, and I have no uniform estimate for either of them.
@ windows045
: Figure 5. The lowest combined score above 17 occurred at 595,876,661. The short window missed the target. Including the wider window with weight one third raised the result to 0.03823318.
I can now state the difference between the two experiments. In §6 I changed the history and kept the weights. That could reverse a sign. In §9b I changed where I assigned one unit in each term. That changed both parts by exactly opposite amounts.
~ [11] J. Ward, Deficit and surplus at prime peaks, Study 045. See Note 01, §§23–24 for the separate tests recorded before extending the range.
---
# What moves with the fluid?
### 10 | Change the field and the walls separately
If I measure squared vorticity inside a shrinking shell, how much of the change came from the fluid and how much came from moving the shell?
Write u_{vel} for the selected forced velocity in [6, 8], at viscosity one. Put τ = 1−t and d = 1/2−h for its profile exponent h. Choose radii 0 < a < b with a² > 4X for the exterior cutoff X. Write M(τ,u) for the integral of |ω|²/2 at time 1−τ over the cylindrical shell
= a√u ≤ r ≤ b√u,        |z| ≤ (u/2)^d.
On the actual shell u = τ. To vary one argument at a time I need the profile in a neighborhood of the diagonal. For sufficiently small positive τ the exterior formula gives, locally,
= M(τ,u) = 2(1/2)^d u^d τ^{−1−2h} J(√(u/τ)).
Here J(v) is the integral from av to bv of K(r), where K is πr times the square of the unit-scale model axial vorticity. Write J = J(1), L = J′(1) = bK(b)−aK(a) and P = 2(1/2)^d τ^{−3/2−3h}. Differentiating in physical time on the diagonal gives
| Change allowed | Rate
| Evolve the field, fix the walls | P [(1 + 2h)J + L/2]
| Move the walls, fix the field | P [−dJ − L/2]
| Move both together | (1/2 + 3h) M(τ,τ)/τ
: Table 11. The two radial boundary terms cancel. The height change contributes −dPJ. The total is positive for this profile.
In this region (ω · ∇)u_{vel} = 0. At fixed spatial points the local enstrophy density increases through ω_z Δω_z > 0. These are local statements for a particular forced flow. The table alone assigns no separate sign to the wall contribution.
The question shared by the three calculations is quite small. What did I hold fixed when I took the difference? The answer is a history in §6, an anchor in §9 and a region of integration here. Each requires its own calculation.
~ See Note 02 for the separate smooth periodic example. Earlier analysis of the global exponent is discussed in [7]. I make no claim about unforced breakdown.
---
# Evidence and sources
### 11 | What I checked
The identities in §§2–6 can be checked by expanding squares and summing differences. The saved Lean records in [1–3] cover selected sign, reset and decision statements. The seven main results in [3] include the agreement rule, the exclusion bound and the simplified sign condition. A proof of the simplified condition makes no assertion that the simplified and original sums agree.
The accompanying references.py works from the definitions with 54-digit decimal arithmetic. It recomputes Table 1 and checks all endpoints through the reported first reversal for each of the 17 delayed starts. The script window_counts.py checks the two original searches. Tables 5 and 8 report extended searches from [4]. The saved records there cover the exact update tests and the run bound.
The numerical checks and the prior Lean records serve different purposes. The counts, the three selected misses and the 17 delayed examples are numerical evidence. No new kernel replay of the manuscript is claimed. The script history.py checks the interval summaries and selected prime calculations. New sources [9–12] appear beside the results. The notation in §§9 and 10 is local.
### 12 | Sources and related work
~ [1] J. Ward, Where does the vorticity grow?, revision 016, pp. 27–30. See the companion studies, which retain the original page numbering.
~ [2] J. Ward, same work, revision 017, pp. 31–32. Restarting the mean and the weights. Includes the threeWays sign example.
~ [3] J. Ward, same work, revision 018, pp. 33–34. First reversals, the two possible weights and the conditional estimate.
~ [4] J. Ward, same work, follow-up 019, pp. 35–38. Calculations dated 24 December 2026 UTC. Includes the longer searches and the denominator comparisons.
~ [5] J. Ward, What do the peak slopes tell us?, Study 043. The earlier prime comparison is numbered separately from the fluid studies. | https://doi.org/10.5281/zenodo.25582426
~ [6] OpenAI, NavierStokesAndEuler, selected forced whole-space construction. | https://github.com/openai/NavierStokesAndEuler
~ [7] A. Bouzekri, Local Reynolds number criteria, §5.3. | https://arxiv.org/abs/2611.31565
~ [8] J. Ward, Where does the vorticity grow?, revision 018, pp. 18–20 and 25. See also Mathematical Notes, Edition 03, Note 02. | https://doi.org/10.5281/zenodo.25586264
: James Ward proposed the questions and selected the comparisons. The accompanying studies include the source arguments, computational checks and selected formal statements.
