# What changes when I move the reference?
## Running averages, prime peaks and a moving fluid boundary
Abstract. I kept the integers from 114 through 127 in the same order and added the correction three ways. The answer was negative, then positive, then negative again. I separate restarting the average from restarting its weights. With the actual primes a reversal can disappear and return. If I keep the past fixed and try one first arrival at a time, can I lose a reversal and get it back? I show that the passing lengths form one interval whenever any pass. The computer-assisted proof combines a finite check with estimates for larger starts. I then ask what I already knew at a prime peak and what changes at a moving fluid boundary.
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
What if I keep the past fixed and vary the position of the first arrival? I take out the previous proposal before I try the next one. The proof on pp. 13–20 depends on that detail.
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
! What the example settles | The first prime need not be the first reversal. It is enough to follow one start to establish that distinction. Counting the other starts tells me how often I saw it within these limits.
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
In version 1.0 I wrote c = n−θ(n−1). Which primes did that include? In this experiment the history stops at a−1. All intervening weights are zero. For the retained sum and step I therefore use w = 1, q = n(n+1) and c = n−θ(a−1). Reverse the strict inequality to require a negative result. Both tests must pass. To try the next length I carry forward the zero-weight case. [4]
| Lengths passing both tests, from 1 through 64 | Starts
| None | 16
| One interval ending before 64 | 13
| One interval reaching 64 | 99,908
| Two or more separate intervals | 0
: Table 8. There were 99,937 starts and 6,395,968 hypothetical windows. This calculation allowed windows across 10,000. Its counts are separate from the observed windows in Table 5.
Through length 64, the passing lengths were 11–36 at start 14 and 21–64 at start 14,088. The first eligible position in that second example would be 14,108. It is even. The real prime at 14,107 came one reading earlier, and once it arrived the history changed.
! What the first scan could tell me | I found no split through length 64. What if the test failed at 65 and passed again at 66? I needed a comparison between proposals. Section 8k states the result.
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
! From examples to a proof | Once I have a pass followed by a failure, can I get another pass? The next page gives the cutoff from the first version of this paper. I then deal with the part before the cutoff.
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
After a zero, the step is a weighted mean of u_j and −1/(4n), with weights j and 2. It moves towards zero and stays at most −1/(4n). Thus B_j cannot decrease. The logarithm grows by at most 1/n, so the delay persists. For a proposal, j u_j ≤ −L/(2n) with L = log n. Thus its step lies between u_j and zero. Its gain is nonnegative. For a ≥ 144 all three conditions hold by j = 8a. The gain from the steps with j from a through 8a−1 is at least 1/(576a²). This exceeds the first cost 1/[4a²(a+1)]. The intervening gains are nonnegative. At N both the retained and restarted conditions apply.
### 8i | What the cutoff left to prove
For each such a it is enough to rule out a gap in the passing positions from a through N, including N. A gap extending across N would force a failure followed by a pass at or beyond N, or a gap in that initial segment. This is where version 1.0 stopped. I still had to deal with the initial segment and with starts below 144.
~ [12] J. Ward, Where does the vorticity grow?, revision 021, pp. 42–44. See permanentExit, uniformSuffix and finiteReduction. The statement concerns hypothetical arrivals. It gives no location for the next prime.
---
# Can the gap reopen?
### 8j | Go back to 115
At 130 I had lost the reversal. One reading later I had it back. How can I now say that once I lose it I cannot get it back?
It depends on what I did with 127. In §7 I kept it. In §8d, when I moved my proposal to 128, I took the weight at 127 out again. I was asking what would have happened if the first arrival had been at 128. By then I was already working with a different history.
@ compare115
: Figure 4. At every endpoint I test S < 0 < B. The top row keeps each actual prime. The bottom row tries just one log weight in the window. At 130 the restarted sum fails in the top row. Both retained sums are negative there.
Extending the bottom row, I get passing lengths from 11 through 1,930. That puts the first possible endpoint at 125 and the last at 2,044. Both are composite. The test tells me what the weight would do there.
### 8k | The interval statement
Fix a positive integer a. Keep the actual history through k = a−1. For j ≥ 0 put zero weights at a through a+j−1 and a single log weight at n = a+j. Write E(j) for a pass at length j+1.
! No return after a pass and a failure | If two proposed positions pass, every position between them passes. There is at most one interval of passing lengths. This conclusion by itself does not give a last passing length.
= ℓ ≤ i ≤ r,     E(ℓ) and E(r)     ⇒     E(i).
I use a finite computation for starts through 10,000. Above that I give an argument using just two bounds on the history. Neither part assumes where the next prime occurs.
~ [13] J. Ward, Where does the vorticity grow?, revision 022, pp. 45–50. The six proof pages are included as text with the checks. For the two rows see at115.csv.
---
# Which step did I carry forward?
### 8l | Write the two sums before testing the signs
Put t = θ(k) and L = log n. If no prime weight has arrived since k, the retained step at index i ≥ k is D_i. If I try the log weight at n instead, its step is Z_n.
= D_i = (t−i)/[2i(i+1)],        Z_n = (t+L−n)/[2n(n+1)].
At k = 0 set D₀ = 0. Apply the identity of §3 to the j zero updates and one proposed arrival. I get
= S_j = D_k² − Σ_{i=a}^{n−1} (D_i−D_{i−1})² − Z_n² − (Z_n−D_{n−1})².
Here S_j includes the proposal. To try n+1 I remove the two terms containing Z_n, deduct the squared change to D_n, then put in the two terms for Z_{n+1}. The old proposal has disappeared.
For the restarted calculation, let u_j and B_j be the step and sum after j zero weights. Start both at zero. If I give the next reading weight x, the new step and the sum I would obtain are
= z(x) = [j u_j + (x−1)/(2n)]/(j+2),      w = (j+2)/(n+1),
= T_j(x) = B_j + 2w z(x)[u_j−z(x)].
I test T_j(L), then keep u_{j+1} = z(0) and B_{j+1} = T_j(0). Thus
= E(j)     ⇔     S_j < 0     and     T_j(L) > 0.
### 8m | A check on the indexing
Write m = j+1. At step i, multiply the recurrence for u_i by i(i+1). The old term is (i−1)i u_{i−1}. Summing cancels all the intermediate terms. For any weights x_i in the window I get
= u_m = [Σ_{i=1}^m i(x_i−1)/(a+i−1)] / [2m(m+1)].
This is the expression used in the finite calculation. The program calls the length j. Its first test is at length one. That is E(0) here. The retained update adds 2Z_n(D_{n−1}−Z_n) to the sum for the preceding zeros. Expanding the squares above gives the same update.
@ removed
~ In the Lean files, potential minus charge is S_j. The proposed restarted sum is resetScore. See RangeTest.lean and Permanent.lean. The two strict comparisons in eligible use the same endpoint.
---
# Where did I stop checking?
### 8n | Starts from 1 through 10,000
I checked the proposals in order. I tested the signs at the stopping position as well. I call its length the cut. A cut at length m includes E(m−1). If I saw a pass, I counted the passes and compared that count with the last passing length minus the first, plus one. Equality leaves no gap.
For starts 1 through 6 I stopped once B_j + u_j² < 0. Why is that enough? After the first zero reading the negative step moves towards zero. In fact −4a u_j is a weighted average of the decreasing numbers a/(a+i−1), with weights proportional to i. So each further zero update gains at most u_j²−u_{j+1}², by §3 and w ≤ 1. Even the final proposal can add at most u_j². A negative upper bound stays negative.
For the other 9,994 starts I used both tests in §8h on the state before inserting the proposed weight. From the cut onwards a failure is permanent. If two passes straddled the cut, the cut itself would have to pass. Any gap would therefore already appear in the checked part.
@ cutratio
: Figure 5. Each point gives the last passing length divided by the length at which the direct scan stopped, for one of 9,984 nonempty sets. The upper endpoints come from a second calculation. The two procedures share the bounds on logarithms.
The first calculation tested 48,513,242 proposals. Sixteen starts never passed, namely 1 through 13, then 16, 17 and 29. Each of the other 9,984 had one interval. In 9,983 cases the cut itself passed. At start 15 the last pass came at length 19, before the cut at 22.
! The cut and the end | At 9,950 I stopped the direct scan at length 9,826. The last passing length was 1,582,359. I could rule out a gap long before I knew where the interval ended.
~ The files prefix.csv and study.csv give both lengths. The answer to the interval question uses the first calculation and the stopping argument. The second calculation also locates the endpoints.
---
# How long must the reset wait?
### 8o | The information I need about the past
Take a ≥ 10,001. From here on I use only
= 19k ≤ 20t ≤ 21k,       k = a−1,       t = θ(k).
The sieve verifies the bounds for 10,000 ≤ k ≤ 3,594,641. For k > 3,594,641, Dusart [14] gives |θ(k)−k| ≤ 0.2k/(log k)². The relative error is then less than 0.05. The first integer beyond the sieve is 3,594,642. For n ≥ 10,000, L ≥ 9 and 10L³ ≤ n, since (log n)³/n decreases there and log 10,000 < 10. Also 100L² ≤ n, by the same argument with the square.
@ ranges
### 8p | Why the first few proposals fail
At j = 0 the restarted gain is nonpositive. For j ≥ 1 set U = −4a u_j, b = 16a³B_j and v = 2U + 2(a/n)(L−1). By §8m,
= U = 2 Σ_{i=1}^j [i a/(a+i−1)] / [j(j+1)],       a/n ≤ U ≤ 1.
The scaled step changes from −U to −U+v/(j+2). The proposed sum, multiplied by 16a³, is b+G, where
= G = 2a v [U−v/(j+2)]/(n+1),       2(a/n)L ≤ v ≤ 2L.
The first zero update gives b = −4a/(a+1). Subsequent zero gains are nonnegative. Up to j their total in these units is at most a(j+1)(1−U²)/n, by bounding the earlier weights by the last one and summing the drops in squared steps. This is at most 2j(j+1)/a.
If j ≤ 2L the bracket in G is at most 1−2(a/n)L/(j+2) ≤ 1/(L+1)+j/n. Combining the two estimates gives
= b+G ≤ −4/(L+1) + [4+2j(j+1)+4Lj]/a < 0.
Indeed the numerator is at most 17L², a ≥ n−2L ≥ 0.99n and 17L²(L+1) < 4a. Any pass therefore requires j > 2L.
~ [14] P. Dusart, Estimates of Some Functions Over Primes Without R.H., Theorem 5.2, p. 4, arXiv 1002.0442. Use the column with exponent 2 and coefficient 0.2. | https://arxiv.org/pdf/1002.0442#page=4
---
# Why a positive reset stays positive
### 8q | One more reading is enough
I now show that j ≥ 2L+0.9 is sufficient for the restarted test. Together with the necessary delay on the previous page this settles the next step. If the test passed at j, then j > 2 log n. Since log(n+1)−log n ≤ 1/n, I have j+1 ≥ 2 log(n+1)+0.9. I can repeat this argument.
First let j ≤ a/2. Put R = a/(n+1). The bounds for U and v in §8p give, whenever the bracket below is positive,
= G/4 ≥ R² L [R−2L/(j+2)].
The first zero reading cost less than four in these units. I only have to show that the right side exceeds one.
For 2L+0.9 ≤ j ≤ 4L, put ρ = 1−R = (j+1)/(n+1). Using L ≥ 9 and 10L³ ≤ n gives ρ < 0.006 and Lρ < 0.05. Hence
= G/4 ≥ (1−ρ)² [2.9L/(2L+2.9)−Lρ] > 1.
For 4L ≤ j ≤ a/4 I have R ≥ 0.79 and 2L/(j+2) ≤ 1/2. The bound is at least 0.79² × 9 × 0.29 > 1. For a/4 ≤ j ≤ a/2 use R ≥ 0.65 and 2L/(j+2) ≤ 8L/a < 0.02, since n ≤ 1.5a and 100L² ≤ n.
### 8r | Once the earlier gains cover the cost
Let p = ⌊a/8⌋ and r = ⌊a/2⌋. Write U_i for the scaled magnitude after i zero weights. The average in §8p gives U_p ≥ 8/9 and U_r ≥ 2/3. Also 1−a/(a+i−1) ≥ (i−1)/(a+r−1) for i ≤ r. Taking the same weighted average gives U_r ≤ 1−2(r−1)/[3(a+r−1)] < 0.79.
From p to r the update weights are at least 0.1. Each scaled gain is 2a times the weight, the new magnitude and the drop in magnitude. Their sum is at least
= 2a × 0.1 × (2/3) × (8/9−0.79) > 4.
Thus B_j is positive for j ≥ r. The proposal adds a nonnegative gain when j ≥ 2L, since jU ≥ 2(a/n)(L−1) in the bracket in §8p. This proves the sufficient delay in the remaining range.
---
# When can the retained sum pass?
### 8s | What a first pass tells me
For the restarted calculation I needed a delay. For the retained calculation I need to know where that delay has put me in relation to the history. I claim
= E(j)     ⇒     t + log n ≤ n.
Suppose instead that n ≤ t+L and the restarted sum is positive. Put m = j+1 and δ = t−k. Then δ ≥ m−L and j > 2L. I can put the initial step and every subsequent change on the same scale by multiplying the steps by W = 2k(k+1). On this scale
= W D_k = δ,       0 ≤ W Z_n ≤ t+L−n = δ−(m−L).
For k < i < n the size of a scaled zero-step change is
= W |D_i−D_{i−1}| = [k(k+1)/(i(i+1))] |(2t−i+1)/(i−1)|.
The first factor is at most one. Since i ≥ k+1 and t ≤ 1.05k, the second factor is at most (2.1k−k)/k = 1.1. Its numerator before taking the absolute value is positive because t ≥ n−L. At i = n the second factor is also at least 0.8, by 100L² ≤ n. When I put in the proposed weight, the change becomes
= W(Z_n−D_{n−1}) = [k(k+1)/(n(n+1))] [L−(2t−n+1)/(n−1)].
Its magnitude is at most L−0.8. Substituting in §8l gives
= W² S_j ≥ δ² − [δ−(m−L)]² − 1.21j − (L−0.8)²
= ≥ (j+1−L)² − 1.21j − (L−0.8)².
At j = 2L the last expression is 1.18L+0.36. It increases with j from there, holding L fixed in this comparison. So the retained sum would be positive, contrary to the test.
! What I can keep | Once a proposal passes, n is already beyond t+log n. Each step adds one to n and less than one to its logarithm. I can use that inequality at every later position.
~ The corresponding results are energyGap, initialScale and endScale in Entry.lean, followed by startBarrier in Barrier.lean.
---
# What changes between two proposals?
### 8t | A difference with four steps
Keep a fixed. Call the last zero step o = D_{n−1}, the next zero step d = D_n and the two proposed steps z = Z_n and y = Z_{n+1}. Subtract the two retained sums in §8l. All the earlier squared changes cancel.
= S_{j+1}−S_j = z²+(z−o)²−(d−o)²−y²−(y−d)²
= = 2[(−y−(z−d))(y−z)+(z−d)(d−o)].
Here z−d = L/[2n(n+1)]. Put h = log(n+1)−L. The other three factors are
= −y−(z−d) = A/[2(n+1)(n+2)],     y−z = V/[2n(n+1)(n+2)],
= d−o = (n−2t−1)/[2(n−1)n(n+1)],
= A = n+1−t−log(n+1)−(1+2/n)L,     V = n−2t−2L+nh.
Multiplying the difference by 2n(n+1)²(n+2)² gives
= AV + L(n−2t−1)(n+2)²/[n(n−1)].
### 8u | The early part after a pass
Suppose n ≤ 2t+1. Since 0 ≤ nh ≤ 1, I have V ≤ 0. The second term above is nonpositive. If A ≥ 0 this already gives S_{j+1} ≤ S_j.
If A < 0, use h+2L/n ≤ 1/2. Then A ≥ n−t−2L+1/2 ≥ 1/2−L by §8s. Also A < 0 gives t > n−2L+1/2 and hence V ≤ 2L−n. The fraction (n+2)²/[n(n−1)] exceeds one. Replacing it by one gives the upper bound
= V/2 + L(n−2t−1−V) ≤ L−n/2+2L² < 0,
where I used 100L² ≤ n. So the retained sum cannot rise in this region after a pass. It started below zero and stays there.
~ For the expansion see exitIdentity in ExitGeometry.lean and earlyDelta in Descent.lean. The sign estimates are in EarlySign.lean.
---
# Can a failure fit between two passes?
### 8v | The middle and the far side
Take 2t+1 ≤ n ≤ 2(t+L). Here n ≤ 3k since 2t ≤ 2.1k and 2L ≤ n/4. Also n−t−L ≥ n/2−L ≥ 0.49n. Comparing just two squares gives
= |Z_n| ≥ 0.49/[2(n+1)] > 0.05/[2(k+1)] ≥ |D_k|.
The proposed step alone has used more than the initial square. Every other square in §8l is subtracted. Hence S_j < 0 throughout this middle region.
At n ≥ 2(t+L), return to the four steps in §8t. Now d−o > 0, z−d > 0 and y−z ≥ 0. Also −y−(z−d) ≥ 0 because A ≥ n/2+1−h−(1+2/n)L > 0. The retained sum strictly increases. The inequality n ≥ 2(t+L) persists because 2h ≤ 1.
@ regions
: Figure 6. Three ways to check an intermediate position after a pass. The regions are schematic. The middle argument bounds the value directly and makes no assumption about its slope.
### 8w | Put the two tests together
Suppose ℓ and r pass and ℓ ≤ i ≤ r. The restarted sum stays positive from ℓ by §§8p–8r. At i, write n = a+i. If n ≤ 2t+1 the retained sum is negative by descent from ℓ. In the middle it is negative by the square comparison. On the far side a nonnegative value would exclude the pass at r.
This covers every intermediate position for a ≥ 10,001. Section 8n covers the remaining positive starts. In either case an intervening failure is impossible.
! Why I kept the example at 115 | I removed the old proposal before I tried the next one. Keeping the prime at 127 changes the very difference I used in §8t.
~ See bridgeNegative, joinEarly, largeConnected and noReentry. The last two declarations are in Interval.lean. They take the two bounds on θ(k) in §8o as hypotheses.
---
# How would I check this result?
### 8x | Start with the numbers
At 130, did I keep the prime at 127? The two answers give opposite signs for the restarted sum. I would start with Figure 4 and at115.csv. The short check in verify.py works from the running averages and compares the two tables at all 10,000 starts.
The first calculation uses integer intervals. For each prime write p = 2^e y with 1 ≤ y < 2 and put z = (y−1)/(y+1). I bound log y by the first 40 terms of the series below and an upper bound for the remaining terms.
= log y = 2 Σ_{i=0}^{39} z^{2i+1}/(2i+1) + R,       0 ≤ R ≤ 2z^{81}/[81(1−z²)].
Use y = 2 for log 2. The program rounds outwards at scale 10^{36}. It bounds steps at 10^{16} and sums at 10^{32}. It takes all four endpoint products and stops if the bounds do not decide a test.
The second calculation works over ranges and uses the same logarithm bounds. Both runs reproduced the original tables. Compare them only through the cut. A last pass in prefix.csv can precede the final pass in study.csv.
### 8y | What did a separate calculation check?
What if the same error entered both tables? A separate program used decimal logarithms, a different sieve and the squared changes in §8l. It agreed on all 48,513,242 decisions and checked every stop, including the six negative bounds. A direct sum also checked the retained sign at each of the 9,984 last passes and the next position. For the restarted sign I used §8h, except at start 15 where both positions were checked directly.
The local rebuild covered Interval.lean and its 37 local dependencies. Across the twelve modules added in 022, 38 named statements matched the saved specifications. The kernel replayed 91 declarations including helpers. The only reported axioms were propext, Classical.choice and Quot.sound.
! Scope of the proof | Lean checks the implications. The finite calculations, their correspondence with the definitions and the use of Dusart’s bound remain outside Lean. These local checks do not constitute external peer review.
~ See Companion/Studies/Moving/022/Checks for the additional programs and replay results. The README in 022 gives the original calculations and the Lean instructions.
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
: Figure 7. The open circle includes the slope correction. The filled circle includes the later weights. The top arrow ends to the left of zero. The bottom one crosses the target in the other direction.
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
: Table 10. The second row contains only the added range. These are floating-point calculations. The peak at 17 is shown separately in Figure 7.
The smallest recovery was about 1.65 times what was needed. It occurred at 27,466,501, the lower example in Figure 7. The largest loss consumed 65.37% of the available surplus. Those ratios describe the sample, and I have no uniform estimate for either of them.
@ windows045
: Figure 8. The lowest combined score above 17 occurred at 595,876,661. The short window missed the target. Including the wider window with weight one third raised the result to 0.03823318.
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
The counts and individual examples are numerical evidence. The new kernel replay covers the twelve modules in §8y. It does not cover the full manuscript. The separate program history.py checks selected prime calculations. References [9–14] appear beside the results.
### 12 | Sources and related work
~ [1] J. Ward, Where does the vorticity grow?, revision 016, pp. 27–30. See the companion studies, which retain the original page numbering.
~ [2] J. Ward, same work, revision 017, pp. 31–32. Restarting the mean and the weights. Includes the threeWays sign example.
~ [3] J. Ward, same work, revision 018, pp. 33–34. First reversals, the two possible weights and the conditional estimate.
~ [4] J. Ward, same work, follow-up 019, pp. 35–38. Calculations dated 24 December 2026 UTC. Includes the longer searches and the denominator comparisons.
~ [5] J. Ward, What do the peak slopes tell us?, Study 043. See Companion/Studies/Peaks/043/Note.md. For the earlier comparison see Comparison 017. | https://doi.org/10.5281/zenodo.25582426
~ [6] OpenAI, NavierStokesAndEuler, selected forced whole-space construction. | https://github.com/openai/NavierStokesAndEuler
~ [7] A. Bouzekri, Local Reynolds number criteria, §5.3. | https://arxiv.org/abs/2611.31565
~ [8] J. Ward, Where does the vorticity grow?, revision 018, pp. 18–20 and 25. See also Mathematical Notes, Edition 03, Note 02. | https://doi.org/10.5281/zenodo.25586264
: James Ward proposed the questions and selected the comparisons. The evidence folder includes source arguments, calculations and saved proof records. Text, figures and data use CC BY 4.0. Original code uses MIT.
