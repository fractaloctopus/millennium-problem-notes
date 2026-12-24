# Supporting study 022 · Where does the vorticity grow?

James Ward · Revision 022 · Proof pages 45–50 · Author review

The page numbers below refer to the study. For pages 1–44 see [the earlier text through 021](../Study-notes.md). For the revised argument see pages 13–21 of the working paper. Its notation and figure numbers are local to that paper. An equals sign at the left margin introduces a displayed expression in the source.

## 45 · Can an early gap reopen?

I now get a no-return result for the whole hypothetical experiment. The argument combines a finite calculation with inequalities for the larger starts. The distinction between that argument and the part checked in Lean matters here.

## The claim

Fix any positive integer a. Keep the prime history through k = a − 1. For each j ≥ 0 put zero prime weights at a through a + j − 1 and log n at n = a + j. Test the two sums on page 40 with the original weights. Write E(j) when the retained sum is strictly negative and the reset sum is strictly positive.

= If l ≤ i ≤ r and E(l) and E(r) hold, then E(i) holds.

This allows an empty set or an interval with no last length. It rules out a failure between two passing lengths. Each proposal uses a fresh copy of the same prefix. A sequence of actual primes arriving in one calculation is a different experiment. Page 33 already gives a return in that setting.

## How I split the question

For a ≤ 10,000 I checked the early positions by interval arithmetic and used the stopping tests on pages 40–43. For a ≥ 10,001 I use

= 19k ≤ 20t ≤ 21k,    t = θ(k).

A sieve with outward log bounds verifies this for integer k from 10,000 through 3,594,641. Above that, Dusart [8] gives |θ(k) − k| ≤ 0.2k/(log k)², more than enough.

Put L = log n. Throughout the larger range L ≥ 9 and L³/n ≤ 1/10. Indeed (log x)³/x decreases for x ≥ 10,000 and log 10,000 < 10. In particular 100L² ≤ n.

I first show that a positive reset reading cannot turn nonpositive. Next I locate where the retained sum could first be negative. From there it decreases in the early region, stays strictly negative across the middle region and increases in the late region. The next four pages give the estimates. Page 50 separates the formal and numerical checks.

---

## 46 · When does the reset test switch on?

Let Bⱼ be the weighted sum after j zero weights. Put u = 4aMⱼ, using the step magnitude on page 44. For j ≥ 1 the average gives

= u = 2 ∑ [i a/(a + i − 1)] / [j(j + 1)],    1 ≤ i ≤ j.

To get this formula, multiply each zero-step update by its two averaging denominators and telescope. The positive weights 2i/[j(j + 1)] add to one. Thus a/n ≤ u ≤ 1. I multiply all sums on this page by 16a³. With b = 16a³Bⱼ and v = 2u + 2(a/n)(L − 1), the final proposed gain is

= G = 2a v [u − v/(j + 2)]/(n + 1).

For this last update the scaled old step is −u. The scaled new step is −u + v/(j + 2). Substituting these two values into the gain on page 34 gives the expression above.

So 2(a/n)L ≤ v ≤ 2L. The first zero reading costs 4a/(a + 1). All further zero updates give nonnegative gains. By page 35, their sum is at most a(j + 1)(1 − u²)/n ≤ 2j(j + 1)/a.

## A necessary delay

At j = 0 the proposed update is nonpositive. Suppose 1 ≤ j ≤ 2L. The bracket in G is at most 1 − 2(a/n)L/(j + 2), hence at most 1/(L + 1) + j/n. It follows that

= b + G ≤ −4/(L + 1) + [4 + 2j(j + 1) + 4Lj]/a < 0.

For the last inequality the numerator is at most 17L². Also a ≥ n − 2L ≥ 0.99n and L³/n ≤ 1/10. These imply 17L²(L + 1) < 4a. Passing therefore requires j > 2L.

## Why one more step suffices

I show next that every j ≥ 2L + 0.9 passes the reset test. At the next position the log increases by less than 1/n. Hence j > 2L at any passing position puts its successor above the sufficient threshold. The same argument applies at every subsequent position.

---

## 47 · Why the reset sum stays positive

First consider 2L + 0.9 ≤ j ≤ 4L. Put ρ = (j + 1)/(n + 1). Both a/n and a/(n + 1) are at least 1 − ρ. Since L ≥ 9 and L³/n ≤ 1/10, we have ρ < 0.006 and Lρ < 0.05. Substitution in the gain on page 46 gives

= G/4 ≥ (1 − ρ)² [2.9L/(2L + 2.9) − Lρ] > 1.

That covers the initial cost by itself. For 4L ≤ j ≤ a/4 the two ratios are at least 0.79 and 2L/(j + 2) ≤ 1/2. Thus G/4 ≥ 0.79² L(0.79 − 0.5) > 1.

For a/4 ≤ j ≤ a/2 the ratios are at least 0.65. Here 2L/(j + 2) ≤ 8L/a < 0.02 because n ≤ 1.5a and 100L² ≤ n. So G/4 ≥ 0.65² L(0.65 − 0.02) > 1.

The common inequality in these three cases is G/4 ≥ R²L[R − 2L/(j + 2)], where R = a/(n + 1). It follows from the bounds on u and v once the square bracket is positive.

## A bound that no longer uses the last gain

Take p = ⌊a/8⌋ and r = ⌊a/2⌋. The formula for u on page 46 gives u at p at least 8/9. At r it is at least 2/3. For an upper bound use

= 1 − a/(a + i − 1) ≥ (i − 1)/(a + r − 1).

Multiply by i and sum through r. This gives u at r at most 1 − 2(r − 1)/[3(a + r − 1)] < 0.79. From p to r the update weights are at least 0.1. Each scaled gain equals 2a times the weight times the new u times the drop in u. The scaled gain over this stretch is at least

= 2a × 0.1 × (2/3) × (8/9 − 0.79) > 4.

The prefix sum is now positive and stays positive. For j ≥ a/2 with j ≥ 2L + 0.9, the final gain is nonnegative by page 40. This finishes the reset argument.

---

## 48 · Where can the retained test first pass?

Let k = a − 1, m = j + 1 and δ = t − k. Here n = k + m. Suppose the reset sum is positive. Then j > 2L. I claim that when n ≤ t + L the retained sum cannot be negative.

## The cost of reaching zero

Multiply the retained steps by W = 2k(k + 1). The initial step becomes δ. The proposed final step WZ is between zero and t + L − n = δ − (m − L), because k < n. In particular δ ≥ m − L.

For k < i < n each scaled zero-step change has magnitude at most 1.1. To see this, use page 41 and write the magnitude as

= [k(k + 1)/(i(i + 1))] × |(2t − i + 1)/(i − 1)|.

The first factor is at most one. The second is between zero and 1.1 since i ≤ n ≤ t + L and t ≤ 1.05k. At i = n, before inserting the final prime weight, that second factor is also at least 0.8. Indeed t ≥ n − L and 100L² ≤ n. The proposed final change therefore has magnitude at most L − 0.8 in these units.

## Comparing all the squared changes

Using the identity on page 40, the retained sum S multiplied by W² is bounded below by

= δ² − [δ − (m − L)]² − j(1.1)² − (L − 0.8)².

The first two terms together are at least (m − L)². At j = 2L the resulting lower bound is (L + 1)² − 2.42L − (L − 0.8)², which is positive. It only grows for larger j. This proves the claim.

Consequently every passing position satisfies t + log n ≤ n. That inequality continues to hold at each later position because log n grows by less than one per step. This places the first possible exit in a region where I can control the retained changes.

---

## 49 · Following the retained sign

After a pass, t + L ≤ n. I split the rest of the calculation into three regions. In the first, the retained sum cannot increase. In the second it must be strictly negative. In the third it increases.

## Through n ≤ 2t + 1

Put h = log(n + 1) − L. Then 0 ≤ nh ≤ 1. Substituting the steps into the difference on page 42 gives the sign of S(n + 1) − S(n) as the sign of

= AV + L(n − 2t − 1)(n + 2)²/[n(n − 1)],
= A = n + 1 − t − log(n + 1) − (1 + 2/n)L,
= V = n − 2t − 2L + nh.

Here V ≤ 0. If A ≥ 0 both terms are nonpositive. Otherwise A ≥ n − t − 2L + 1/2 ≥ 1/2 − L, since h + 2L/n ≤ 1/2. Also A < 0 gives V ≤ 2L − n.

The last fraction is at least one and n − 2t − 1 ≤ 0. An upper bound for the expression is therefore V/2 + L(n − 2t − 1 − V) ≤ L − n/2 + 2L² < 0. This proves the first comparison.

## From 2t + 1 through 2(t + L)

In this region n ≤ 3k, since t ≤ 1.05k and 100L² ≤ n. The proposed step has magnitude at least 0.49/[2(n + 1)]. The initial magnitude is at most 0.05/[2(k + 1)]. Thus Z² alone exceeds the entire initial square. The retained sum must be negative, even before deducting any of the squared changes.

## At and beyond 2(t + L)

Page 42 proves the retained sum increases from here on. Suppose two proposed positions pass. At every intermediate position the reset test still passes. In the first region the retained sum stays below zero by descent from the earlier pass. In the middle region the direct bound applies. In the last region a failure would rule out the later pass. This proves there is no gap.

---

## 50 · What the computer checked

The calculation uses only the hypothesized zero weights and one proposed log weight at a time. A passing length need not end at a prime.

## Large starts

For each integer a ≥ 10,001, the Lean theorem noReentry takes just the two bounds 19k ≤ 20θ(k) ≤ 21k, with k = a − 1. Once it has a passing length followed by a failure, it excludes every later pass. The proof uses neither a list of observed boundaries nor a maximum window length.

The input estimate on page 45 is supplied separately. The finite part uses a sieve. To bound log p, write p = 2ᵉy with 1 ≤ y < 2. For z = (y − 1)/(y + 1), sum the first 40 terms of twice the odd power series for atanh z. The remaining tail is at most 2z⁸¹/[81(1 − z²)]. The same formula at y = 2 bounds log 2. All arithmetic for these bounds rounds outward.

## Smaller starts

For each start through 10,000 the first calculation advances the zero-weight history. It tests each proposed log weight separately and discards that proposal before advancing. A passing position needs both strict signs. I checked the entire prefix through the first certified stopping point, including that position.

For six starts the reset bound B + d² < 0 on page 40 excludes every later pass. For the others the conditions on pages 42–43 exclude any return after a failure at or beyond the stopping point. A gap across the stopping point would therefore already be visible in the checked prefix.

The calculation covered 48,513,242 proposals. Of the 10,000 starts, 16 never passed. The other 9,984 had one interval each. A second calculation using the partial fractions on page 41 and a separate boundary search agreed on the overlapping ranges. The two programs share the logarithm bounds.

## Scope of the result

This is a computer-assisted argument. The Lean proofs cover the large-start implication and the rules for passing from finite checks to later positions. The numerical certificates and the published estimate are outside Lean. The conclusion concerns possible measurement responses. It does not locate the next prime or prove a new statement about fluid motion.

[8] P. Dusart, [Estimates of Some Functions Over Primes Without R.H.](https://arxiv.org/pdf/1002.0442#page=4), arXiv 1002.0442, Theorem 5.2, p. 4. This is reference [14] in the working paper.
