# What does RH tell me at a prime peak?

**James Ward** · Comparison 017 · 23 December 2026 UTC · [ORCID](https://orcid.org/0009-0005-2476-7489)

*FOLLOW-UP TO COMPARISON 016*

If I assume the Riemann hypothesis (RH), can I read off how far my prime count will move after a local maximum? I went back to the same peak and measured it two ways. At p = 17 one test passes and the other fails.

> **p = 17**  ·  L = +0.00703016  ·  F = −0.00529897

The earlier test asks for L ≥ −1/16. It includes prime powers. The second asks for F ≥ 0.0233 and follows the change in a count made with primes alone. Both use the peak selected in Note 01. [N1, 01A]

## What I would change in the earlier comparison

I would put the formal statements side by side before comparing the methods. Alpöge and Claude’s work and OpenAI’s work include statements about every nontrivial zeta zero. I had concentrated on how the arguments get there. The distinction matters for my own question. [A3–A6, O3–O5]

My argument goes from an eventual bound at peaks to RH. Reading that implication backwards would give me an estimate I have yet to establish. An external proof of RH can supply the hypothesis in the classical convexity criterion for xi. [Xi, N1] That is a different use of RH from proving my bound on primes.

## One connection I can make

For large selected peaks, the difference L − F tends to a fixed negative number, about −0.07706002. Pages 3–4 give the calculation. It explains why a uniform lower bound for F would help even though the two tests disagree at 17.

> The open question in this note is whether every sufficiently late peak clears the required bound. The largest search reported here ends at four billion.

James Ward proposed the tests and comparison. OpenAI Codex assisted with the derivation, source review, software, calculations and writing. No independent replay of the external proofs or new proof of RH is claimed.

---

# Which zeros do the statements cover?

*CLAUDE, ALPÖGE AND OPENAI*

## A proportion and a statement about every zero

The August paper credited to Claude gives a lower limit of at least two thirds for the share of nontrivial zeros that are simple and on the line. An optimized window raises it to about 0.6725. The arXiv paper lists Levent Alpöge and Ralph Furman, who credit Claude with discovery. Anthropic’s Zeta23 separates these results in Theorems B and D. A proportion alone allows exceptions. Conversely, a location theorem alone does not make a zero simple. [C1–C4]

Alpöge’s later account describes work with Claude on RH and Dirichlet L-functions. Rubinstein explains how iterated theta lifts build up divisibility while the cost of the iteration grows. Andrew Sutherland reports checks of both the original and shorter formal proofs, including Mathlib’s RH statement. [A1–A4]

## The two Dedekind formulations

For a number field K, Statement 20 in the Alpöge–Anonymous–Claude release gives an entire function Z agreeing with (s − 1)ζ_K(s) for Re s > 1. Every zero of Z in Re s > 0 must have real part 1/2. OpenAI’s family 384 asks about any continuation of ζ_K holomorphic away from 1 and its zeros in 0 < Re s < 1. It also proves a separate classical RH target. [A5, O3, O4]

> Multiply the latter continuation by s − 1 away from 1. It agrees with Z on an open half-plane and hence throughout the punctured plane by the identity theorem. In the open strip the factor never vanishes.

This compares their strip conclusions. It leaves the existence assertions and behavior at 1 separate. Taking K to be the rationals gives the familiar zeta question. Sutherland reports successful checks of both releases. His family 384 check identifies revision 0a7d702ba75d. The manuscript cited here is at 25d68c071b48. [A6, O5]

## Which arithmetic estimate would I need?

OpenAI’s rational example controls an excess of a sum weighted by log q / q. The weight in Comparison 016 changes sign even between 4 and 8, powers of the same prime. A direct transfer must account for both signs, the deterministic term and the selected index. See lines 889–897 for the tensor functional. This corrects page 9, source [6] on page 13 and row O3 in the earlier ledger. [016, O2]

OpenAI’s earlier zero-free regions leave part of the strip untreated. Family 386 treats elliptic curves and their symmetric powers. Those functions have a different normalization. See the source comparison in Scope.md. [O1, O6, O7]

---

# Keep the peak and change the count

*THE TWO SCORES*

Write W(j) = log j at primes and zero elsewhere. Let θ(n) sum W through n. In ψ(n), include log q once for each power qᵏ ≤ n of every prime q, starting at k = 1. Use natural logarithms throughout.

> V_A(n) = Σ [A(j) − j] / [j(j + 1)] + 1/(16n²)     for n ≤ j < 2n

Choose an integer p ≥ 3 where V_θ is at least as large as its two neighbors. Set x = ⌈5p/4⌉ and y = ⌈3p/2⌉. Keep both ceilings. [N1]

> M_A = (2V_A(x) + V_A(y))/3 − V_A(p)

> L = √p M_ψ                    E = √p (M_ψ − M_θ)

## Where F comes from

Let U(i) = θ(2i) − 2θ(i). Put wᵢ = 1/[2i(i + 1)] and take aᵢ = 1 up to but excluding x, then 1/3 from x through y − 1. All sums over i below run from p through y − 1.

> F = √p Σ aᵢ wᵢ [U(i) − U(p)]

The p term is zero. Each step from i to i + 1 with i < x contributes to both later readings. For i ≥ x, only the farther reading still changes. That accounts for the factor 1/3 in the second part.

## The term left out by subtraction

Subtract two neighboring windows in V_θ. Only the entry at i leaves. Entries 2i and 2i + 1 come in. Since 2i is composite for i ≥ 2, cancellation gives

> H(i) = [V_θ(i + 1) − V_θ(i)] / wᵢ = U(i) + R(i)

> R(i) = i W(2i + 1)/(2i + 1) − 1/2 − 1/[8i(i + 1)(2i + 1)]

Summing those differences to x and to y, with the original weights, gives the exact relation

> L = F + E + √p Σ aᵢ wᵢ [U(p) + R(i)].

This identity holds before I use the peak condition. That condition controls the last sum.

---

# How much does the omitted term cost?

*AN ESTIMATE AT THE SELECTED INDEX*

At a peak, H(p − 1) ≥ 0 and H(p) ≤ 0. The second sign gives U(p) ≤ −R(p). For the other direction, use the change in U from the preceding index.

> U(p) = U(p − 1) + W(2p − 1) − 2W(p)

> U(p) ≥ −R(p − 1) − 2 log p

For p ≥ 3 and p − 1 ≤ i < y, we have 2i + 1 ≤ 3p and |R(i)| ≤ log(3p). Thus |U(p)| ≤ 3 log(3p). The weights are positive and their sum before multiplication by aᵢ is (1/p − 1/y)/2. Page 3 now gives

> |L − F − E| ≤ 2 log(3p) / √p.

## The part that stays

By the prime number theorem, θ(√t) is asymptotic to √t. In ψ(t) − θ(t) the higher powers beyond the squares contribute O(t^(1/3) log t). Integrate against dt/t² from n to 2n. This is exactly the weight in V, since the counts are constant on each unit interval. The correction 1/(16n²) cancels. [N1, §3]

> V_ψ(n) − V_θ(n) = 2(1 − 1/√2)/√n + o(1/√n)

Using x/p → 5/4 and y/p → 3/2 gives E → −c, where

> c = 2(1 − √(1/2)) [1 − (2√(4/5) + √(2/3))/3].

It follows that L = F − c + o(1) along the selected peaks. Lower bounds 0.707, 0.894 and 0.816 for the three square roots give c < 0.077352 < 0.078 by squaring and substitution.

## What would be enough?

Any eventual floor F ≥ b with b > c − 1/16 would suffice for L ≥ −1/16 eventually. The boundary is about 0.01456002. The working target 0.0233 leaves room. At equality the sign of the remaining error would still matter.

This derivation is a written argument for review. The Lean file covers the separate split on page 5. The small numerical checks test the identity on page 3.

---

# How much of the margin can be lost?

*THE SECOND WINDOW*

At each position j from x + 1 through y − 1, split the net jump W(2j − 1) − 2W(j) into its positive part uⱼ and the magnitude vⱼ of its negative part. Leave the jump at x in place. Let m be the smaller of the two sums of uⱼ and vⱼ.

Remove m from each side in proportion to its jump sizes. If m is zero, leave the path alone. This keeps both endpoints fixed. Call the score of the remaining path B. A jump at j contributes at every index from j until the window closes. Summing those weights gives its duration D(j).

> D(j) = (√p / 6)(1/j − 1/y)

> F = B + m (mean rise duration − mean fall duration)

The means are weighted by uⱼ and vⱼ respectively. When m = 0 take the whole added term to be zero. This equality lets me ask how much of the margin above t = 0.0233 the signed loss B − F can use.

> If B ≥ t and B − F ≤ (2/3)(B − t), then F ≥ t + (B − t)/3.

The two conditions are stronger than F ≥ t. For instance, with B = 0.060 and F = 0.030 the target holds but the allowance is exceeded. The factor two thirds here was chosen after earlier measurements. It has no connection to the proportion of zeros in the August paper.

## Which inequality needs a proof?

When F ≥ B the loss is nonpositive, so checking B ≥ t suffices. When F < B the loss is positive. If the allowance covers it, B must already exceed t. The two cases can have different starting points. Take the later one.

## Two different peaks

At 253,626,733 the reference B came closest to the target among peaks above 17. It was about 0.02407913, and F rose to 0.05509751. At 600,265,117 the reference was 0.06793504 and F fell to 0.04274775. That used about 56.43% of the margin. Taking the lowest reference from one peak and the largest loss from another would lose the pairing.

In Pairs.lean, actualSplit gives the equality, jointTarget gives the implication and eventualBranches assumes eventual bounds for the two signs. The name claim016 there denotes the F target. It is distinct from the L test in publication 016.

---

# What the two searches actually tested

*NUMERICAL RECORD*

Addendum 01A checked L at 38,001 peaks from 3 through 600 million. All cleared −1/16. Its unique minimum was about −0.04218881 at 595,870,147. The earlier seven small exceptions in Note 01 concern the additional condition E < −1/16. Neither count needs correcting. [N1, 01A]

The new search tested F and the paired conditions on page 5 from 13 through four billion. It detected 104,192 peaks. All 37,999 locations in the common range through 600 million match 01A, which also includes 5 and 7. At the minimum of L, the new F is about 0.03838528.

> **p = 17**  ·  B = −0.00050592  ·  F = −0.00529897

The only observed failure was at the peak p = 17. The first detected peak, 13, passed. The table starts at 19 to show the margins after the exception. The last detected peak was 3,999,236,081.

|Range of p|Peaks|Least B|Least F|Most used|
| --- | --- | --- | --- | --- |
|19 to 610 million|38,937|0.02407913|0.03823318|56.43%|
|Over 610 million to 2 billion|40,672|0.04751600|0.04654295|36.25%|
|Over 2 billion to 4 billion|24,581|0.04497889|0.05088079|30.68%|

“Most used” is the maximum of (B − F)/(B − 0.0233) at the same peak. The split at 610 million marks the end of the sample used to propose the allowance. After 17 there were 53,011 positive contributions, 51,178 negative ones and one zero at 19. Some later data overlap earlier exploratory work.

## What I checked

The new calculation uses a segmented sieve and compensated floating-point sums. The first two billion were also checked with ordinary sums using the same underlying code. I checked the saved rows, compared the peak lists and rebuilt the small example directly. The new search has no certified rounding bounds. It does not extend the interval evidence for L beyond 600 million.

The accompanying checker also recomputes the two-window identity for indices 3 through 200. The formal checks of the split do not establish that the sieve implements the definitions or that the proposed inequalities persist.

The source register and the revised ledger with twelve original and five additional entries accompany this note. The four-sphere comparison on the next page is separate from the argument about prime counts.

---

# Could one test recognize every sphere?

*COMPANION TO NOTE 07  /  FOUR DIMENSIONS*

In Note 07 a ball can finish in the same position after one turn or two. The paths lift to different endpoints, −1 and +1, when both start at +1. That example concerns rotation loops. Perelman’s theorem concerns closed simply connected three-manifolds. [N7, T7]

## A different question in dimension four

Suppose someone gives me the list of faces of a triangulation, with the promise that it describes a closed connected piecewise linear four-manifold. Could one procedure always stop and tell me whether the space is the four-sphere?

Claude’s Theorem 1.1 starts with a finitely presented group whose word problem is undecidable. From a word w the construction computes a triangulated homology four-sphere. Both possible answers therefore give the same homology. [T1–T3]

|Input word|What the construction gives|
| --- | --- |
|Equals the identity|A space piecewise linearly homeomorphic to the standard four-sphere.|
|Does not equal the identity|A fundamental group containing a free group of rank two.|

In the second case the manifold cannot even be homotopy equivalent to the sphere, whose fundamental group is trivial. So a recognizer that worked on every promised input would decide the word problem. The contradiction concerns every possible algorithm. Showing that one measurement loses information would be a weaker result.

## Does this settle the question of exotic spheres?

No. The two cases avoid that question. The separate OpenAI and Anthropic developments studied by Sutherland address a smooth manifold homotopy equivalent to the sphere but not diffeomorphic to it. MacManus and Vankov supply another route to topological unrecognizability. [T4, T5]

The formal reduction uses piecewise linear constructions. The smooth comparison allows a compatible smoothing. The classical smoothing theorems are outside the formalization. I compared the paper and its Lean statements without replaying the proof. [T6]

The question about primes asks for a bound beyond a cutoff. No reduction here connects it to sphere recognition or shows it undecidable.

---

# Sources and editions

*READING RECORD  /  LINKS OPEN THE CITED WORK*

The research cutoff is 23 December 2026 UTC. The catalogue search and the reasons for selecting these works are in Scope.md. The formal checks cited below are reports by their authors and Andrew Sutherland.

- **016** [James Ward • Three comparisons on the Riemann hypothesis](https://doi.org/10.5281/zenodo.25552641)
- **01A** [James Ward • Prime peaks through 600 million](https://doi.org/10.5281/zenodo.25552379)
- **N1** [James Ward • Note 01, §§1–9, including the square correction](https://github.com/fractaloctopus/millennium-problem-notes/blob/cd62341217fefdf1bdc8b5ffc10954856a2601f3/Companion/Source/01-riemann.md)
- **Xi** [James Ward • Three-point tests for the Riemann xi function, v3](https://doi.org/10.5281/zenodo.25216906)
- **C1** [Claude • August paper on simple zeros, abstract and §§3–4](https://assets.claude.com/95c246936988e43127bc6b2ceb7077c1dad2d68e.pdf)
- **C2** [Alpöge and Furman • Communication and credit, arXiv v2](https://arxiv.org/abs/2608.13637v2)
- **C3** [Anthropic • Zeta23, statements B, D and E](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23)
- **C4** [Anthropic • How the August finding was reviewed](https://www.anthropic.com/research/riemann-zeta)
- **A1** [Levent Alpöge • Account of the collaboration with Claude](https://alpo.ge/remark.pdf)
- **A2** [Michael O. Rubinstein • Outline, steps 2 and 5–10](https://math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf)
- **A3** [Andrew Sutherland • Original RH verification](https://math.mit.edu/~drew/grh/)
- **A4** [Andrew Sutherland • Shorter editions, five targets](https://math.mit.edu/~drew/shortgrh/)
- **A5** [Alpöge–Anonymous–Claude • Statement 20, entire function](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/statements/ExtendedRiemannHypothesis.lean)
- **A6** [Andrew Sutherland • Verification of the 41 statements](https://math.mit.edu/~drew/alpoge-anon-claude/)

---

# Sources and editions

*OPENAI, TOPOLOGY AND THE ACCOMPANYING FILES*

- **O1** [OpenAI • Catalogue of mathematics manuscripts](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md)
- **O2** [OpenAI • Family 384, tensor functional, lines 889–897](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L889-L897)
- **O3** [OpenAI • Family 384, scope and challenge statements](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/384.md)
- **O4** [OpenAI • Family 384, solution and classical RH](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean)
- **O5** [Andrew Sutherland • Family 384 checks on revision 0a7d702ba75d](https://math.mit.edu/~drew/erh/)
- **O6** [OpenAI • Family 386 and release history](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/history.md)
- **O7** [Andrew Sutherland • BSD and elliptic curve checks](https://math.mit.edu/~drew/openai-bsd/)
- **N7** [James Ward • Note 07, rotation loops and the three-sphere](https://github.com/fractaloctopus/millennium-problem-notes/blob/cd62341217fefdf1bdc8b5ffc10954856a2601f3/Companion/Source/07-poincare.md)
- **T1** [Claude • No Algorithm Recognizes the 4-Sphere, Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/four-sphere-recognition-undecidable.pdf)
- **T2** [Claude • Formal definitions, SphereReduction and Unrecognizable](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Statements.lean)
- **T3** [Claude • Main theorems and proof terms](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Main.lean)
- **T4** [MacManus and Vankov • Topological recognition, arXiv](https://arxiv.org/abs/2612.23192)
- **T5** [Andrew Sutherland • Two smooth four-sphere developments](https://math.mit.edu/~drew/exotic4sphere/)
- **T6** [Claude • Formalization and smoothing conventions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/README.md)
- **T7** [Clay Mathematics Institute • The three-dimensional theorem](https://www.claymath.org/millennium/poincare-conjecture/)

See Ledger.csv for the corrections to Comparison 016 and the conditions still required. See README.md for calculation instructions. Contact and authorship are recorded under ORCID 0009-0005-2476-7489.
