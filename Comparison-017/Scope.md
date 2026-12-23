# How I chose the comparisons

James Ward · Comparison 017 · 23 December 2026 UTC · [Back to the paper](Paper.md)

My question was whether any of the published results gives the lower bound at the points selected by my test. A similar exponent, a familiar name or a common proof assistant would be a poor reason to say it does.

## The sources checked

The review covers public mathematical work located by 23 December 2026. I screened catalogues first, then checked the relevant statements, source passages and verification reports. The counts below measure the material searched. I did not read every proof or inventory every publication by the two companies.

| Collection | What was searched | What I followed |
| --- | --- | --- |
| [OpenAI mathematics](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md) | 756 manuscript entries, titles and abstracts at 25d68c071b48. I also checked the [release history](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/history.md). | Families 003, 382, 384 and 386 for zero-free regions, tensor methods, Dedekind zeta and elliptic curves. Family 381 for the distinct smooth four-sphere question. |
| [Anthropic formal mathematics](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/README.md) | Six project listings at 6bb031d7ecd6. | The [Zeta23 catalogue](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23) distinguishes counting with multiplicity, counting distinct zeros and extension to primitive characters. |
| [Alpöge–Anonymous–Claude](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/README.md) | The 41 announced statement names and the separate list of further theorems in the readable edition. | Statement 20 and related Artin results. Sutherland distinguishes [62 further results](https://math.mit.edu/~drew/alpoge-anon-claude/further/index.html) from the original announcement. |
| [Anthropic notes](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes) | 223 numbered directory names at a9d52cd52f43. | Note 000142. I read the 19-page paper alongside the main statement and proof files. See [the separate comparison](Four-sphere.md). |

I looked for Riemann hypotheses, zeros and zero-free regions, Dedekind zeta, prime counting, weighted prime sums, theta lifts, tensor estimates, four-sphere recognition and exotic spheres. The separately posted accounts by Alpöge, Rubinstein and Sutherland matter because the two organisations’ repository lists alone would miss them. The links on pages 8–9 distinguish author reports, statements and third-party checks. OpenAI describes the manuscripts as research outputs with varying verification status. The presence of an entry does not certify the result.

## What changes when the statement changes?

- **A zero-free region.** The two earlier OpenAI arguments exclude zeros to the right of 11/12 and 7/8 respectively. Moving the boundary left narrows the remaining strip. Neither boundary by itself reaches 1/2. Family 003 includes the [11/12 manuscript](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Quasi-Riemann-Hypothesis-October-5-2026/paper2.pdf) and the [7/8 manuscript](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Quasi-Riemann-Hypothesis-September-30-2026/paper.pdf).
- **A statement about every zero.** For the ordinary zeta function, the 384 solution contains an explicit RH theorem. The corresponding challenge file is a specification. Read the [solution](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean) and [external checks](https://math.mit.edu/~drew/erh/) alongside it. A placeholder in a challenge file represents the goal to be checked. It is important to inspect what supplies its proof.
- **A different L-function.** OpenAI’s [19 December elliptic curve paper](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf) gives the line (m + 1)/2 for the completed m-th symmetric power in its normalization. The input coefficients have changed. A bound for them needs a separate argument before it applies to the ordinary prime count. The [BSD verification record](https://math.mit.edu/~drew/openai-bsd/) identifies the elliptic curve target extracted for checking.
- **Poles and zeros.** The additional regularized Artin theorem in the readable edition and the [OpenAI Hecke and Artin scope](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/384.md) use different conditions. In particular, saying that any poles in the strip must lie on a line is weaker than asserting holomorphy throughout the strip. I do not identify the two statements.
- **A signed prime sum.** Write c(n,t) = max(0, 1/max(n,t) − 1/(2n)). For a power t of a prime, its weight in the difference of windows is K(p,t) = [2c(x,t) + c(y,t)]/3 − c(p,t). At p = 4 the weights for 4 and 8 are −11/360 and +11/360. This example tests the weights without assuming p is a peak. The 9,875 exact coefficient checks in [016](https://doi.org/10.5281/zenodo.25552641) passed again. An upper estimate applied indiscriminately to contributions of opposite signs can reverse the desired inequality.

## What was checked locally?

The four files for each of [016](https://doi.org/10.5281/zenodo.25552641) and [01A](https://doi.org/10.5281/zenodo.25552379) matched the GitHub tree and the Zenodo file checksums. Both GitHub ZIP downloads matched the saved archives. The interval checker passed on all 38,001 stored rows. The sieve for 01A was not repeated. The original seven failures of the additional E test, at 5, 7, 13, 17, 19, 73 and 83, are preserved.

For Study 039 the saved audit of [Pairs.lean](Pairs.lean) reported 40 target statements matched against separate specifications, 135 declarations replayed including auxiliary declarations, and only propext, Classical.choice and Quot.sound. The source digest matched the successful receipt. The recorded environment uses Lean 4.37.0-rc2 and Mathlib revision af23947b0a3c07748b3eb00e6bd76d4069b14a6e. This review inspected the saved record and the statements. It did not run a fresh kernel replay. The real-valued definitions have no numerical rounding term. The implications on page 5 concern those definitions. Page 4 is a written derivation. Page 6 is an empirical result.

The 79,611 output rows of the earlier search through two billion matched the beginning of the four-billion file byte for byte. The extension added 24,581 rows. The full CSV used here has SHA-256 050233e11500f452e40f3f15eac6852c7f7e16a6b5690c1ec4fbe69eefd9ff8d. This fingerprint identifies the historical run. A fresh build may differ in the last digits. The figure of 104,192 counts detected peaks including 13 and 17. No independent certification of completeness is claimed for this new scan.

[Ledger.csv](Ledger.csv) retains all twelve comparison IDs and adds five entries. Source keys refer to pages 8–9. For entries O1 and O2, use the stated line ranges in the same OpenAI source as the O2 link. The archived versions of 016, 01A, Note 01, Note 07 and Guide 1.1 remain unchanged.

James Ward proposed the comparison. OpenAI Codex assisted with the search, source checks, calculations and writing.
