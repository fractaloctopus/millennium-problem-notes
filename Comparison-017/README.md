# What does RH tell me at a prime peak?

**James Ward** · Comparison 017 · 23 December 2026 UTC · [ORCID](https://orcid.org/0009-0005-2476-7489)

[Read the nine-page paper](Ward-Comparison-017.pdf) · [Read online](Paper.md) · [Claim ledger](Ledger.csv) · [Sources and limits](Scope.md) · [Four-sphere companion](Four-sphere.md)

At 17 the score I published in [addendum 01A](https://doi.org/10.5281/zenodo.25552379) passes. The new prime-only test fails. What would make the two agree at later peaks?

This follow-up to [Three comparisons on the Riemann hypothesis](https://doi.org/10.5281/zenodo.25552641) compares the formal zero statements, corrects a source reference and derives a relation between the two scores. An eventual lower bound for F above the boundary on page 4 would be enough. The argument still needs that bound.

| Search | What it measures | Scope |
| --- | --- | --- |
| [01A](https://github.com/fractaloctopus/millennium-problem-notes/tree/cd62341217fefdf1bdc8b5ffc10954856a2601f3/01A) | L includes prime powers | 38,001 peaks from 3 through 600 million. All lower endpoints above −1/16. |
| Studies 038–039 | F and the allowance relative to B | 104,192 peaks from 13 through four billion. The only observed failure was at the peak p = 17. Floating-point calculation. |

The scans agree on all 37,999 overlapping locations. This is a comparison of indices. The scores and the standards of numerical evidence differ.

## Reproduce the checks

Use a fresh directory with Python 3.11 or later. Run the following inside the folder containing this file. The first command checks the downloaded files. The second runs the exact constant and algebra tests and rebuilds the small cases directly using decimal arithmetic.

~~~sh
sha256sum -c SHA256SUMS
python3 -IB check.py
~~~

To repeat the long search on Linux with GNU C++17, build the supplied single-process scanner. The CSV is generated from source. The last two commands compare the printed results with [results.txt](results.txt), including the overlap with the **extracted** [01A archive](https://github.com/fractaloctopus/millennium-problem-notes/raw/cd62341217fefdf1bdc8b5ffc10954856a2601f3/01A/Ward-Prime-Peaks-600M.zip). Use the actual location of its independent.csv below. Omit that argument for the new search alone. The last digits may vary with floating-point implementation.

~~~sh
g++ -std=c++17 -O3 compensated.cpp -o scan
./scan > scan.csv
python3 -IB check.py scan.csv ../evidence/out/independent.csv > my-results.txt
diff -u results.txt my-results.txt
~~~

The scanner uses natural logarithms, a segmented sieve and compensated long-double sums. It tests the signs on either side of the peak before computing the scores. Its output has no certified error intervals. The paired condition was chosen using earlier data. Independent replication remains welcome.

[Pairs.lean](Pairs.lean) gives the formal definitions and theorems from Study 039. Start with actualSplit, jointIff, jointTarget and eventualBranches. The last one requires an eventual estimate on each sign branch. [Scope.md](Scope.md) records the evidence checked for this release. No external proof was rerun here.

James Ward proposed the research questions. OpenAI Codex assisted with derivation, formalization, software, calculations, checking and writing. Cited works retain their own attribution and terms.

© 2026 James Ward. Comparison 017 and its accompanying original files are licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). Cited works retain their own terms.
