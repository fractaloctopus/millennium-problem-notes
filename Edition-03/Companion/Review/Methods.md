# How to test the evidence

James Ward proposed the questions about signed differences, scale and what observations can distinguish. The project calls its engine WardXI and its architecture Factor ForWard. OpenAI’s ChatGPT and Codex assisted with exploration, derivations, code, computational checks, drafting, figures and typesetting. The calculation scripts read the supplied data without calling that engine or a language model.

## Riemann Hypothesis • pp. 2–14

The prime comparison reads 14,878 stored peak intervals. For each, the direct and delta columns use integer numerators over 3 × 10²⁸. The former bound the restored margin and the latter its difference from the prime-only margin. The script uses an integer square root to enclose the scaled quantities and recomputes the small cases through 100 separately. There are seven early exceptions to the two-sided threshold check. The threshold followed inspection of the data. The records cannot certify completeness of a search through 100 million or an inequality at every later peak. The trigonometric comparison evaluates saved polynomials on 2,048 angles, including harmonic 15 as a composite control. This evaluates a fitted model. It does not independently evaluate xi.

## Navier–Stokes • pp. 15–18

For amplitudes of magnitude 12, the script samples derivatives on a periodic 16 by 16 grid. It recovers energy 90, enstrophy 108, loss 288 and stretching of ±432. The initial rates are 144 and −720. The two-coordinate spatial dependence is essential. The related NS056 Lean example is a different field with different normalization.

## P versus NP • pp. 19–21

The 100 pairs of saved trees are evaluated against the clauses for each of 4,096 assignments. Nodes 0 and 1 reject or accept. Other nodes encode a variable, a false branch and a true branch. The checker records savings and regressions including case 030. Stored optima, planning costs and timings are inputs. The test does not re-optimize the trees.

## Hodge • pp. 22–23

The calculation pairs the supplied coefficient arrays using the wedge product and verifies the determinant −743,424,000,000. It does not construct cycles from arbitrary cohomology classes. The worked example is related to the author’s note on two Weil classes.

## Yang–Mills • pp. 24–26

The finite computation compares parity orbits and projections of four binary links. It also evaluates the bounds for three chosen grid sizes. The Hilbert space argument requires its own review. There is no four-dimensional continuum construction.

## Birch and Swinnerton-Dyer • pp. 27–29

Enumeration checks the five prime samples. Exact doubling checks the first denominator changes. The infinite statement requires the argument in the paper. The local comparison does not calculate an analytic rank.

## Poincaré • pp. 30–31

The program checks only the trigonometric endpoint signs. The double cover and lifting argument require topology. The established solution is credited to Grigori Perelman.

## Verification history

The guide lists earlier checks only where their scope was identified. The first prime-peak check failed, and the repaired source passed that local run. The first decision-tree source also had errors. Its corrected version was tested in the web editor. Only the selected revisions are supplied here. Historical observations and specialist review are different kinds of evidence. SHA-256 binds bytes, without establishing authorship, accuracy or priority.


## Edition 03 and moving references

Use Python 3.11 or later. In this directory run each script with python3 -IB followed by its filename. Assertions must be enabled. Compare each output to the named text file. Small last-place differences in floating point calculations can occur across machines.

| Program | Output | What to inspect |
|---|---|---|
| checks.py | run01.txt | The seven original examples and stored data |
| edition_checks.py | run02.txt | Slope jumps, the price of planning, finite lattice bounds |
| edition03.py | run03.txt | Four selected peaks and three bounded curves |
| window_counts.py | window_counts.txt | Both 018 ranges, the joint sign test and the short estimate |
| references.py | references.txt | Means rebuilt from the sequence, the 114–127 example and all 17 delayed paths |
| history.py | history.txt | History split, two overlapping prime scans and the 020 interval summaries |
| arrivals.py | arrivals.txt | Twelve denominator comparisons and hypothetical lengths at two starts |

The first three programs do not repeat the four-billion scan, produce a new rank certificate or check the fluid construction. The running-average scripts use decimal arithmetic. Counts for the extended study were reaggregated from the original saved reports. See the Studies folder for related calculations and Lean sources. The numerical examples in this package can be rerun independently. Refer to the separate paper and the verification sheet for details.

To build the PDFs from the typesetting sources, run python3 -B Companion/Source/typeset.py from the release root with Companion, Guide and Moving-references.md. Use ReportLab 5.1.3 with access to Constantia, Segoe UI and Cambria Math. Set WARD_FONTS to the installed font directory if needed. Figures are drawn with plates.py. The Markdown files include local layout instructions for displayed equations, captions, figures and page breaks. The compilation replaces the PDFs in that copy.


## New figure inputs

Study 044 provides peaks044.csv and direct044.csv. The former contains both signed pieces, the slope correction, remaining requirement and score. The latter is the smaller scan with a conditional lower estimate. The history check uses prime weights directly for 13, 17, 19, 43 and 503. Study 045 contributes extension045.csv with both complete window scores formed from the respective earlier and later parts. This file combines selected columns of two saved tables with matching peak indices. The additional rows beyond four billion are a separate extension. These data are sufficient to recalculate the counts and graphs, not to certify peak selection.

For the graph of the delayed start, trace14088.csv contains both sums at every endpoint from 14,088 through 14,153, multiplied by 10^14. It is generated by windows(14088,14153) in references.py. The exit positions in exits021.csv agree with each of the 2,002 ranges. The proof of a permanent exit is conditional on the stated inequalities. The length summaries in lengths020.csv come from the 2,000 matching direct and range rows and the two larger cases. A zero count denotes an empty set. The available files support the summarized comparisons and the plots. They do not establish the tail bound independently.

In the published comparison F is the prime-peak score. In the new notation M is measured history, G is the signed contribution from later arrivals and D_need is 0.0233 minus M. The column future is G. The symbol U in the original 044 note has that meaning as well. Note 01 keeps U(i) for a different prime sum.
