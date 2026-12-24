# How to reproduce the earlier figures

Run the following programs in this directory with Python 3.11 or later and assertions enabled. Each uses the standard library. Compare the results with the adjacent text file. Small last-place differences across systems can occur in the floating-point calculations.

| Command | Saved report | What it checks |
|---|---|---|
| `python3 -IB references.py` | [references.txt](references.txt) | Direct moving averages, the 114–127 comparison and the 17 delayed starts |
| `python3 -IB window_counts.py` | [window_counts.txt](window_counts.txt) | Two original search ranges, joint signs and the short estimate |
| `python3 -IB arrivals.py` | [arrivals.txt](arrivals.txt) | Changes to the denominators and two ranges of hypothetical lengths |
| `python3 -IB history.py` | [history.txt](history.txt) | Overlapping peak tables, small checks and the interval summaries from 020 and 021 |

[Revision 022](../Studies/Moving/022/README.md) gives the two larger runs, the tests for the new figures and the proof sources. The [root check](../../verify.py) recalculates Figure 4 and checks the inputs for Figure 5. Figure 6 summarizes the three cases of the proof.

## What the earlier data contain

Study 044 provides peaks044.csv and direct044.csv. The first contains both signed pieces, the slope correction, remaining requirement and score. The second contains a smaller scan with a conditional lower estimate. The check in history.py uses prime weights directly for 13, 17, 19, 43 and 503. Study 045 contributes extension045.csv with both complete window scores formed from the respective earlier and later parts. This file combines selected columns of two saved tables with matching peak indices. The additional rows beyond four billion are a separate extension. These data suffice for checking the plots and counts. They cannot establish completeness of the peak search.

For the graph of the delayed start, trace14088.csv contains both sums at every endpoint from 14,088 through 14,153, multiplied by 10¹⁴. The values come from windows(14088,14153) in references.py. The summaries in lengths020.csv cover the first 2,000 starts and two larger examples. The exit positions come from exits021.csv. A zero count denotes an empty set. See the [supporting studies](../Studies/README.md) for scope and reproduction instructions.

In the published comparison F is the prime-peak score. M is measured history, G the signed contribution from later arrivals and the remaining requirement is 0.0233 minus M. The column future is G. The symbol U in the 044 note has that meaning. In the interval proof U is a scaled magnitude of a restarted step.

## Drawing the paper

The PDF was built with ReportLab and installed copies of Constantia, Segoe UI and Cambria Math. Set WARD_FONTS to the directory containing the original font files. From a working copy of the root, run `python3 -B Companion/Source/typeset.py`. It replaces the full PDF in that copy. [Moving-references.md](../../Moving-references.md) uses typesetting marks for the displayed mathematics, tables, page breaks and figures. The three additional vector figures are drawn by [figures_11.py](../Source/figures_11.py). Earlier figures use [study_figures.py](../Source/study_figures.py) and [plates.py](../Source/plates.py). The numerical checks run without these font and layout dependencies.
