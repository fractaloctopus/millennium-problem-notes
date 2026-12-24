# Checking the interval statement · Revision 022

James Ward · Moving references 1.1 · 24 December 2026 UTC

[Proof pages from the study](Proof-pages.md) · [Target statements](verification.txt) · [Declaration summaries](declarations.json) · [Module digests](../Lean/modules.csv)

[Additional verification, programs and fresh replay summaries](Checks/README.md)

## Which experiment?

For a fixed start a, copy the history through a−1 for each test. With j intervening zero weights, the proposed endpoint is n = a+j and its proposed weight is log n. The position passes when the retained sum is strictly negative and the restarted sum strictly positive. Once there is a pass followed by a failure, no later proposal can pass. The claim allows starts with no passes. It does not say that failure before the first pass precludes a pass.

## First calculation

From the directory containing this file, on Linux with Python 3.11 or later and g++ supporting signed 128-bit integers, run

```sh
(cd numerical && python3 -IB check.py)
```

The [program](numerical/check.py) builds a temporary executable from [prefix.cpp](numerical/prefix.cpp) with checks for signed overflow. It encloses the logarithms, verifies the two prime-sum bounds at every integer from 10,000 through 3,594,641 and requires byte agreement with [prefix.csv](numerical/prefix.csv). It prints the totals for the tests through the cut. See [the numerical method](numerical/README.md) and [the recorded run](prefix-output.txt). For larger integers see [Dusart, Theorem 5.2, p. 4](https://arxiv.org/pdf/1002.0442#page=4).

## Second calculation

Run from this same directory with its sibling directories 016 and 020 in place. The relative paths in this copy reflect the numbered folders.

```sh
python3 -IB study.py --study > rechecked.csv
cmp rechecked.csv study.csv
```

For selected starts try `python3 -IB study.py 14 15 115 1628 9950`. The second program uses block bounds, partial fractions and a boundary search. Both programs use the same interval construction for the logarithms. Keeping the two outputs separate makes it possible to see how far the direct calculation actually went.

* The first and last columns describing a pass are inclusive lengths. Zero in both denotes an empty set.
* For each start, compare first_length directly. Compare last_in_prefix with the smaller of last_length and checked_through. The last two columns of prefix.csv indicate a pass at the cut and use of the negative upper bound.
* The two files agree on all 10,000 overlaps. Six rows use the negative cap. Of 9,984 nonempty sets, 9,983 still pass at the cut. At start 15 the last pass is at length 19 and the cut is 22.
* [at115.csv](at115.csv) gives the two paths through 131. The short check at the root computes both from the running averages with 64-digit decimal arithmetic. It checks the hypothetical path through length 1,931. This comparison is a diagnostic. The interval signs come from the enclosure code.

## Connect the program to the mathematical statement

| Quantity in the paper | Implementation | What to compare |
|---|---|---|
| j preceding zeros, length m = j+1 | C++ loop variable j is m | The first test at length 1 represents E(0). The candidate index is a+m−1. |
| Prior sum t−k | tl and tu | Inclusive lower and upper bounds at scale 10¹⁶. The current actual weight is added only after finishing that start. |
| D and Z in §8l | old and c | Use the prior numerator t−k, subtract m and add the proposed x. Divide by 2n(n+1). At a = 1 the initial step is zero. |
| Restarted step in §8m | l, h and local | Enclose the numerator after adding m(x−1)/n, then divide by 2m(m+1). |
| Restarted and retained gains | update | Bound the four endpoint products for new step times old minus new step. Multiply by twice the appropriate weight. Sum scale is 10³². |
| S < 0 < B | opt = 1 | Require c.s < 0 and b.r > 0. Failure must also follow from an enclosure. An unresolved test triggers an assertion. |
| Advance without the proposal | opt = 0 | Carry only the zero update into the next test. |
| Six negative upper bounds | neg | At the start of the iteration use B plus an upper bound for the square of the preceding step. See §8n. |
| Both stopping conditions | stable | Check late and settled on the state before the proposed update. Compare [Suffix.lean](../Lean/Suffix.lean) and [Connected.lean](../Lean/Connected.lean). |

## Inspect the formal argument

The 62 local source files cover the longer comparison. Only 38 of them are in the import chain for [Interval.lean](../Lean/Interval.lean), including the twelve new modules. This chain imports Mathlib directly and does not need the fluid project. The 38 source files in the chain and the 38 named statements of revision 022 count different things.

For an independent check use a separate Lean 4.34.0-rc2 environment with Mathlib at `85e3a25e006c35636f0e53b0e9296caca2685bc0`. The small Lake configuration inside 022 is for this chain only. The configuration above Studies is for the peak work. The required toolchain and Mathlib are external dependencies. In a working copy prepared with those dependencies, start in 022. The following shell commands describe a fresh check.

```sh
lake update
lake exe cache get
lake env bash -eu -c '
  mkdir -p local-build
  export LEAN_PATH="$PWD/local-build:$LEAN_PATH"
  work="$PWD"
  cd ../Lean
  while IFS= read -r file
  do
    lean -j1 -o "$work/local-build/${file%.lean}.olean" "$file"
  done < "$work/import-order.txt"
  cd "$work"
  lean -j1 Inspect.lean
'
```

[Inspect.lean](Inspect.lean) requests the types and axioms of all 38 named targets. The local review built the 38 source files and ran Inspect.lean using the pinned cached dependencies. The download steps remain untested on a clean machine. Checking types and axioms in the reader’s environment is separate from the saved replay report.

| Check | Declarations to inspect |
|---|---|
| Cut and finite prefix | smallFromCut, suffixShape, permanentExit |
| Reset after zero weights | unitSandwich, scaledScore, necessaryDelay, sufficientDelay |
| First retained sign | energyGap, startBarrier |
| Early, middle and late comparisons | earlyDescent, bridgeNegative, retainedRises |
| Join and conclusion | joinEarly, fromThresholds, largeConnected, noReentry |

The saved summaries retain the 38 targets and the names, statements and axiom lists for 91 replayed declarations across the twelve modules. They include helpers. The root verification script matches these extracts to the target report and to the source digests. The accepted source digests and prior build and audit logs were checked during preparation. The report is evidence of earlier checks. Review 02 adds a fresh replay of the twelve 022 modules. The audit results in Checks/formal.json are separate from the earlier records.

The first questions for a reviewer are whether the numerical intervals enclose the quantities above, whether the two stopping tests apply at the recorded indices and whether the cited estimate supplies the required prime-sum bounds. These parts of the computer-assisted argument are outside the Lean proof.

