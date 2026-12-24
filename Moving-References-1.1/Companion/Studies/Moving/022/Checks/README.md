# Rechecking the interval result

**Moving References 1.1 · 24 December 2026 UTC**

The two original programs use the same logarithm bounds. What would happen if that calculation were wrong in both? The additional checks use different arithmetic. Codex prepared and ran them during the local review. A separate implementation by the same reviewer does not establish independent peer review.

## Run the checks

Start in this directory in an extracted copy. These commands use Linux, Python 3.11 or later, and g++ with signed 128-bit integers. Leave assertions on. The commands write only to a new temporary folder.

```sh
set -eu
checks="$PWD"
work="$(mktemp -d)"
python3 -IB confirm.py
cd "$work"
python3 -IB "$checks/logcheck.py" "$checks/../numerical/prefix.csv" > report.txt
g++ -O2 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=all "$checks/independent.cpp" -o compare
./compare "$checks/../numerical/prefix.csv" < log-input.txt >> report.txt
cmp report.txt "$checks/independent.txt"
python3 -IB "$checks/ends.py" "$checks/.." > ends.txt
cmp ends.txt "$checks/ends.txt"
```

## What the programs test

- [logcheck.py](logcheck.py) uses a linear sieve and a correctly rounded decimal logarithm with outward padding. It checks the band for θ(k) at each integer from 10,000 to 3,594,641. Above that, see [Dusart, Theorem 5.2, p. 4](https://arxiv.org/pdf/1002.0442#page=4).
- [independent.cpp](independent.cpp) checks the signs through the inclusive cut in every row. The loop counts j preceding zero weights, m = j + 1 is the length and n = a + j is the endpoint. It uses the retained squared-change formula and the restarted step recurrence at scale 10^18. Only the zero updates persist. It checks the stopping hypotheses at the cut. It need not find the earliest possible cut.
- [ends.py](ends.py) sums the coefficients of the squared changes as a polynomial in the fixed earlier sum. Direct finite sums check the retained sign at each last pass and the next position. No infinite tail estimate enters this calculation. The restarted sign follows from the joint stopping conditions for 9,983 rows. At a = 15 both positions precede the cut and were tested directly.
- The [sign report](independent.txt) and [endpoint report](ends.txt) record the results. The original scan reproduced [its totals](prefix.log). Both tables matched. The [short check](../../../../../verify.py) has its own [saved output](verified.txt).

## Formal record

The [rebuild log](rebuild.log) lists 38 builds, 12 audits and one inspection. Lean 4.34.0-rc2 used the locally cached dependencies pinned in [the instructions](../README.md). The build had nonfatal linter and deprecation warnings. The twelve modules from 022 matched 38 target statements. The kernel replayed 91 declarations including helpers. The targets were derived from source. Agreement checks consistency and does not certify the translation of the paper. The older dependencies were not all separately replayed.

[confirm.py](confirm.py) compares the source digests, reported statements and transitive axioms in [the new report](formal.json) with [the earlier record](../declarations.json). [Inspect.txt](Inspect.txt) gives the types and axioms. The report contains receipt hashes and extracts. A reader can rebuild with the supplied sources. The local check did not download the dependencies into a fresh environment. Neither program proves the numerical certificates or Dusart’s estimate in Lean.
