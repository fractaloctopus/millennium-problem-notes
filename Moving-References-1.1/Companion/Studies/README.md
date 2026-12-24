# How to check the supporting studies

**James Ward** · [ORCID](https://orcid.org/0009-0005-2476-7489) · [GitHub](https://github.com/fractaloctopus) · [LinkedIn](https://www.linkedin.com/in/james-ward-3869252b0/) · [X @1fractaloctopus](https://x.com/1fractaloctopus)

[Edition 03](https://doi.org/10.5281/zenodo.25586264) · [Reader’s guide 1.2](https://doi.org/10.5281/zenodo.25586265) · [What changes when I move the reference?](https://doi.org/10.5281/zenodo.25586277) · [Comparison 017](https://doi.org/10.5281/zenodo.25582426)

The study numbers belong to two series. For example, revision 017 in Moving concerns a change in the weights. The published Comparison 017 concerns different tests for the Riemann hypothesis. The paper on moving references draws on both series.

Start with [the short checks](../Review/Methods.md) for the published tables. For longer runs, use a working copy of the whole folder. Some programs replace output files. Run each command in the numbered directory indicated. Use Python 3.11 or later with assertions enabled, NumPy for the direct sieve checks and GNU C++ with support for long double and 128-bit integers. The full peak searches are much larger than the examples. Compare floating-point results to the precision reported in the paper.

For the interval result added in 1.1, start with [revision 022](Moving/022/README.md). The text in the earlier 021 study preserves what was known at that point. The new proof is in [the six later pages](Moving/022/Proof-pages.md).

## Prime peaks

| Study | What to look for |
|---|---|
| [040](Peaks/040/Note.md) | Recover the signed history and check the direction of the correction. |
| [041](Peaks/041/Note.md) | Compare the lower estimate with the amount of history available. |
| [042](Peaks/042/Note.md) | Vary the timing and check the nine tight cases. |
| [043](Peaks/043/Note.md) | Retain the endpoint slopes. Six estimates fall short. |
| [044](Peaks/044/Note.md) | Separate the measured history and the amount still needed. |
| [045](Peaks/045/Note.md) | Compare the two windows and test the recorded predictions beyond four billion. |

The notes for 040–043 contain the mathematical sections. Each study has its own Pairs.lean file and a verification.json extract with target statements, source digest, replay count and recorded axioms. The original date and draft label in each Lean file are retained so its digest can be checked. Successive files share declarations. Read or elaborate them separately. For each file, use a separate Lean 4.37.0-rc2 project with the Mathlib revision in [lakefile.toml](../lakefile.toml). With dependencies available, use `lake env lean Pairs.lean`. To inspect a dependency, append `#print axioms` followed by the qualified declaration name in a copy.

1. The two shared numerical inputs are in Peaks/043. Run `python3 prime.py` there. Copy both CSV files into 041 and 042 to run their respective nine.py checks and the 042 prime.py calculation. Use replay.csv in 040 for independent.py. To reconstruct replay.csv from the list of indices, compile replay.cpp in 040 with `g++ -O3 -std=c++20 replay.cpp -o replay` and run `tail -n +2 ../043/compensated.csv | cut -d, -f1 | ./replay > replay.csv`.
2. In 044 copy in compensated.csv from 043. Compile joint.cpp in the same way and run `./joint > joint.csv`. For a shorter check, use [peaks044.csv](../Review/data/peaks044.csv) as joint.csv. Run `python3 check.py` to generate outcomes.csv and then `python3 joint.py`. Compare with [direct044.csv](../Review/data/direct044.csv).
3. In 045 use the same joint.csv as prior.csv. The hypotheses and original scan source digest are in plan.txt. Compile scan.cpp and windows.cpp as above, naming the binaries scan and windows. Run `./scan > scan.csv` followed by `./windows > windows.csv`, then `python3 analyze.py` and `python3 compare.py`. The supplied extract is [extension045.csv](../Review/data/extension045.csv). Read the column definitions in [Methods](../Review/Methods.md).

## Running averages and the fluid comparison

[Where does the vorticity grow?](Moving/Study-notes.md) collects the working record through revision 021. Its numbered headings preserve the study’s original page references. Pages 18–20 concern the forced flow, 21–25 develop the moving history and boundary, and 27–44 follow the calculations to the cutoff. The later observations qualify the earlier ones. In particular, the first prime need not mark the first reversal.

* In 016 run windows.py. In 017 run compare.py and crosscheck.py. In 018 run forecast.py before check_events.py. Start the programs with `python3 -B` in their own directories. The relative paths in the scripts now use the numbered folders in this release.
* In 019 run inputs.py. Compile scan.cpp and grid.cpp separately, using `g++ -O2 -fsanitize=signed-integer-overflow -fno-sanitize-recover=all scan.cpp -o scan` and the equivalent command for grid. Run `./scan < input.txt` and `cat input.txt log.txt | ./grid`. Compare with scan.txt, grid.txt, starts.csv and grid.csv in the original copy. Compile recount.cpp with `g++ -O2 recount.cpp -o recount` and compare `./recount > recount.csv` with starts.csv. Run independent.py for the 17 delayed starts, then misses.py, certify.py, advance.py and ahead.py for the subsidiary comparisons.
* In 020 run bounds.py for the first 2,000 starts. For individual examples try `python3 calculate.py 14 1628 99937`. Compile direct.cpp and large.cpp separately with `g++ -O3` and capture the output of each. Compare the first and last eligible lengths and counts with [lengths020.csv](../Review/data/lengths020.csv).
* In 021 run `python3 -IB exit.py --study > exits.csv` and compare with [exits021.csv](../Review/data/exits021.csv). The 2,002 rows are examples. Read the conditions on the permanent exit separately.

The [module index](Moving/Lean/modules.csv) lists the 62 local Lean sources by revision and SHA-256. The verification.txt files under 011–022 record the earlier checks. The moving studies used Lean 4.34.0-rc2, Mathlib at `85e3a25e006c35636f0e53b0e9296caca2685bc0` and [OpenAI’s NavierStokesAndEuler at the recorded revision](https://github.com/openai/NavierStokesAndEuler/tree/f9e8bc5b38b6e212696e8a30e3e91517af887bbd). Keep this environment separate from the peak studies. The original fluid comparison used 535 upstream modules. The interval result by itself has a smaller set of imports. See [the interval instructions](Moving/022/README.md) for those dependencies. For the reduced imports in two upstream modules see [import-changes.json](Moving/import-changes.json). Put the local modules at a Lean source root, make the compatible upstream libraries available and build the imports before their dependants. Use the statements and axiom lists in each report as comparison points. The dependencies are external.

These are records of earlier checks. Preparing this review draft did not include a new kernel replay. A declaration count includes helpers and can overlap earlier studies. A Lean check of an implication leaves its hypotheses to be justified. It does not verify the numerical sieve, the upstream construction as a whole or the interpretation of a physical model.

I used the Factor ForWard architecture and the WardXI engine to connect the questions. OpenAI ChatGPT and Codex assisted with the mathematics, code, checks and writing. See [rights and attribution](../Licenses/CONTENT.md).

