# Unbounded minimum transfer length under section-wise conservation
James Ward · Mathematical note · 1.0 · 31 December 2026 UTC · [DOI 10.5281/zenodo.25819530](https://doi.org/10.5281/zenodo.25819530)

[Read the paper](Ward-Unbounded-Transfers-1.0.pdf) · [Download the verification files](Ward-Transfer-Evidence-1.0.zip) · [SHA-256 checksums](SHA256SUMS)

Check the section being changed. If conservation is imposed on the entire word instead, the three-block example admits a two-block change. The result concerns a supplied partition. No claim is made about the frequency of long transfers or a restriction to globally minimal starting partitions.

## Formal verification
Use Lean 4.37.0-rc2 with Std, without Mathlib. From the extracted verification directory, run the following commands with that toolchain.

    lean -j1 Unbounded.lean
    lean -j1 Scope.lean

Look for LongChain.every_length in Unbounded.lean for the complete quantified statement. Chronology.transferAt defines the permitted move. LongChain.possibleAt quantifies over every contiguous section and shift. LongChain.four_merge checks the merger discussed on page 4. Scope.scope_test checks the alternative conservation rule. The earlier file conversion definitions in Unbounded.lean are retained for consistency and require no external files.

The local Lean kernel replay checked 481 declarations in Unbounded.lean and 57 in Scope.lean. The two files contain overlapping definitions. The transitive axiom checks found only propext, Classical.choice and Quot.sound. The local signature templates were derived from the sources. They check consistency, not independent interpretation of the mathematics.

## Numerical cross-check
Use Python 3.14 with the standard library and assertions enabled. From a copy of this directory run

    python3 exhaust.py
    python3 control.py

The first script regenerates checks.csv and search.csv. The second prints the cases in scope-results.txt. The helper truth.py calculates the summary by comparing all distinct ordered pairs and checks recuttings. The tested column counts all replacement placements across all sections, including unchanged cuts which fail the required change test. Each row in checks.csv has one successful placement. The merged column refers to merging the first two B blocks where present. The eight rows in search.csv use a separate search rather than exhaustive enumeration. These finite tests illustrate the result and do not enter the proof.

Verify SHA256SUMS before rerunning scripts with sha256sum -c SHA256SUMS.

## Related work by James Ward

[The Kelsey Effect](https://doi.org/10.5281/zenodo.25600295) asks how totals can conceal changes in individual contributions. [Moving References 1.1](https://doi.org/10.5281/zenodo.25587172) asks what changes when the reference moves. [Comparison 017 R04](https://doi.org/10.5281/zenodo.25602332) and [Edition 03](https://doi.org/10.5281/zenodo.25586264) give the earlier context. The proof here needs no prime data and makes no claim about the Millennium Problems.

## Attribution

[James Ward](https://orcid.org/0009-0005-2476-7489) · [GitHub](https://github.com/fractaloctopus) · [LinkedIn](https://www.linkedin.com/in/james-ward-3869252b0/) · [X](https://x.com/1fractaloctopus)

Factor ForWard and the WardXI engine informed the research. OpenAI Codex assisted with drafting, code, formal proofs and computational checks. [CC BY 4.0](CONTENT.md) covers the paper, explanatory material and data. Original code uses [MIT](MIT.txt).
