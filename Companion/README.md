# Mathematical Notes on the Millennium Problems: Six Research Studies and a Poincaré Companion

James Ward • Working papers • Edition 02 • 16 December 2026

## What do matching measurements tell us?

The papers compare inputs that agree under one observation, then ask which extra measurement separates them. The prime argument is conditional. The fluid, complexity, geometric, gauge and arithmetic examples have limited scope. The final paper explains a feature of rotations in the context of a solved problem. No complete solution of an open Millennium problem is claimed.

## Start here

1. Read the seven individual PDFs in Papers. The combined PDF is a separate file. Its pages run from 1 to 19. Each individual paper starts its own page numbering.
2. Read [the Lean guide](Lean/README.md) before testing any source. It identifies the formal statements, related controls, assumptions and coverage gaps. [The source index](Lean/index.json) provides exact fingerprints. The supporting files are for review. There was no fresh Lean execution for this edition.
3. Review the [methods](Review/Methods.md). The two Python scripts use only the standard library. With Python 3.11 or later and assertions enabled, run the following from the extracted folder.

~~~sh
python3 -I -B Review/checks.py
python3 -I -B Review/edition_checks.py
~~~

Compare with Review/run01.txt and Review/run02.txt. The first script checks the supplied finite data and examples. The second tests the prime slope identity through 1,000, a query-cost threshold and three finite-grid bounds. Small differences in floating-point rounding are possible. Use SHA256SUMS from the root of the extracted folder to check file integrity.

## Editing

Source contains the manuscripts and figure and layout code. Typesetting requires Python, ReportLab, pypdf, and the Windows fonts Constantia, Segoe UI and Cambria Math. In a separate working copy, running python -B Source/typeset.py regenerates the seven PDFs and the combined collection. It replaces the generated files in that copy.

## Methods credit

James Ward proposed the questions about signed differences, scale and what observations can distinguish. The project calls its engine WardXI and its architecture Factor ForWard. OpenAI’s ChatGPT and Codex assisted with exploration, derivations, code, computational checks, drafting, figures and typesetting. The calculation scripts read the supplied data without calling that engine or a language model.

## Reuse

CC BY 4.0 applies to the papers, documentation, figures and data. The MIT License applies to the original Lean and Python code and the build configuration. Each license applies only to its specified files. Third-party works and dependencies retain their own terms. See [the rights note](Licenses/CONTENT.md).

## Related studies

The [three-point xi study](https://doi.org/10.5281/zenodo.25222960) concerns a different criterion. See also [the earlier cubic control](https://zenodo.org/records/25216962), [the finite lattice study](https://zenodo.org/records/25217100) and [a separate acceleration-budget example](https://zenodo.org/records/25111557). This collection has its own scope and does not supersede those records.
