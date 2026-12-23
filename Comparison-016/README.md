# Three comparisons on the Riemann hypothesis

James Ward · Research note 016 · 23 December 2026  
[ORCID](https://orcid.org/0009-0005-2476-7489)

Read the PDF for the paginated argument. Manuscript.md is the editable text. Comparison ledger.csv records 12 comparisons and their source locations. Pages 11–12 summarize the ledger. Page 13 links to the sources.

## Checking the claims

- For the signed weights on page 10, run `python3 -IB check_weights.py` with Python 3.11 or later and compare the output with checks.txt. The script checks 9,875 exact rational examples. It does not enumerate peaks.
- For page 4 and ledger entry W3, download the evidence ZIP from [Numerical addendum 01A](https://doi.org/10.5281/zenodo.25552379). Extract it, enter the evidence directory and run `python3 -IB check.py`. This checks the stored intervals. Follow its README to repeat the search. Bounds.md gives the argument for completeness and the numerical error estimates.
- To check file integrity on Linux, run `sha256sum -c SHA256SUMS` in this directory.

The evidence covers 38,001 peaks from 3 through 600 million, including nine below 100. The eventual inequality remains open. This comparison does not independently certify the external manuscripts. OpenAI Codex assisted with drafting and computation.

## Edition 016

[Read the paper](Ward-Comparison-016.pdf) · [Download the paper, source, ledger and checks](Ward-Comparison-016.zip)

© 2026 James Ward. Edition 016 is licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). Cited works retain their own terms. SHA256SUMS here covers the public downloads. The manifest inside the ZIP covers the extracted files.
