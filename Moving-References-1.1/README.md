# What changes when I move the reference?

**Working paper 1.1 · [DOI 10.5281/zenodo.25587172](https://doi.org/10.5281/zenodo.25587172) · 24 December 2026 UTC**

<img src="Companion/Source/FractalOctopus.png" height="48" alt=""> &nbsp; **James Ward** · [ORCID](https://orcid.org/0009-0005-2476-7489) · [GitHub](https://github.com/fractaloctopus) · [LinkedIn](https://www.linkedin.com/in/james-ward-3869252b0/) · [X @1fractaloctopus](https://x.com/1fractaloctopus)

[Full paper](Ward-Moving-References-1.1.pdf) · [New argument, pp. 13–21](Interval-proof-13-21.pdf) · [Editable text](Moving-references.md) · [Published version 1.0](https://doi.org/10.5281/zenodo.25586277)

I would start at 115. I got a reversal at 127, lost it at 130 and got it back at 131. Then I asked what would happen if I moved the first arrival instead. At 130, did I still have the prime at 127 in the sum?

Figure 4 puts both calculations on the same page. The interval statement concerns the row in which I remove each proposal before trying the next. It makes no prediction about where a prime occurs.

[Revision history](Changes.md) · [Verification evidence](Companion/Studies/Moving/022/Checks/README.md)

If the two rows are hard to follow, the [one-page explanation](Visual-guide.pdf) keeps the start at 115. You can also [move the endpoint](Explore.html) and see which row changes. The example reads the saved data offline.

## What changed in version 1.1

| Pages | Question | Evidence |
|---|---|---|
| 1–9 | What changes when I restart the average or its weights? | [Direct checks of the readings](Companion/Review/references.py) |
| 10–12 | Where did the earlier cutoff argument leave a gap? | [020](Companion/Studies/Moving/020/) and [021](Companion/Studies/Moving/021/) |
| 13–14 | Which step did I carry forward? | [The two calculations from 115](Companion/Studies/Moving/022/at115.csv) |
| 15 | How soon can I exclude a later return? | [Direct prefixes](Companion/Studies/Moving/022/numerical/prefix.csv) and [interval endpoints](Companion/Studies/Moving/022/study.csv) |
| 16–20 | Why is there no gap for the larger starts? | [The derivation in 022](Companion/Studies/Moving/022/Proof-pages.md) and [the final two Lean declarations](Companion/Studies/Moving/Lean/Interval.lean) |
| 21 | Which parts need checking outside Lean? | [Verification instructions](Companion/Studies/Moving/022/README.md) |
| 22–25 | What did I measure at a peak or a moving boundary? | [Studies 040–045](Companion/Studies/Peaks/) and [the fluid comparison](Companion/Studies/Moving/Study-notes.md) |
| 26 | Where are the earlier calculations? | [Calculation files](Companion/Review/) and [study index](Companion/Studies/README.md) |

Sections 8j–8y and Figures 4–6 are new. The two later prime figures are now Figures 7 and 8. The section numbers for the prime and fluid examples are unchanged. The footer identifies this version and links to the earlier papers. [All versions](https://doi.org/10.5281/zenodo.25586276) share a single record family.

## Reproduce the calculations

Extract the ZIP before running anything. In the directory containing this file, use Python 3.11 or later. The short check needs only the standard library.

```sh
sha256sum -c SHA256SUMS
python3 -IB verify.py
```

The first command checks the files against the included manifest. The second computes the sign example directly from the running averages, checks the indexing of both interval tables, verifies the Lean module digests and reconstructs the saved 022 statement report. Compare with [verification-output.txt](verification-output.txt). It reads the full tables and checks a selection of starts directly.

For the 48,513,242 proposals and the separate interval search, use [the detailed instructions](Companion/Studies/Moving/022/README.md). The two calculations share their logarithm bounds. The [additional verification](Companion/Studies/Moving/022/Checks/README.md) uses different logarithms, separate checks of the signs and endpoints, and fresh kernel replay for the twelve modules from 022. The finite calculations and external estimate are outside Lean.

## Page files

The PDF and its proof extract retain the paper’s original pagination. The two additional diagrams on pp. 14 and 16 show how the index advances and which argument covers each range. To reproduce the paper use Python with ReportLab, point WARD_FONTS at a licensed installation of Constantia, Segoe UI and Cambria, and run `python3 -B Companion/Source/typeset.py` from this folder in a working copy. The PDF is included so reading and checking the numbers do not require those fonts.

## Credit and terms

I used the Factor ForWard architecture and the WardXI engine to see where the question about a changing reference came up in other fields. Each calculation needs its own argument. OpenAI ChatGPT and Codex assisted with derivations, verification, code, writing, figures and typesetting.

[Edition 03](https://doi.org/10.5281/zenodo.25586264) · [Reader’s guide 1.2](https://doi.org/10.5281/zenodo.25586265) · [Comparison 017](https://doi.org/10.5281/zenodo.25582426)

© 2026 James Ward. The [content terms](Companion/Licenses/CONTENT.md) and [MIT License](Companion/Licenses/MIT.txt) follow the previous release. The same materials are available in the [GitHub repository](https://github.com/fractaloctopus/millennium-problem-notes/tree/main/Moving-References-1.1).

