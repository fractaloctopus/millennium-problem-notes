# Seven mathematical notes · Edition 03

**James Ward** · [ORCID](https://orcid.org/0009-0005-2476-7489) · [GitHub](https://github.com/fractaloctopus) · [LinkedIn](https://www.linkedin.com/in/james-ward-3869252b0/) · [X @1fractaloctopus](https://x.com/1fractaloctopus)

[Edition 03](https://doi.org/10.5281/zenodo.25586264) · [Reader’s guide 1.2](https://doi.org/10.5281/zenodo.25586265) · [What changes when I move the reference?](https://doi.org/10.5281/zenodo.25586277) · [Comparison 017](https://doi.org/10.5281/zenodo.25582426)

At 17 I had enough in the history to clear the target. I then added the later primes and went below it. At 27,466,501 I needed the later primes to make up the difference. What could I have known before I added them?

![Study 044. The later primes take the score below the target at 17 and above it at 27,466,501.](Study-044-figure.png)

## Where to start

* [Read the seven papers](Ward-Mathematical-Notes-03.pdf) or [choose a single paper](Companion/Papers/). For the two cases in the figure, turn to page 11 of the collection.
* [Try one calculation in each paper](Ward-Readers-Guide-1.2.pdf). The [connections table](Guide/Connections.csv) and [Lean statement index](Guide/Lean%20statements.csv) use paths from this folder.
* [What changes when I move the reference?](Ward-Moving-References-1.0.pdf) Start with the same fourteen integers. Change where the history begins, then change the weights. Which change reversed the sign?
* [Read the verification sheet](Ward-Verification-03.pdf), [repeat the examples](Companion/Review/Methods.md) or [go straight to the supporting studies](Companion/Studies/README.md). The [original eight Lean sources](Companion/Lean/) have a separate record of what was checked.

## What you can repeat

In an unpacked copy, run `sha256sum -c SHA256SUMS` here. With Python 3.11 or later, change to `Companion/Review` and run `python3 -IB history.py`. Compare the output with `history.txt`. The Study 044 count should give 5,690 shortfalls in 104,190 peaks above 17. Study 045 gives 8,002 in 132,772. The second set includes the first. Counting both would count the same peaks twice.

For the delayed reversals run `python3 -IB references.py`. See [Methods](Companion/Review/Methods.md) for all seven programs. The supplied tables allow a reader to check the arithmetic without repeating a search through billions of integers. The separate source files let a reader examine the search itself.

Six papers address restricted questions about open problems. The Poincaré companion starts from a solved problem. Neither the sample nor the conditional arguments establish a solution to any of the open problems.

## Credit and reuse

I used the **Factor ForWard architecture** and the **WardXI engine** to trace a question about what a measurement keeps across prime sums, running averages and fluid motion. The comparison suggested what to measure next. Each field needs its own argument. OpenAI ChatGPT and Codex assisted with derivations, programming, checks, drafting, figures and typesetting.

© 2026 James Ward. [CC BY 4.0](Companion/Licenses/CONTENT.md) covers the papers, figures, documentation and data. The [MIT License](Companion/Licenses/MIT.txt) covers the original code and build configuration. Third-party sources retain their own terms.

