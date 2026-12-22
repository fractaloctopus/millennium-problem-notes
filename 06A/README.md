# Can Three Primes Reveal Infinity?

**What elliptic curves can teach AI about when to stop**  
James Ward · Note 06A · Version 1.0 · 21 December 2026 · Preprint open for review

[Read the 12-page PDF](Ward-06A-Readers-Edition-Revised.pdf) · [Download the replication ZIP](Ward-06A-Replication-v1.0.zip?raw=true) · [Browse the code and data](Ward-06A-Replication/) · [Check file hashes](SHA256SUMS) · [Zenodo · Note 06A · 10.5281/zenodo.25483211](https://doi.org/10.5281/zenodo.25483211)

At the tramway where James Ward worked, a controller kept tripping under load. Changing the settings might have stopped the trips. Would it have fixed the fault? After about a month of coordinating with specialists, the team traced the problem to faulty connections in a remote power feeder box.

That experience shaped a question for AI systems that can call tools. **When could one more test change the decision?**

## Try the puzzle

Someone chooses an equation from a known list of 112 elliptic curves. You want to know whether it has infinitely many rational points. The first three counts, taken at primes 5, 7 and 11, come back as **8, 8 and 12**. Three equations still fit.

| Equation | Count at 17 | Rational points |
| --- | ---: | --- |
| y² = x³ − x | 16 | Finitely many |
| y² = x³ + 4x | 16 | Finitely many |
| y² = x³ − 6x | 10 | Infinitely many |

If the fourth count is 16, two equations still fit. **You can stop.** Both give the same answer to the question you asked.

With Python 3.10 or later, run these commands from the folder containing `decide.py` in the extracted ZIP or [unpacked copy](Ward-06A-Replication/). The scripts run offline using only the Python standard library.

```sh
python3 -I -B decide.py good 8 8 12
python3 -I -B decide.py good 8 8 12 16
python3 -I -B decide.py good 8 8 12 10
```

The expected replies are `query 17`, `zero` and `positive`. The last two refer to rank. [Rebuild the complete results](Ward-06A-Replication/README.md) or [inspect the mathematical sources](Ward-06A-Replication/Sources.md).

## What the experiment establishes

The first three counts settle 107 of 112 cases in the first list. Five require one more observation at 17. In a second list, 116 of 118 cases are settled immediately and two require a count at 13. The lists overlap in 76 equations, giving 154 distinct coefficient pairs.

The rule depends on knowing which list contains the equation. A case outside the list can produce familiar readings and a different answer. The experiment makes no claim to solve the general Birch and Swinnerton-Dyer conjecture or to measure the performance of a trained AI system.

## Help test the idea

What should an AI agent do when every explanation on its list agrees, but the real fault might be missing? [Open an issue](https://github.com/fractaloctopus/millennium-problem-notes/issues/new) with a diagnostic example, a proposed evaluation or a reproducibility report. Please include “06A” in the title and, for a calculation, the command, expected result and actual result.

## Origin and credit

This supplements [Note 06](../Companion/Papers/06-birch-swinnerton-dyer.pdf) in [Edition 02](https://doi.org/10.5281/zenodo.25296853). Pages 5–6 document Ward’s tramway experience and his earlier questions about primes, signals and decision-making. ChatGPT proposed the elliptic curve comparison, developed the bounded test, wrote and ran the calculations and checks, and drafted the paper and guide. Both implementations used the same assistant. Independent mathematical review remains open.

[Licenses and attribution](Ward-06A-Replication/README.md#rights-and-attribution) cover the paper and original results under CC BY 4.0, Python scripts under MIT and the adapted Cremona comparison table under Artistic License 2.0.
