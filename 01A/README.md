# Prime peaks through 600 million

James Ward · Factor ForWard architecture · WardXI · 23 December 2026 · v1.0  
[ORCID](https://orcid.org/0009-0005-2476-7489) · Numerical addendum 01A to [Millennium Note 01](https://github.com/fractaloctopus/millennium-problem-notes/blob/0661be5d7b1b2783e37e6b899e7bfe10ba4b85a2/Companion/Source/01-riemann.md)

Two implementations found the same 38,001 weak local maxima from 3 through 600,000,000. Of these, 37,992 are in the range starting at 100. Every lower bound for L exceeded −1/16. The unique minimum was at p = 595,870,147, with L approximately −0.042188810906. The threshold was selected after inspecting initial data and retained for the extension. This finite calculation neither establishes a general inequality nor proves the Riemann hypothesis.

A peak is a local maximum of a smoothed prime-counting error. For θ(j), sum log r over primes r ≤ j. For ψ(j), count log r once per prime power rᵏ ≤ j, including k = 1. With natural logarithms, use

~~~
V_A(n) = Σ_{n≤j<2n} (A(j)−j)/(j(j+1)) + 1/(16n²).
V_θ(p−1) ≤ V_θ(p) ≥ V_θ(p+1).
L(p) = √p [(2V_ψ(⌈5p/4⌉) + V_ψ(⌈3p/2⌉))/3 − V_ψ(p)].
~~~

## Checking the evidence

Extract Ward-Prime-Peaks-600M.zip and enter the evidence directory. Bounds.md derives the enumeration and error estimates. Use Python 3.11 or later on Linux. The quick check compares the saved tables, including every interval half-width, intersection and minimum.

~~~sh
sha256sum -c SHA256SUMS
python3 -IB check.py
~~~

The independent.csv table lists integer slopes and radii at scale 10²², score intervals and margins above −1/16. The comparison.csv table includes the new calculation and three earlier sets of bounds (direct interval arithmetic, stored jump table and integer replay). Only the new search is supplied as executable source. To regenerate it in an empty work directory, use GCC with signed 128-bit integer support and the Python standard library.

~~~sh
mkdir work
python3 -IB new/constants.py > work/constants.txt
g++ -std=c++17 -Wall -Wextra -Werror -O3 -ftrapv new/segments.cpp -o work/segments
work/segments 600000000 < work/constants.txt > work/segments.txt
echo 'ff1e21b623a4430cc7881096115976161c2234f660c686bc76048b4cc6eb6eaf  work/segments.txt' | sha256sum -c -
python3 -IB new/score.py work/segments.txt > work/independent.csv
python3 -IB new/controls.py work/constants.txt work > work/controls.txt
cmp work/independent.csv out/independent.csv
cmp work/controls.txt out/controls.txt
~~~

A successful cmp prints nothing. The raw stream is regenerated locally. The two implementations shared a machine and authoring assistant. James Ward posed the questions. OpenAI Codex assisted with implementation, computation and writing. Independent human review remains pending.

© 2026 James Ward. The paper, code, documentation and data are licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).
