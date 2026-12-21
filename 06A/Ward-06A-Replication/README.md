# Can Three Primes Reveal Infinity?

**James Ward · Note 06A, second supplement · Review copy · 21 December 2026**

This package accompanies *When to ask for a fourth count*, the technical paper on pages 7–12 of the reader’s edition. It contains the code and data for the two finite lists of elliptic curve equations.

## Reproduce page 12

Extract the ZIP into a fresh folder. Open a terminal in the folder that contains `verify.py`. Use Python 3.10 or later. The scripts use the standard library and run offline. The commands below were tested with Python 3.12.16. On Windows, use `py -3` in place of `python3` if needed.

```sh
python3 -I -B verify.py
python3 -I -B decide.py
python3 -I -B decide.py good 8 8 12
python3 -I -B decide.py good 8 8 12 16
```

1. The first command regenerates eight CSV files in the current folder. Keep the ZIP if you want an untouched copy. The calculation reads no table of ranks.
2. The second command checks 230 valid inputs and three unsupported requests.
3. The third prints `query 17`. The initial counts 8, 8 and 12 leave both rank classes possible.
4. The fourth prints `zero`. The last argument, 16, is the point count at 17. Try 10 in its place to get `positive`.

The lookup uses the supplied `Decision.csv` and its self-test uses `Traces.csv`. You can try it before running the longer calculation.

## What to compare

| Input list | Bound on both coefficients | Equations | Three counts suffice | Need another count | Fourth prime |
|---|---:|---:|---:|---:|---:|
| good | 6 | 112 | 107 | 5 | 17 |
| raw | 5 | 118 | 116 | 2 | 13 |

The lists share 76 equations. Their 230 entries represent 154 distinct coefficient pairs, with 62 zero-rank and 92 positive-rank labels. The observer must know which list contains the hidden equation. A curve outside the list can produce a familiar answer. The test does not establish the general Birch and Swinnerton-Dyer conjecture or calculate the value of a positive rank.

## Additional checks

```sh
python3 -I -B check-results.py
python3 -I -B recheck.py
```

- `check-results.py` compares the binary labels to the included Cremona extract, recomputes 46,080 coefficients and checks 1,477 numerical enclosures. To check the original database rows as well, append the path to a local copy of the specified ecdata revision in `Sources.md`. The three full database files are external.
- `recheck.py` verifies the files against `SHA256SUMS` and repeats the numerical review with a second implementation. Leave assertions enabled. The results should match `recheck-expected.json`. If you edit any file, run this check in a fresh copy.
- `expected-output.txt` contains the full expected console text for the other commands. The numerical checks supplement the arguments and mathematical references in the paper. Outside review remains open.

## Files and provenance

| Files | Purpose |
|---|---|
| `Summary.csv`, `Policy.csv` | Counts at each bound and the seven entries requiring a fourth observation |
| `Decision.csv`, `Traces.csv` | The 212 lookup rules and 230 test cases |
| `Points.csv` | Rational points and multiples for 92 positive-rank witnesses |
| `Coefficients.csv`, `Bounds.csv`, `Intervals.csv` | Numerical evidence for 60 analytic checks |
| `Comparison.csv` | A separate reference table for comparison after classification |
| `Sources.md` | References, arithmetic conventions and the remaining two finite maps |

ChatGPT prepared the code for James Ward’s review. The three scripts used for the first calculation, lookup and database comparison are unchanged from the December 20 supplement. The second implementation was adapted to read this folder and its checksums. Both implementations were prepared by the same assistant with earlier results visible.

## Rights and attribution

Each license applies only to the material named below. Third-party works retain their own terms.

| Material | License | Included terms |
|---|---|---|
| Accompanying paper, reader’s guide, original documentation, figures and original results, including the generated tables | [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/) | `CC-BY-4.0.txt` |
| The four Python scripts | [MIT License](https://opensource.org/license/mit) | `MIT.txt` |
| `Comparison.csv`, the adapted reference table described below | [Artistic License 2.0](https://opensource.org/license/artistic-2-0) | `Artistic-2.0.txt` |

When reusing the original paper or data, credit James Ward, *Can Three Primes Reveal Infinity? What Elliptic Curves Can Teach AI About When to Stop*, version 1.0 (2026), DOI `10.5281/zenodo.25483211`. Give the CC BY 4.0 license link and indicate any changes. Keep the MIT notice with copies or substantial portions of the software.

### Source of the comparison table

John Cremona’s [ecdata](https://github.com/JohnCremona/ecdata) supplies the reference labels and ranks. Source [6] in `Sources.md` identifies the revision and original files. The separate Ward 06A comparison table selects 154 short equations, records their coefficients, combines the identifying fields into a Cremona label, retains the rank and adds the local binary certificate, source filename suffix and line number. It omits unrelated rows and columns. It does not install or replace ecdata. The full database is available from the source repository. The adapted table is supplied under the original Artistic License 2.0.

### Companion file


The companion PDF is supplied separately as `Ward-06A-Readers-Edition-Revised.pdf`. Its SHA-256 digest is `2c8ea55a5fa828ae5683740f5889493fc78a4b12178e48bfb03ecc51035ab722`.
