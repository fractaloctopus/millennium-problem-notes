# Note 06A, second supplement
## Mathematical sources

The numbers follow the technical paper on pages 7–12 of the reader’s edition. References [7] and [8] are background. The stored comparison table identifies the three source files and row numbers in [6].

1. James Ward, [Mathematical Notes on the Millennium Problems, edition 02](https://doi.org/10.5281/zenodo.25296853), pp. 17–18. 
2. [Local conductor exponent and Ogg’s formula](https://mathworld.wolfram.com/LocalConductorExponent.html). In local notation f = v(Δmin) + 1 − m, with m the number of geometric components of the special fiber of the minimal regular model, at least one. For minimality use the discriminant scaling law in Silverman, [The Arithmetic of Elliptic Curves](https://doi.org/10.1007/978-0-387-09494-6), 2nd ed., Chapters III and VII.
3. Andrew Sutherland, MIT [18.783 Lecture 8](https://math.mit.edu/classes/18.783/2015/LectureNotes8.pdf) for Hasse's bound, [Lecture 24](https://math.mit.edu/classes/18.783/2023/LectureNotes24.pdf) for reduction, Euler products and modularity, [18.786 Lecture 14](https://math.mit.edu/classes/18.786/2024/LectureNotes14.pdf) for Mellin continuation and Fricke symmetry. In the weight-two convention the sign on the imaginary axis is the negative of the Fricke eigenvalue. Only a nonzero value at the fixed point forces the sign used in the integral.
4. Karl Rubin, [The Birch & Swinnerton-Dyer conjecture](https://www.math.uci.edu/~krubin/lectures/msri2.pdf), MSRI, January 18, 2006, statement of the low analytic rank theorem. We use only L(E,1) nonzero implying rank zero.
5. [Nagell–Lutz, Theorem 16.4.5](https://alozano.clas.uconn.edu/wp-content/uploads/sites/490/2022/12/amstext35.pdf#page=462). The verification uses only integrality of rational torsion on short integral equations.
6. John Cremona, [ecdata](https://github.com/JohnCremona/ecdata/tree/6fedd3ab463a70e52061ebc0b04832ad19fd2e01/allcurves), [file format](https://github.com/JohnCremona/ecdata/blob/6fedd3ab463a70e52061ebc0b04832ad19fd2e01/docs/file-format.txt). Comparison.csv records exact source lines for the short equations [0,0,0,A,B]. The rank calculation reads no rows from ecdata. The follow-up comparison used the pinned files whose Git blob identifiers appear in check-results.py. Earlier table results were already known during the design of this check. The computation was not blinded. Table labels are used only for comparison. The comparison uses only the distinction between rank zero and positive rank.
7. [Ranks of elliptic curves and deep neural networks](https://arxiv.org/abs/2207.06699) 
8. [A Survey on Active Feature Acquisition Strategies](https://doi.org/10.24963/ijcai.2026/860). These works frame related tasks. No claim of priority is made.

## Checking the two exceptional maps

For A = 4 or −4 and x nonzero on y² = x³ + Ax, set X = (x + A/x)/4 and Y = y(1 − A/x²)/8. Substitution gives Y² = X³ − (A/4)X. After clearing denominators and cancelling the common factor, the identity to check is

    (x² + A)(x² − A)² = (x² + A)³ − 4Ax²(x² + A).

The difference has degree at most six. The second calculation tests seven distinct values for each A. It checks that the target curves, with coefficients −1 and +1, occur among the 60 cases covered by the analytic calculation. Each target point has finitely many preimages because x solves x² − 4Xx + A = 0 and each x has at most two y values. The point (0, 0) and the point at infinity add only two exceptions. See §3.1 of the paper for the argument.

## How the checks differ

- verify.py uses integer and rational arithmetic. Cap numerator and endpoints for each possible level are in units of 2⁻²⁴. The three truncated series columns are scaled by 10¹⁴. In the two independent enclosures an unfavorable rounding always enlarges the interval. A separate check-results.py recomputes every Fourier coefficient by prime powers and checks that a high-precision decimal evaluation lies inside the bounds. Decimal checks are diagnostics.
- For the two finite maps, eight evaluations at distinct x check a polynomial identity of degree at most seven after clearing denominators. For the other models the bounded search accepts only an actual nonintegral abscissa on a verified rational multiple. Every remaining model must pass the analytic tests. No truncated search produces a zero label.
- The prime query controller uses the two fixed maximum boxes. A request to decide a curve outside the promised domain can mimic valid observations. The script rejects invalid triples and answers but cannot detect that violation in general.
- The second implementation in `recheck.py` multiplies local series, builds exponential intervals with Taylor bounds and checks the point witnesses and decision tables. It reads only the extracted package. It does not run the first implementation.
