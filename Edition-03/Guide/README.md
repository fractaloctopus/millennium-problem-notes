# Reading the seven Millennium notes

**James Ward** · [ORCID](https://orcid.org/0009-0005-2476-7489) · [GitHub](https://github.com/fractaloctopus) · [LinkedIn](https://www.linkedin.com/in/james-ward-3869252b0/) · [X @1fractaloctopus](https://x.com/1fractaloctopus)

[Edition 03](https://doi.org/10.5281/zenodo.25586264) · [Reader’s guide 1.2](https://doi.org/10.5281/zenodo.25586265) · [What changes when I move the reference?](https://doi.org/10.5281/zenodo.25586277) · [Comparison 017](https://doi.org/10.5281/zenodo.25582426)

For the figures, see [the illustrated guide](https://doi.org/10.5281/zenodo.25586265). Paths in the CSVs start at the root of the [Edition 03 folder](https://github.com/fractaloctopus/millennium-problem-notes/tree/main/Edition-03).

## Reader’s edition 1.2    /    Companion to Edition 03

Two measurements agree. What else would I need to measure before I could draw the same conclusion?

In the first paper the choice is between two ways of counting primes. In the last I turn a ball and put it back where it started. I can show you exactly what was missed in the second example. The first still leaves me with a question about every sufficiently late peak.

### 01 | Where to start

| Note | Question to try | Kind of evidence | Pages |
| --- | --- | --- | --- |
| 01 | Which sign changed at 17? | Conditional argument | 2–14 |
| 02 | Where is the curl growing? | Two different flows | 15–18 |
| 03 | Is it worth another look? | Finite computation | 19–21 |
| 04 | Did I find another direction? | Algebraic example | 22–23 |
| 05 | Could a gap be invisible? | Finite models | 24–26 |
| 06 | Must I identify the curve? | Limit on observation | 27–29 |
| 07 | Which path did the ball take? | Topology and recognition | 30–31 |

> Page numbers refer to the collected Edition 03. Use section numbers for the individual PDFs. Connections.csv lists the paper and calculation for each example. Lean statements.csv points to selected formal results.

### 02 | What I would check first

For a quick numerical check, take the two readings at 17 on the next page. For a calculation you can do without a prime table, go to Note 05 and set h to zero. For a question about a changing reference, read Notes 01 and 02 beside What changes when I move the reference?

The verification sheet separates the statements in the text, the computations I could repeat and the scope of the earlier formal checks. The first six notes address restricted questions. The seventh starts with a solved problem.

[James Ward · I used the Factor ForWard architecture and the WardXI engine to follow the same question across fields. OpenAI ChatGPT and Codex assisted with derivations, code, verification and drafting.](https://orcid.org/0009-0005-2476-7489)

[Reader’s edition 1.1.](https://doi.org/10.5281/zenodo.25516724)

[Previous collection, Edition 02.](https://doi.org/10.5281/zenodo.25296853)

---

## Note 01

**Which sign changed at 17?**

### 01 | Riemann Hypothesis    /    pp. 2–14

Keep the peak at 17. If I add prime powers back into the count, I get a scaled margin L. The amount added to the margin is E. If I want the earlier prime-only margin back, I subtract E.

| At the same peak | Value |
| --- | --- |
| Margin including prime powers, L | +0.00703016 |
| Difference due to prime powers, E | +0.00696815 |
| Original prime-only margin, L − E | +0.00006201 |
| Score measured from the value at the peak | −0.00529897 |

> Try the subtraction before looking at the last line. The two positive numbers in the first rows nearly cancel. The last row uses the reference U(17) throughout.

I would get the wrong sign for the old margin if I copied the last row across. The last row is the one that falls short of 0.0233 in Comparison 017. In §10 of the paper I keep the boundary term that separates them.

### 02 | What if I remember only that I reached a peak?

At 2,821,733, keeping the measured slope raised a lower estimate from 0.02322145 to 0.02333780. The score stayed at 0.04819459. Now stop at the last reading needed for both slopes. How much do later primes change the answer?

*Figure on page 2 of the illustrated guide.*

> Start at the open circle. At 17 the history barely clears the target before the score falls below zero. At 27,466,501 the later sum is positive and covers the shortfall.

In Study 044 the measured history fell short at 5,690 peaks above 17. Study 045 added 2,312 such cases beyond four billion. All recovered in the observed data. See Note 01, §§19–24.

> **What remains open**  
> The sufficient condition in §1 requires L ≥ −1/16 at all sufficiently large peaks. No finite search supplies that quantifier. The earlier formal material checks parts of the argument.

[Read with Note 06 on the limits of finite data and §§9–9d of the moving-references paper. See also Comparison 017.](https://doi.org/10.5281/zenodo.25582426)

---

## Note 02

**Where is the curl growing?**

### 02 | Navier–Stokes    /    pp. 15–18

Take the periodic velocity in Note 02 and change its sign. The kinetic energy and squared curl agree point by point at the initial time. How can their rates differ?

Velocity and curl both change sign. A product of two such factors stays the same. The stretching contribution contains three factors. The sign of that term changes.

*Figure on page 3 of the illustrated guide.*

> The same loss of 288 is present in both calculations. Adding 432 gives 144. Subtracting 432 gives −720. These are initial rates of the mean of half the squared curl.

The energy decreases at the same rate for both initial conditions. The two rates in the figure concern enstrophy. Dependence on only two spatial coordinates lets me reduce the evolution to a prescribed drift and a scalar equation. Both flows remain smooth.

### 03 | Now move the boundary

In §6 I change the example. In an exterior region of a particular forced flow the curl is axial. The velocity is independent of height there. That makes the stretching vector zero. The local enstrophy density still increases.

In §7 the region itself shrinks. Holding the fluid fixed and moving the walls gives a second contribution. It is the sum of the field and wall rates that gives the change of the integral along the moving shell. The separate paper works this out in §10.

> **What the formal example measures**  
> FactorNS056 has a different loss coefficient and transfer sign. Use the derivatives in Note 02 and the grid check in checks.py for the values in this figure. The forced flow is a separate construction.

[Compare Note 05. A fixed value of one quantity can leave a different observation free to change. The source for the selected forced example is linked here.](https://github.com/openai/NavierStokesAndEuler)

---

## Note 03

**Is it worth another look?**

### 03 | P versus NP    /    pp. 19–21

I have an assignment of twelve bits and a formula to evaluate. Before I choose which bit to read next, should I compare four candidates or allow a fifth? The extra planning is done when I build the tree. The benefit, if there is one, comes each time I use it.

*Figure on page 4 of the illustrated guide.*

> I replayed both plans on all 4,096 assignments of each of 100 formulas. The entire saving of 1,344 reads came from three formulas. A tie in the total can still hide changes on individual assignments.

### 04 | Give one bit a different price

In case 030 the original plan reads 17,320 bits across all assignments. The revised one reads 16,872. The difference is 448. The revised plan also reads bit five an extra 1,504 times. If each of those reads costs an additional λ units, the saving becomes

> 448 − 1,504λ.

At λ = 14/47 the two stored plans tie. Above that price I would prefer the first of those two plans. If I knew the prices before designing either tree, I might build a different one.

What about the extra work in building the trees? If I price one extra edge calculation at one ordinary read and count only that cost, 489 repetitions of the whole experiment leave me 282 reads short. At 490 I am ahead by 1,062. The exchange rate is an assumption.

> **Scope**  
> The assignment is supplied. Searching for a satisfying assignment is a different problem. The replay checks the stored trees. It cannot decide the asymptotic question P versus NP.

Read with Note 06. The cheapest point to stop asking depends on which answer I need. FactorPNP325 treats case 030. The other formulas are covered by computation.

---

## Note 04

**Did I find another direction?**

### 04 | Hodge Conjecture    /    pp. 22–23

I start with one diagonal surface in the fourth power of a particular elliptic curve. After removing the components I do not want, I have a nonzero class C in a plane. If I apply another map to C, how can I tell whether I have anything new?

*Figure on page 5 of the illustrated guide.*

> In coordinates based on C and JC the two images are (−7, 24) and (16, 0). Compare each with C = (1, 0). The second coordinate alone answers the question here.

The multiplier 2i acts by 16 on the plane. I can make the first vector longer that way, but I cannot span the plane. The multiplier 2+i gives the nonzero second coordinate. The reason those coordinates apply is the polynomial calculation in §3.

### 05 | Check the answer a second way

Use the pairings of C and its image FC against the real and imaginary parts of the selected form. They give two rows.

| Class | First column | Second column |
| --- | --- | --- |
| C | 61,952 | −164,736 |
| FC | −4,387,328 | −333,696 |

Multiply down one diagonal and subtract the product down the other. The result is −743,424,000,000. Its being nonzero matters more here than its size. The two rows are independent.

> **Scope**  
> The coordinate check depends on identifying the classes with the algebraic cycles constructed in the note. Hodge150b concerns the rational plane calculation. This example uses a specific fourfold and specific endomorphisms.

Compare the two offsets in §2 of What changes when I move the reference? A second reading is useful there because it supplies information the first one can miss.

---

## Note 05

**Could a gap be invisible?**

### 05 | Yang–Mills    /    pp. 24–26

Put a bit on each edge of a square. Toggling two adjacent edges preserves the parity of the four bits. If all words of one parity are equally likely and I show you just three bits, how much do those three tell you about the parity? Either value of the missing bit is compatible with the three you saw.

In the two-dimensional space of invariant states I can set the energy spacing to four in two ways. I then start in the even state and ask how likely I am to find the odd one later.

*Figure on page 6 of the illustrated guide.*

> With J = 4 and h = 0 the probability stays zero. With J = 0 and h = 1 it reaches one at time π/4. In both cases the spacing is √(J² + 16h²) = 4.

A transition can be absent even when there is a gap. That is a statement about how the initial state and the observation enter the calculation.

### 06 | Increase the size of a different model

For the separate SU(2) lattice in §3 the lower estimate for the spacing is 3−Nx, where N counts the plaquettes and x is a coupling parameter. At x = 1/512 a cube has N = 6 and the lower estimate is 2.98828125. At N = 1,536 that same estimate reaches zero.

What has gone to zero in that calculation is the lower estimate. I still have to determine the actual spacing. A useful bound for a limiting theory would have to control the change of scale as well as the volume.

> **Scope**  
> The binary square and the finite SU(2) lattice answer different questions. Neither calculation constructs the four-dimensional continuum theory.

Compare Note 01, where a lower estimate can fail a numerical test even though the measured score passes.

---

## Note 06

**Must I identify the curve?**

### 06 | Birch and Swinnerton-Dyer    /    pp. 27–29

Suppose I give you a list of equations and ask which of them produced a set of point counts. I could ask a shorter question. Does the equation I chose have finitely or infinitely many rational points?

| A in y² = x³ + Ax | At 5 | At 7 | At 11 | At 17 | Rational points |
| --- | --- | --- | --- | --- | --- |
| −6 | 8 | 8 | 12 | 10 | Infinitely many |
| −1 | 8 | 8 | 12 | 16 | Finitely many |
| +4 | 8 | 8 | 12 | 16 | Finitely many |

> Three remaining candidates from the bounded list in 06A. Counts include the point at infinity. The last column comes from the separate rank evidence for these curves.

At 17, a count of 16 leaves two possible equations. If all I want is the answer about finiteness, I can stop. A count of 10 identifies the first curve and answers both questions.

### 07 | Now remove the list

With no bound on the coefficients, I can first ask you to name any finite panel of primes above three. I can then construct two curves whose equations agree at each of those primes. One has three rational points and the other has infinitely many.

*Figure on page 7 of the illustrated guide.*

> Here I chose 5, 7 and 11. At 13 the counts differ. At 17 they agree again. This pair comes from the unrestricted construction. The table above uses a bounded list.

The statement about rank for an identified curve, discussed in §6, takes the equation as input. Here the unknown equation is the very thing I am trying to learn about.

[Read with Note 03 on the cost of another question. The bounded list and its rank evidence appear in supplement 06A.](https://doi.org/10.5281/zenodo.25483211)

---

## Note 07

**Which path did the ball take?**

### 07 | Poincaré Conjecture    /    pp. 30–31

I turn a ball through a complete revolution. When I stop I can put a photograph of the ball beside one taken before I started and match every mark. I could have left it alone. What would I need to record to tell the difference?

Track the orientation throughout the turn and lift that path to the unit quaternions starting at +1. A single turn ends at −1. Two turns end at +1.

*Figure on page 8 of the illustrated guide.*

> The signs belong to the lift. Both signs represent the same final orientation in ordinary space. Keeping the whole path lets me distinguish a single turn from no turn.

This gives a way of seeing why the rotation group has a loop that cannot be contracted to a point. The unit quaternions themselves form a three-sphere. Perelman’s solution concerns closed simply connected three-manifolds.

### 08 | What if I am given a triangulation?

In four dimensions Claude’s note 000142 asks whether one algorithm could always recognize the standard piecewise linear four-sphere. A reduction constructs a homology four-sphere from an input word. Ordinary homology agrees in both cases. A recognition algorithm working on every promised input would decide an undecidable word problem.

Failing to distinguish two objects with a photograph tells me something about the photograph. Ruling out every algorithm for a specified recognition problem needs a different argument. That is why I have kept both questions on the page.

> **Scope**  
> The numerical check covers the three endpoint signs. The lifting argument, Perelman’s theorem and the four-dimensional reduction each have their own sources. No prime estimate follows from the reduction.

[Read with Note 06 on the information given to a decision rule. For the reduction see Claude, No Algorithm Recognizes the 4-Sphere.](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable)

© 2026 James Ward · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
