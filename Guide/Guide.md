# Reading the seven Millennium notes

*What can matching measurements tell us?*

**James Ward** · [orcid.org/0009-0005-2476-7489](https://orcid.org/0009-0005-2476-7489) · [github.com/fractaloctopus](https://github.com/fractaloctopus)  
[linkedin.com/in/james-ward-3869252b0](https://www.linkedin.com/in/james-ward-3869252b0/) · [X @1fractaloctopus](https://x.com/1fractaloctopus)

Factor ForWard architecture · WardXI

22 December 2026 · Reader’s edition 1.1 · [DOI 10.5281/zenodo.25516724](https://doi.org/10.5281/zenodo.25516724)

Two observations agree. What else must we measure before we can draw the same conclusion? These seven papers give different answers. Start with the kind of evidence you want to inspect.

[01 · Riemann hypothesis](#note-01) · Conditional argument · Edition 02, 1–5

[02 · Navier–Stokes](#note-02) · Restricted example · Edition 02, 6–8

[03 · P versus NP](#note-03) · Finite experiment · Edition 02, 9–11

[04 · Hodge conjecture](#note-04) · Worked case · Edition 02, 12–13

[05 · Yang–Mills and mass gap](#note-05) · Finite models · Edition 02, 14–16

[06 · Birch and Swinnerton-Dyer](#note-06) · Finite observation limit · Edition 02, 17–18

[07 · Poincaré conjecture](#note-07) · Exposition of a solved problem · Edition 02, 19

### How to read the connections

Each page gives one example, the claim it supports and the relevant verification limits. A link between papers invites a comparison. Each conclusion still needs its own hypotheses and proof. Six studies address restricted questions. The final paper credits Perelman’s solution.

[Edition 02](https://doi.org/10.5281/zenodo.25296853) · [Full reading list](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/READING-LIST.md) · [Methods](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Review/Methods.md) · [Lean guide](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Lean/README.md)

James Ward proposed the research questions. OpenAI ChatGPT and Codex assisted with the original studies. Codex assisted with this guide, the source links and the reproduction checks.

<a id="note-01"></a>

## When a peak gives too little information

**Riemann hypothesis · Conditional argument · Edition 02, 1–5**

A local maximum says what happened one step to the left and right. What can it tell us about readings 25% and 50% farther along the number line?

### The comparison

Choose a peak p using the smoothed prime-only error. Measure again at the ceilings of 5p/4 and 3p/2. Weight the two later readings two to one, subtract the peak reading, and scale by √p. L uses primes and prime powers. E is the change due to adding the higher powers.

> L − E = scaled prime-only margin

If L ≥ −1/16 at every sufficiently large peak, then eventually L exceeds E, since E tends to a smaller value. The positive difference would contradict the negative margins predicted from an off-line zero in the proposed argument.

### What the evidence covers

The published data give 14,878 peaks. Of these, 14,869 are at least 100. Seven smaller peaks fail the two-sided separation on the correction side. The threshold followed inspection of the data.

PrimePeak covers peak selection. PrimeSeparator013 assumes the late bound. FactorHarmonics015 counts pairs in a control. The transform and the uniform bound still need justification.

### Read alongside

Compare Note 06. A finite collection can meet every selected test and leave a global question undecided. The theta-lift and tensor comparison asks which bound would actually be needed here.

[Paper 01](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Papers/01-riemann.pdf) · [Text](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Source/01-riemann.md) · [Checks](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Review/Methods.md) · [Xi paper, v3](https://doi.org/10.5281/zenodo.25216906) · [Methods comparison](https://github.com/fractaloctopus/riemann-hypothesis-notes/blob/9aa455a526ce48765e8f69135f00f132d578bbc2/METHODS.md)

[PrimePeak](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Lean/PrimePeak.lean#L226) · [PrimeSeparator013](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Lean/PrimeSeparator013.lean#L85) · [FactorHarmonics015](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Lean/FactorHarmonics015.lean#L8)

[Review/checks.py    ·    lines 16–70](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Review/checks.py#L16-L70) · [Guide page 07    /    Birch and Swinnerton-Dyer](#note-06)

<a id="note-02"></a>

## Which way does vorticity turn?

**Navier–Stokes · Restricted example · Edition 02, 6–8**

Two velocity fields start with identical energy, enstrophy and quadratic velocity products. Can one gain enstrophy while the other loses it?

### The comparison

Reverse the initial velocity in the paper’s periodic family. Viscous loss stays the same. Vortex stretching changes sign. Measure the two initial rates, then take their mean and half-difference.

> Rates  +144  and  −720     /     Mean  −288     /     Half-difference  +432

With the two fields in this order, the mean gives the common negative loss. The half-difference recovers signed stretching. Reversing the order changes the sign of the second number.

### What the evidence covers

The supplied script samples a 16 by 16 grid and recovers energy 90 and enstrophy 108 in both cases. The special spatial dependence in the construction limits the conclusion.

FactorNS056 uses 4c² inside the half-sum and −abc/4 for transfer. The paper uses 2c² and +abc/4. Keep this module as a different model. A matching formal statement would need the paper’s normalization and signs.

### Read alongside

Compare Note 05. In both examples the same observed quantity can conceal a difference in the underlying dynamics. The equations and the physical interpretations remain separate.

[Paper 02](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Papers/02-navier-stokes.pdf) · [Text](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Source/02-navier-stokes.md) · [Checks](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Review/Methods.md) · [Acceleration budgets](https://doi.org/10.5281/zenodo.25111557)

[FactorNS056](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Lean/FactorNS056.lean#L258)

[Review/checks.py    ·    lines 71–83](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Review/checks.py#L71-L83) · [Guide page 06    /    Yang–Mills and mass gap](#note-05)

<a id="note-03"></a>

## What does a fifth choice cost?

**P versus NP · Finite experiment · Edition 02, 9–11**

A decision tree reads bits until a formula’s value is forced. If its builder can consider a fifth candidate variable, how much reading does that save, and what extra work does planning take?

### The comparison

The experiment covers 100 formulas with twelve variables. For each saved tree, count reads over all 4,096 possible assignments. Each assignment has equal weight. The input already contains the assignment.

> Four candidates  1,649,520 reads     /     Five candidates  1,648,176

Three formulas account for all 1,344 reads saved. On some individual assignments the five-candidate tree reads more. Greater search effort during planning is a separate cost.

### What the evidence covers

The supplied checker evaluates the stored trees. It does not rebuild an optimal tree. Deciding the value for a supplied assignment differs from deciding whether any satisfying assignment exists.

FactorPNP325 treats case 030 and a cost tie at 14/47. The 100-formula comparison belongs to the data and code. Neither supplies an asymptotic complexity separation.

### Read alongside

Compare Note 06A. In a bounded task the cost of another observation is meaningful only after specifying the candidate set, what counts as a correct decision and when the system may stop.

[Paper 03](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Papers/03-p-versus-np.pdf) · [Text](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Source/03-p-versus-np.md) · [Checks](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Review/Methods.md) · [Decision timing audit](https://doi.org/10.5281/zenodo.25223063) · [Supplement 06A](https://doi.org/10.5281/zenodo.25483211)

[FactorPNP325](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Lean/FactorPNP325.lean#L1269)

[Review/checks.py    ·    lines 84–121](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Review/checks.py#L84-L121) · [Guide page 07    /    Birch and Swinnerton-Dyer](#note-06)

<a id="note-04"></a>

## When does a second direction count?

**Hodge conjecture · Worked case · Edition 02, 12–13**

A second algebraic expression can point along exactly the same line as the first. How can we tell whether the construction actually gives two independent classes?

### The comparison

The study starts with a diagonal surface on the fourth power of the Gaussian elliptic curve. A polynomial in a pullback isolates a component in a plane of Weil classes. The choice of multiplier governs whether a second direction appears.

> Pairing determinant  =  −743,424,000,000

A nonzero determinant separates the two directions. If one coordinate row were a scalar multiple of the other, this determinant would vanish. The paper supplies the geometric interpretation of the rows.

### What the evidence covers

The published coordinate file in the standalone preprint is byte-identical to the companion’s weil.json. The arithmetic check pairs the supplied arrays. Establishing where those classes come from requires the geometric argument.

Hodge150b concerns rational plane algebra. Its scope excludes the fourfold and the construction of the corresponding cycles. This is an exposition of a known special case.

### Read alongside

Compare Note 03. A new candidate can be redundant. Here independence has an exact determinant test, whereas the tree study measures the extra candidate by changes in cost.

[Paper 04](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Papers/04-hodge.pdf) · [Text](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Source/04-hodge.md) · [Checks](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Review/Methods.md) · [Two Weil classes](https://doi.org/10.5281/zenodo.25226740)

[Hodge150b](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Lean/Hodge150b.lean#L754)

[Review/checks.py    ·    lines 122–135](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Review/checks.py#L122-L135) · [Guide page 04    /    P versus NP](#note-03)

<a id="note-05"></a>

## A gap with no visible transition

**Yang–Mills and mass gap · Finite models · Edition 02, 14–16**

If a detector stays constant, must the first excitation have zero energy above the ground state? A square with four binary links gives a compact test.

### The comparison

For the two invariant states in the square model, J and h determine the spacing D. The transition probability includes a separate amplitude factor. Hold D positive and set h to zero. The transition becomes invisible.

> D = √(J² + 16h²)     /     J = 4 and h = 0 give D = 4

Setting J to zero and h to one leaves the spacing at four and changes the transition amplitude. The experiment distinguishes what the spectrum contains from what this measurement sees.

### What the evidence covers

The companion program checks all 16 binary configurations. A separate calculation evaluates bounds for three sizes of an open SU(2) lattice. The bounds depend on the volume.

YangMills001 studies related algebra of observations. Its declarations do not certify the two-state derivation, the finite SU(2) estimate, or the four-dimensional continuum problem.

### Read alongside

Compare Note 02. A change of measurement can expose a difference that a scalar reading hides. In each paper the model still determines what one can infer from that difference.

[Paper 05](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Papers/05-yang-mills.pdf) · [Text](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Source/05-yang-mills.md) · [Checks](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Review/Methods.md) · [Energy traces and gaps](https://doi.org/10.5281/zenodo.25217100)

[YangMills001](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Lean/YangMills001.lean#L456)

[Review/checks.py    ·    lines 136–142](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Review/checks.py#L136-L142) · [Guide page 03    /    Navier–Stokes](#note-02)

<a id="note-06"></a>

## What a finite list of primes misses

**Birch and Swinnerton-Dyer · Finite observation limit · Edition 02, 17–18**

Suppose we can inspect an elliptic curve only through reductions at a chosen finite list of primes greater than three. Could that information always decide whether the rational points form a finite set?

### The comparison

The paper chooses an integer k divisible by each selected prime and congruent to one modulo four. Then n = k³ + 1 is congruent to one at the selected primes. This makes two equations agree throughout the chosen panel.

> Selected primes  5, 7, 11     /     k = 385     /     n = 57,066,626

In the recorded example the point counts agree at the first three primes. They separate at 13, with 9 and 21 points, and agree again at 17. The extra primes lie outside the original panel.

### What the evidence covers

The manuscript gives an argument about rational points. The calculation checks five local counts and a doubling computation. Supplement 06A restricts the possible inputs, which changes the observation problem.

FactorBSD001 covers parts of the finite-panel construction. It does not calculate the analytic order of vanishing or establish the BSD equality.

### Read alongside

Compare Note 01. The same finite readings can support different possibilities. Read the quantifiers first, particularly the difference between a bounded family and a statement about every sufficiently late peak.

[Paper 06](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Papers/06-birch-swinnerton-dyer.pdf) · [Text](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Source/06-birch-swinnerton-dyer.md) · [Checks](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Review/Methods.md) · [Bounded supplement 06A](https://doi.org/10.5281/zenodo.25483211)

[FactorBSD001](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Lean/FactorBSD001.lean#L330)

[Review/checks.py    ·    lines 143–159](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Review/checks.py#L143-L159) · [Guide page 02    /    Riemann hypothesis](#note-01)

<a id="note-07"></a>

## A full turn that ends where it began

**Poincaré conjecture · Exposition of a solved problem · Edition 02, 19**

A marked ball remains still or turns once through 360 degrees. Every mark ends in the same place. Does the final orientation identify the path?

### The comparison

Track a full frame on the ball. A unit quaternion and its negative give the same spatial rotation. Starting from +1, lift the continuous rotation path to unit quaternions. The final sign retains a distinction that the endpoint orientation loses.

> No turn  →  +1      /      One turn  →  −1      /      Two turns  →  +1

The surface of the ball, the space of rotations and the space of unit quaternions are different spaces. The rotation example explains why a hypothesis about loops matters.

### What the evidence covers

The supplied computation checks trigonometric endpoint signs. The topological interpretation uses the covering map. The Poincaré theorem concerns closed simply connected three-manifolds. Grigori Perelman proved it.

Edition 02 includes no Lean module for this theorem. The endpoint calculation is an illustration. It gives no independent proof of the topological classification.

### Read alongside

Compare Note 01. The endpoint of a lifted path retains information about its history. A theta lift in number theory has a different definition. Sharing the word “lift” supplies no mathematical identification.

[Paper 07](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Papers/07-poincare.pdf) · [Text](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Source/07-poincare.md) · [Checks](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Review/Methods.md) · [Clay Mathematics Institute](https://www.claymath.org/millennium/poincare-conjecture/)

The source list on page 19 of Edition 02 gives the topological references.

[Review/checks.py    ·    lines 160–162](https://github.com/fractaloctopus/millennium-problem-notes/blob/2642a5e8eb30e761d3aeb5ed0e6b022a9bb56529/Companion/Review/checks.py#L160-L162) · [Guide page 02    /    Riemann hypothesis](#note-01)
