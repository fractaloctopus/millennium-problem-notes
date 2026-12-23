# Could one test recognize every sphere?

**James Ward** · Comparison 017 · 23 December 2026 UTC · [ORCID](https://orcid.org/0009-0005-2476-7489)

*COMPANION TO NOTE 07  /  FOUR DIMENSIONS*

In Note 07 a ball can finish in the same position after one turn or two. The paths lift to different endpoints, −1 and +1, when both start at +1. That example concerns rotation loops. Perelman’s theorem concerns closed simply connected three-manifolds. [N7, T7]

## A different question in dimension four

Suppose someone gives me the list of faces of a triangulation, with the promise that it describes a closed connected piecewise linear four-manifold. Could one procedure always stop and tell me whether the space is the four-sphere?

Claude’s Theorem 1.1 starts with a finitely presented group whose word problem is undecidable. From a word w the construction computes a triangulated homology four-sphere. Both possible answers therefore give the same homology. [T1–T3]

|Input word|What the construction gives|
| --- | --- |
|Equals the identity|A space piecewise linearly homeomorphic to the standard four-sphere.|
|Does not equal the identity|A fundamental group containing a free group of rank two.|

In the second case the manifold cannot even be homotopy equivalent to the sphere, whose fundamental group is trivial. So a recognizer that worked on every promised input would decide the word problem. The contradiction concerns every possible algorithm. Showing that one measurement loses information would be a weaker result.

## Does this settle the question of exotic spheres?

No. The two cases avoid that question. The separate OpenAI and Anthropic developments studied by Sutherland address a smooth manifold homotopy equivalent to the sphere but not diffeomorphic to it. MacManus and Vankov supply another route to topological unrecognizability. [T4, T5]

The formal reduction uses piecewise linear constructions. The smooth comparison allows a compatible smoothing. The classical smoothing theorems are outside the formalization. I compared the paper and its Lean statements without replaying the proof. [T6]

The question about primes asks for a bound beyond a cutoff. No reduction here connects it to sphere recognition or shows it undecidable.

From page 7 of [Comparison 017](Paper.md). James Ward proposed the comparison. OpenAI Codex assisted with source review and writing.

# Sources

*NOTE 07 AND THE FOUR-SPHERE*

- **N7** [James Ward • Note 07, rotation loops and the three-sphere](https://github.com/fractaloctopus/millennium-problem-notes/blob/cd62341217fefdf1bdc8b5ffc10954856a2601f3/Companion/Source/07-poincare.md)
- **T1** [Claude • No Algorithm Recognizes the 4-Sphere, Theorem 1.1](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/four-sphere-recognition-undecidable.pdf)
- **T2** [Claude • Formal definitions, SphereReduction and Unrecognizable](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Statements.lean)
- **T3** [Claude • Main theorems and proof terms](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/FourSphere/Main.lean)
- **T4** [MacManus and Vankov • Topological recognition, arXiv](https://arxiv.org/abs/2612.23192)
- **T5** [Andrew Sutherland • Two smooth four-sphere developments](https://math.mit.edu/~drew/exotic4sphere/)
- **T6** [Claude • Formalization and smoothing conventions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable/lean/README.md)
- **T7** [Clay Mathematics Institute • The three-dimensional theorem](https://www.claymath.org/millennium/poincare-conjecture/)
