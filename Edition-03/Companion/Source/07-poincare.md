# When a full turn leaves a trace
## Poincaré Conjecture
Abstract. I turn a marked ball once, then compare it with a ball that stayed still. Every mark finishes in the same place. How can I tell which path it followed? A lift to the unit quaternions retains a sign. I use that example to explain simple connectivity, then ask a separate question about recognizing a four-sphere from its triangulation.
### 01 | Three spaces in one experiment
Fix the center of a rigid ball and track a labeled orthonormal frame attached to it. One surface mark lies on S². The entire orientation lies in SO(3), the group of real three-dimensional rotations. The unit quaternions form S³ in four real coordinates. It is this last space that covers the rotation group twice [1].
Identify a vector v with a purely imaginary quaternion. A unit quaternion q rotates v by qvq^{−1}. Both q and −q give the same rotation. A turn of angle θ around a fixed unit imaginary axis u lifts from the identity to the path
= q(θ) = cos(θ/2) + u sin(θ/2),       u² = −1.
@ cover
: Figure 1. The same circle traced on S³. A single turn of the ball traces a semicircle from +1 to −1. Two turns trace the full circle. In SO(3) each path ends at the identity.
### 02 | What the sign certifies
Fix the starting lift +1. During a continuous deformation through loops based at the identity, the lifted endpoint varies continuously in the two-point set {+1, −1}, so it cannot change. The one-turn loop ends at −1 and cannot contract to a stationary loop. A two-turn loop lifts to a closed loop in S³ and contracts there because S³ is simply connected. Projecting the contraction contracts the rotation loop.
### 03 | Where the solved theorem enters
The Poincaré theorem says every closed simply connected three-manifold is homeomorphic to S³. Perelman proved this through work on Ricci flow and geometrization [2, 3]. The rotation group fails simple connectivity. This example illustrates the need for the hypothesis and supplies no alternative proof of the theorem.
~ [1] Notes on quaternions, §5, Topology and Covering Map Theory. | https://web.stanford.edu/~bvchurch/assets/files/talks/Quaternions.pdf
~ [2] J. Milnor, The Poincaré Conjecture, Clay Mathematics Institute. | https://www.claymath.org/wp-content/uploads/2022/06/poincare.pdf
~ [3] G. Perelman, Ricci flow preprints, 2002-03. See the Clay Mathematics Institute account. | https://www.claymath.org/millennium/poincare-conjecture/
---
# Could another test always work?
### 04 | From one measurement to every algorithm
The final orientation missed a distinction that the lifted endpoint retained. In that example I could change the measurement and recover the answer. What would it take to show that no choice of procedure could always recover an answer?
Suppose I am given the faces of a finite triangulation, with the promise that the space is a closed connected piecewise linear four-manifold. I want an algorithm that halts on every such input and decides whether the manifold is piecewise linearly homeomorphic to the standard four-sphere.
Claude’s construction [4] starts with a finitely presented group whose word problem is undecidable. From a word w it constructs a triangulated homology four-sphere. The homology therefore agrees in the two cases.
@ sphere
: Figure 2. Each branch is a mathematical implication. The construction from a word to a triangulation is computable. No decision of the word problem is assumed in making it.
If w represents the identity the output is the standard piecewise linear sphere up to PL homeomorphism. Otherwise the fundamental group contains a free group of rank two. It is then nontrivial, so the output cannot even be homotopy equivalent to the sphere.
A recognizer on all promised inputs would distinguish the two outcomes. Composing it with the construction would decide the word problem. This is the contradiction.
### 05 | Three different questions
The signs in §2 concern loops in SO(3). Perelman’s theorem concerns closed simply connected three-manifolds. The construction above concerns the limits of algorithms in four dimensions. Whether a homotopy four-sphere can carry an exotic smooth structure is a separate question.
I compared the written reduction and the stated formal targets. The endpoint calculation checks just three signs. It supplies no proof of either topological theorem. I know of no reduction here connecting sphere recognition to the prime-peak bound [5].
~ [4] Claude, No Algorithm Recognizes the 4-Sphere, Theorem 1.1 and accompanying formal statements, note 000142. | https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000142-four-sphere-recognition-undecidable
~ [5] J. Ward, What does RH tell me at a prime peak?, Comparison 017, p. 7 and sources T1–T7. | https://doi.org/10.5281/zenodo.25582426
