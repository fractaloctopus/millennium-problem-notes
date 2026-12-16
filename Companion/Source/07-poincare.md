# When a full turn leaves a trace
## Poincaré Conjecture
Abstract. A stationary ball and a ball turned through 360 degrees can finish with every mark in the same position. Their orientation histories still describe different kinds of loops. A lift to the unit quaternions records the distinction in a single sign. This expository example separates a physical sphere, its space of orientations and the three-sphere in the Poincaré theorem.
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
