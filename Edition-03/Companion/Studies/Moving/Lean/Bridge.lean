import Shell
import NavierStokes.RadialHeatProfile
import NavierStokes.AxisymmetricFields
import NavierStokes.SimilarityProfile

open Real Filter MeasureTheory NavierStokes NavierStokes.ProblemStatement
open scoped Topology
namespace WardShell

noncomputable def toOA (p : Point3) : Space :=
  p.1.1 • coordinateVector 0 + p.1.2 • coordinateVector 1 + p.2 • coordinateVector 2

noncomputable def fromOA (x : Space) : Point3 := ((x 0,x 1),x 2)
noncomputable def pullOA (u : VelocityField) (t : ℝ) (p : Point3) :=
  fromOA (u (1-t,toOA p))
noncomputable def scaleOA (h t z : ℝ) := SimilarityCoordinates.coordinateQ (2*h) (t,z)
noncomputable def physicalScale (h : ℝ) (w : SpaceTime) :=
  SimilarityProfile.q h (AxisymmetricFields.profilePoint w.1 w.2)
noncomputable def heatVec (C h : ℝ) (w : SpaceTime) : Space :=
  let r := Real.sqrt (2 * AxisymmetricFields.radialEnergy w.2)
  (C * RadialHeatProfile.radialProfile (1+h) (1-w.1) r / r) •
    (-(w.2 1) • coordinateVector 0 + w.2 0 • coordinateVector 1)

def exteriorOA (h Q X C : ℝ) (A D : VelocityField) : Prop :=
  ∀ w : SpaceTime, w.1 < 1 → physicalScale h w < Q →
    X ≤ AxisymmetricFields.radialEnergy w.2 / physicalScale h w →
    0 < AxisymmetricFields.radialEnergy w.2 → A w = 0 ∧ D w = heatVec C h w

def agreeOA (u v : VelocityField) : Prop :=
  ∃ S : Set Space, IsOpen S ∧ (0:Space) ∈ S ∧
    ∀ t ∈ Set.Ico (3/4:ℝ) 1, ∀ x ∈ S, u (t,x) = v (t,x)
theorem profileOA (h z : ℝ) : RadialHeatProfile.profile (1+h) z = heat h z := by
  unfold RadialHeatProfile.profile RadialHeatProfile.moment heat moment
  simp only [one_div]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v _
  simp only [RadialHeatProfile.kernel, density, Nat.cast_zero, add_zero, sub_zero,
    show 1+h-1 = h by ring, show 1-(1+h) = -h by ring]

theorem amplitudeOA (C h t r : ℝ) :
    C * RadialHeatProfile.radialProfile (1+h) t r = sourceK C h t r := by
  unfold RadialHeatProfile.radialProfile RadialHeatProfile.spatialProfile
    RadialHeatProfile.spatialExponent sourceK
  rw [profileOA, show (1:ℝ)/2-(1+h) = -(1/2+h) by ring, mul_assoc]

theorem coordsOA (h t : ℝ) (hh : 0 < h) (hs : h < 1/100) (ht : 0 < t) :
    coordinates (scaleOA h t) h t := by
  have ha : 0 < 2*h := by linarith
  have hb : 2*h < 1 := by linarith
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro z
    exact (SimilarityCoordinates.coordinateQ_smooth ha hb (p := (t,z)) ht).continuousAt.comp
      (f := fun y : ℝ => (t,y)) (by fun_prop)
  intro z
  have qp := (SimilarityCoordinates.coordinateQ_spec ha hb (p := (t,z)) ht).1
  refine ⟨qp, SimilarityCoordinates.coordinateEta (2*h) (t,z), ?_,
    SimilarityCoordinates.tau_coordinate_identity ha hb (p := (t,z)) ht⟩
  unfold scaleOA SimilarityCoordinates.coordinateEta
  rw [show ((1:ℝ)-2*h)/2 = 1/2-h by ring, mul_div_cancel₀ _ (Real.rpow_pos_of_pos qp _).ne']

theorem spaceOA (p : Point3) : fromOA (toOA p) = p := by
  ext <;> simp [fromOA, toOA, coordinateVector]

theorem invOA (x : Space) : toOA (fromOA x) = x := by
  ext i
  fin_cases i <;> simp [fromOA, toOA, coordinateVector]

theorem toContinuous : Continuous toOA := by unfold toOA; fun_prop
theorem fromContinuous : Continuous fromOA := by unfold fromOA; fun_prop

theorem scaleAt (h t : ℝ) (p : Point3) :
    physicalScale h (1-t,toOA p) = scaleOA h t p.2 := by
  simp [physicalScale, SimilarityProfile.q, AxisymmetricFields.profilePoint, toOA,
    coordinateVector, scaleOA]

theorem energyAt (p : Point3) :
    AxisymmetricFields.radialEnergy (toOA p) = (radiusXY p.1)^2/2 := by
  simp [AxisymmetricFields.radialEnergy,toOA,coordinateVector,radiusXY,
    Real.sq_sqrt (show 0 ≤ p.1.1^2+p.1.2^2 by positivity)]

theorem velocityAt (C h t : ℝ) (p : Point3) (hp : 0 < radiusXY p.1) :
    fromOA (heatVec C h (1-t,toOA p)) = swirl3 (profile3 C h t) p := by
  rw [← thetaVelocity C h t p hp]
  unfold heatVec
  dsimp only
  rw [energyAt, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.sqrt_sq hp.le,
    sub_sub_cancel, amplitudeOA]
  ext <;> simp [fromOA,toOA,coordinateVector,theta] <;> ring
end WardShell
