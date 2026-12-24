import Candidate
import NavierStokes.PhysicalHeatCoordinates

open NavierStokes NavierStokes.ProblemStatement Filter
open scoped Topology
namespace WardShell

noncomputable def heatConstantOA (d : OutgoingTail.TailData) (R : ℝ) :=
  PhysicalHeatCoordinates.normalization d (R * Real.exp (HeatTailEdit.switchStart d))

theorem simplifyOA (d : OutgoingTail.TailData) (R : ℝ) (hr : 0 < R) :
    heatConstantOA d R = OutgoingTail.powerConstant d * R ^ ((1:ℝ)/2 + d.h) := by
  unfold heatConstantOA PhysicalHeatCoordinates.normalization HeatTailEdit.outgoingAmplitude
  rw [Real.mul_rpow hr.le (Real.exp_pos _).le, ← Real.exp_mul]
  unfold HeatTailEdit.exponent
  rw [show -(1 / 2 + d.h) * HeatTailEdit.switchStart d =
      -(HeatTailEdit.switchStart d * (1/2 + d.h)) by ring]
  rw [mul_mul_mul_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

theorem positiveOA (d : OutgoingTail.TailData) (R : ℝ) (hr : 0 < R) :
    0 < heatConstantOA d R := by
  rw [simplifyOA d R hr]
  exact mul_pos (OutgoingTail.powerConstant_pos d) (Real.rpow_pos_of_pos hr _)

theorem sameFieldOA (u v A D : VelocityField) (p : PressureField) (f : VelocityField) (K : Set Space)
    (cand : NavierStokesR3.ProblemStatement.CandidateProperties 1 u p f K)
    (d : OutgoingTail.TailData) (R X Q : ℝ) (hr : 0 < R)
    (hs : d.h < 1/100) (hx : 0 < X) (hq : 0 < Q)
    (dec : ∀ w : SpaceTime, w.1 < 1 → v w = SpatialCurl.spatialCurl A w + D w)
    (ex : exteriorOA d.h Q X (heatConstantOA d R) A D) (loc : agreeOA u v) :
    0 < heatConstantOA d R ∧
    Tendsto (fun t => Real.sqrt t * enstrophy (vortSq (pullOA u t))) (𝓝[>] (0:ℝ)) atTop := by
  have hc := positiveOA d R hr
  exact ⟨hc, candidateLimit u v A D p f K cand _ _ X Q d.h_pos hs hx hq hc dec ex loc⟩
end WardShell
