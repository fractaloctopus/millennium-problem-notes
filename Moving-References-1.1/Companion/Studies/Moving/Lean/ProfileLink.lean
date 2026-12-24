import SameField
import NavierStokes.OutgoingDilation

open NavierStokes NavierStokes.ProblemStatement Filter
open scoped Topology
namespace WardShell

theorem profileCoefficient (F : OutgoingProfile.Profile) (R : ℝ) (hr : 0 < R) :
    let C := PhysicalHeatCoordinates.normalization F.data (OutgoingDilation.switchRadius F R)
    C = OutgoingTail.powerConstant F.data * R ^ ((1:ℝ)/2 + F.data.h) ∧ 0 < C := by
  exact ⟨simplifyOA F.data R hr, positiveOA F.data R hr⟩

theorem profileGrowth (u v A D : VelocityField) (p : PressureField) (f : VelocityField) (K : Set Space)
    (cand : NavierStokesR3.ProblemStatement.CandidateProperties 1 u p f K)
    (F : OutgoingProfile.Profile) (R X Q : ℝ) (hr : 0 < R)
    (hs : F.data.h < 1/100) (hx : 0 < X) (hq : 0 < Q)
    (dec : ∀ w : SpaceTime, w.1 < 1 → v w = SpatialCurl.spatialCurl A w + D w)
    (loc : agreeOA u v) :
    let C := PhysicalHeatCoordinates.normalization F.data (OutgoingDilation.switchRadius F R)
    exteriorOA F.data.h Q X C A D → 0 < C ∧
    Tendsto (fun t => Real.sqrt t * enstrophy (vortSq (pullOA u t))) (𝓝[>] (0:ℝ)) atTop := by
  intro C ex
  exact sameFieldOA u v A D p f K cand F.data R X Q hr hs hx hq dec ex loc
end WardShell
