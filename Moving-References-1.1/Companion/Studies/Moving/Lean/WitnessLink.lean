import ProfileLink
import NavierStokes.NominalProfile

open NavierStokes NavierStokes.ProblemStatement Filter
open scoped Topology
namespace WardShell

noncomputable def nominalC {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F) : ℝ :=
  PhysicalHeatCoordinates.normalization F.data (OutgoingDilation.switchRadius F W.controls.radius)

theorem witnessPositive {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F) :
    0 < nominalC W :=
  (profileCoefficient F W.controls.radius W.controls.radius_pos).2

theorem witnessGrowth {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)
    (u v A D : VelocityField) (p : PressureField) (f : VelocityField) (K : Set Space)
    (cand : NavierStokesR3.ProblemStatement.CandidateProperties 1 u p f K)
    (X Q : ℝ) (hs : F.data.h < 1/100) (hx : 0 < X) (hq : 0 < Q)
    (dec : ∀ w : SpaceTime, w.1 < 1 → v w = SpatialCurl.spatialCurl A w + D w)
    (ex : exteriorOA F.data.h Q X (nominalC W) A D) (loc : agreeOA u v) :
    0 < nominalC W ∧
    Tendsto (fun t => Real.sqrt t * enstrophy (vortSq (pullOA u t))) (𝓝[>] (0:ℝ)) atTop := by
  exact profileGrowth u v A D p f K cand F W.controls.radius X Q W.controls.radius_pos
    hs hx hq dec loc ex
end WardShell
