import Link
import NavierStokes.R3.ProblemStatement

open NavierStokes NavierStokes.ProblemStatement Filter
open scoped Topology ContDiff
namespace WardShell

theorem curlContinuousOA (U : Point3 → Point3) (hu : ContDiff ℝ ∞ U) : Continuous (curl3 U) := by
  have part (f : Point3 → ℝ → ℝ) (g : Point3 → ℝ)
      (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hg : ContDiff ℝ 0 g) :
      Continuous (fun x => deriv (f x) (g x)) := by
    have der := ContDiff.fderiv (f := f) hf hg (by simp)
    exact der.continuous.clm_apply continuous_const
  unfold curl3
  refine Continuous.prodMk (Continuous.prodMk (Continuous.sub ?_ ?_)
    (Continuous.sub ?_ ?_)) (Continuous.sub ?_ ?_)
  all_goals
    apply part
    · unfold Function.uncurry
      fun_prop
    · fun_prop

theorem regularOA (u : VelocityField) (p : PressureField) (f : VelocityField) (K : Set Space)
    (candidate : NavierStokesR3.ProblemStatement.CandidateProperties 1 u p f K) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Continuous (curl3 (pullOA u t)) ∧ HasCompactSupport (pullOA u t) := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with t ht ht1
  change 0 < t at ht
  change t < 1 at ht1
  have it : 1-t ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  constructor
  · apply curlContinuousOA
    have g : ContDiff ℝ ∞ (fun x : Space => u (1-t,x)) := by
      apply contDiff_iff_contDiffAt.mpr
      intro x
      exact (smooth_at_interior candidate.velocity_smooth it x).comp x
        (f := fun y : Space => (1-t,y)) (by fun_prop)
    have d : ContDiff ℝ ∞ toOA := by unfold toOA; fun_prop
    have b : ContDiff ℝ ∞ fromOA := by
      exact (((AxisymmetricFields.projection 0).contDiff.prodMk
        (AxisymmetricFields.projection 1).contDiff).prodMk (AxisymmetricFields.projection 2).contDiff)
    exact b.comp (g.comp d)
  · apply HasCompactSupport.of_support_subset_isCompact (candidate.support_compact.image fromContinuous)
    intro x hx
    refine ⟨toOA x,candidate.velocity_support _ ⟨it.1.le,it.2⟩ ?_,spaceOA x⟩
    apply subset_tsupport
    intro z
    apply hx
    unfold pullOA
    change u (1-t,toOA x) = 0 at z
    rw [z]
    simp [fromOA]

theorem candidateLimit (u v A D : VelocityField) (p : PressureField) (f : VelocityField) (K : Set Space)
    (candidate : NavierStokesR3.ProblemStatement.CandidateProperties 1 u p f K)
    (c h X Q : ℝ) (hp : 0 < h) (hh : h < 1/100) (hx : 0 < X) (hq : 0 < Q) (hc : 0 < c)
    (dec : ∀ w : SpaceTime, w.1 < 1 → v w = SpatialCurl.spatialCurl A w + D w)
    (ex : exteriorOA h Q X c A D) (loc : agreeOA u v) :
    Tendsto (fun t => Real.sqrt t * enstrophy (vortSq (pullOA u t))) (𝓝[>] (0:ℝ)) atTop := by
  let a := Real.sqrt (4*X) + 1
  have ha : 0 < a := by unfold a; positivity
  have far : 4*X < a^2 := by
    unfold a
    nlinarith [Real.sq_sqrt (show 0 ≤ 4*X by positivity), Real.sqrt_nonneg (4*X)]
  exact limitOA u v A D c h X Q a (a+1) hp hh hx hq ha far dec ex loc hc
    (by linarith) (regularOA u p f K candidate)
end WardShell
