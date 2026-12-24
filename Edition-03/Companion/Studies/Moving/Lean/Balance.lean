import Cartesian
open Filter
open scoped Topology ContDiff
namespace WardShell

noncomputable def gradSq (f : Point3 → ℝ) (x : Point3) :=
  (deriv (fun a => f ((a,x.1.2),x.2)) x.1.1)^2 +
  (deriv (fun b => f ((x.1.1,b),x.2)) x.1.2)^2 +
  (deriv (fun c => f (x.1,c)) x.2)^2

noncomputable def dissipation (U : Field3) (x : Point3) :=
  gradSq (fun p => (curl3 U p).1.1) x + gradSq (fun p => (curl3 U p).1.2) x +
  gradSq (axialField U) x

theorem halfSecond (f : ℝ → ℝ) (x : ℝ) (hf : ContDiff ℝ ∞ f) :
    deriv (deriv (fun r => f r ^ 2 / 2)) x =
      (deriv f x)^2 + f x * deriv (deriv f) x := by
  have d := (contDiff_infty_iff_deriv.mp hf).1
  have d' := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf).2).1
  have e : deriv (fun r => f r ^ 2 / 2) = fun r => f r * deriv f r := by
    funext y
    refine (((d y).hasDerivAt.pow 2).div_const (2:ℝ)).deriv.trans ?_
    norm_num
    <;> ring
  rw [e]
  refine ((d x).hasDerivAt.mul (d' x).hasDerivAt).deriv.trans ?_
  ring

theorem lapHalf (f : Point3 → ℝ) (p : Point3) (h : ContDiff ℝ ∞ f) :
    lap3 (fun q => f q ^ 2 / 2) p = gradSq f p + f p * lap3 f p := by
  have dx := halfSecond (fun x => f ((x,p.1.2),p.2)) p.1.1 (h.comp (by fun_prop))
  have dy := halfSecond (fun y => f ((p.1.1,y),p.2)) p.1.2 (h.comp (by fun_prop))
  have dz := halfSecond (fun z => f (p.1,z)) p.2 (h.comp (by fun_prop))
  unfold lap3 gradSq
  rw [dx,dy,dz]
  simp only [Prod.mk.eta]
  <;> ring

theorem flatGrad (f : Point3 → ℝ) (p : Point3) (e : f =ᶠ[𝓝 p] (fun _ => 0)) :
    gradSq f p = 0 := by
  have aux (L : ℝ → Point3) (x : ℝ) (hx : L x = p) (hc : Continuous L) :
      deriv (fun r => f (L r)) x = 0 := by
    have t : Tendsto L (𝓝 x) (𝓝 p) := by rw [← hx]; exact hc.continuousAt.tendsto
    have m : (fun r => f (L r)) =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := e.comp_tendsto t
    rw [m.deriv_eq,deriv_const]
  unfold gradSq
  rw [aux (fun x => ((x,p.1.2),p.2)) p.1.1 rfl (by fun_prop),
    aux (fun y => ((p.1.1,y),p.2)) p.1.2 rfl (by fun_prop),
    aux (fun z => (p.1,z)) p.2 rfl (by fun_prop)]
  norm_num

theorem shellBalance (U : Field3) (x : Point3) (g : ℝ → ℝ)
    (h : ContDiff ℝ ∞ (axialField U)) (e : U =ᶠ[𝓝 x] swirl3 g) :
    lap3 (fun p => vortSq U p / 2) x =
      dissipation U x + axialField U x * lap3 (axialField U) x := by
  have n : ∀ᶠ p in 𝓝 x, curl3 U p = ((0,0),curlZ g p.1.1 p.1.2) := by
    filter_upwards [eventually_eventually_nhds.mpr e] with p hp
    exact (curlLocal _ _ _ hp).trans (swirlCurl g p)
  have l : (fun p => vortSq U p / 2) =ᶠ[𝓝 x] (fun p => axialField U p ^ 2 / 2) := by
    filter_upwards [n] with p hp
    simp [vortSq,axialField,hp]
  have a := flatGrad (fun p => (curl3 U p).1.1) x
    (n.mono (fun _ hp => congrArg (fun v : Point3 => v.1.1) hp))
  have b := flatGrad (fun p => (curl3 U p).1.2) x
    (n.mono (fun _ hp => congrArg (fun v : Point3 => v.1.2) hp))
  rw [lapLocal _ _ _ l,lapHalf _ _ h]
  simp [dissipation,a,b]
end WardShell
