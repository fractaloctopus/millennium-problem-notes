import Radial
open Filter
open scoped Topology
namespace WardShell
noncomputable def lap3 (F : Point3 → ℝ) (p : Point3) :=
  deriv (deriv (fun x => F ((x,p.1.2),p.2))) p.1.1 +
  deriv (deriv (fun y => F ((p.1.1,y),p.2))) p.1.2 +
  deriv (deriv (fun z => F (p.1,z))) p.2
noncomputable def axialField (U : Field3) (p : Point3) := (curl3 U p).2
noncomputable def squareRadius (p : Point3) := p.1.1^2+p.1.2^2

theorem axisSecond (B h t x c : ℝ) (hp : 0 < h) (ht : 0 < t) (hs : 0 < x^2+c) :
    let s := x^2+c
    deriv (deriv (fun r => omegaR B h t (r^2+c))) x =
      2*fluxR B h t s/s + 4*x^2*((rateR B h t s/4*s-fluxR B h t s)/s^2) := by
  let R := fun r : ℝ => r^2+c
  have dr (r : ℝ) : HasDerivAt R (2*r) r := by
    simpa [R] using (hasDerivAt_pow 2 r).add_const c
  have hx : 0 < R x := hs
  have near : deriv (fun r => omegaR B h t (R r)) =ᶠ[𝓝 x]
      (fun r => fluxR B h t (R r) / R r * (2*r)) := by
    filter_upwards [(dr x).continuousAt.eventually (lt_mem_nhds hx)] with r hr
    exact (((radialSpace B h t (R r) hp ht hr).1).comp r (dr r)).deriv
  have d := ((radialSpace B h t (R x) hp ht hx).2.div (hasDerivAt_id' (R x)) hx.ne').comp x (dr x)
  have a := d.mul ((hasDerivAt_id' x).const_mul 2)
  change deriv (deriv (fun r => omegaR B h t (R r))) x = _
  rw [near.deriv_eq]
  refine a.deriv.trans ?_
  simp only [R,Function.comp_apply,Pi.div_apply]
  ring

theorem radialLap (B h t : ℝ) (p : Point3) (hp : 0 < h) (ht : 0 < t)
    (hs : 0 < squareRadius p) :
    lap3 (fun q => omegaR B h t (squareRadius q)) p = rateR B h t (squareRadius p) := by
  rcases p with ⟨⟨x,y⟩,z⟩
  change 0 < x^2+y^2 at hs
  have dx := axisSecond B h t x (y^2) hp ht hs
  have dy := axisSecond B h t y (x^2) hp ht (by rwa [add_comm])
  dsimp only at dx dy
  rw [add_comm (y^2) (x^2)] at dy
  have e : (fun r : ℝ => omegaR B h t (x^2+r^2)) =
      (fun r : ℝ => omegaR B h t (r^2+x^2)) := by funext r; rw [add_comm]
  unfold lap3 squareRadius
  try dsimp only
  rw [dx,e,dy]
  have zz : deriv (fun _ : ℝ => omegaR B h t (x^2+y^2)) = (fun _ : ℝ => 0) := by funext u; simp
  rw [zz,deriv_const,add_zero]
  field_simp
  <;> ring

theorem lapLocal (F G : Point3 → ℝ) (p : Point3) (e : F =ᶠ[𝓝 p] G) :
    lap3 F p = lap3 G p := by
  have aux (L : ℝ → Point3) (x : ℝ) (hx : L x = p) (hc : Continuous L) :
      deriv (deriv (fun r => F (L r))) x = deriv (deriv (fun r => G (L r))) x := by
    have t : Tendsto L (𝓝 x) (𝓝 p) := by rw [← hx]; exact hc.continuousAt.tendsto
    have n := e.comp_tendsto t
    exact (show deriv (F ∘ L) =ᶠ[𝓝 x] deriv (G ∘ L) from
      (eventually_eventually_nhds.mpr n).mono (fun _ h => Filter.EventuallyEq.deriv_eq h)).deriv_eq
  unfold lap3
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (aux (fun x => ((x,p.1.2),p.2)) p.1.1 rfl (by fun_prop))
    (aux (fun y => ((p.1.1,y),p.2)) p.1.2 rfl (by fun_prop)))
    (aux (fun z => (p.1,z)) p.2 rfl (by fun_prop))

theorem fixedPoint (V : ℝ → Field3) (B h t : ℝ) (p : Point3)
    (hb : 0 < B) (hp : 0 < h) (ht : 0 < t) (hs : 0 < squareRadius p)
    (near : ∀ᶠ r in 𝓝 t, V r =ᶠ[𝓝 p] swirl3 (swirlG B h r)) :
    let w := axialField (V t) p
    let L := lap3 (axialField (V t)) p
    w < 0 ∧ L < 0 ∧
    HasDerivAt (fun u => axialField (V (1-u)) p) L (1-t) ∧
    HasDerivAt (fun u => vortSq (V (1-u)) p) (2*w*L) (1-t) ∧
    0 < 2*w*L := by
  have aux (r : ℝ) (hr : 0 < r) (x : Point3) (hx : 0 < squareRadius x)
      (e : V r =ᶠ[𝓝 x] swirl3 (swirlG B h r)) :
      curl3 (V r) x = ((0,0),omegaR B h r (squareRadius x)) := by
    rw [curlLocal _ _ _ e,swirlCurl,radialCurl B h r _ _ hp hr hx]
    rfl
  have eq : axialField (V t) =ᶠ[𝓝 p] (fun x => omegaR B h t (squareRadius x)) := by
    have c : ContinuousAt squareRadius p := by unfold squareRadius; fun_prop
    filter_upwards [eventually_eventually_nhds.mpr near.self_of_nhds,
      c.eventually (lt_mem_nhds hs)] with x ex hx
    exact congrArg Prod.snd (aux t ht x hx ex)
  have l := (lapLocal _ _ p eq).trans (radialLap B h t p hp ht hs)
  have m : Tendsto (fun u : ℝ => 1-u) (𝓝 (1-t)) (𝓝 t) := by
    simpa only [sub_sub_cancel] using
      (show ContinuousAt (fun u : ℝ => 1-u) (1-t) by fun_prop).tendsto
  have n : ∀ᶠ u in 𝓝 (1-t), curl3 (V (1-u)) p =
      ((0,0),omegaR B h (1-u) (squareRadius p)) := by
    filter_upwards [m.eventually near,m.eventually (lt_mem_nhds ht)] with u hu hv
    exact aux _ hv p hs hu
  have d := radialTime B h t _ hp ht hs
  have neg := radialSign B h t _ hb hp ht hs
  dsimp only
  rw [eq.eq_of_nhds,l]
  refine ⟨neg.1,neg.2,d.congr_of_eventuallyEq ?_,?_,
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) neg.1) neg.2⟩
  · filter_upwards [n] with u hu
    exact congrArg Prod.snd hu
  · have sq := d.mul d
    simp only [sub_sub_cancel] at sq
    have e : (fun u => vortSq (V (1-u)) p) =ᶠ[𝓝 (1-t)]
        (fun u => omegaR B h (1-u) (squareRadius p) * omegaR B h (1-u) (squareRadius p)) := by
      filter_upwards [n] with u hu
      simp [vortSq,hu,pow_two]
    have sq' := sq.congr_of_eventuallyEq e
    rw [show 2*omegaR B h t (squareRadius p)*rateR B h t (squareRadius p) =
        rateR B h t (squareRadius p)*omegaR B h t (squareRadius p) +
        omegaR B h t (squareRadius p)*rateR B h t (squareRadius p) by ring]
    exact sq'
end WardShell
