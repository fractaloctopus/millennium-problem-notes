import ShellMass
open Real Filter
open scoped Topology
namespace WardShell

noncomputable def pref (h t : ℝ) :=
  heightFactor h * t^((1:ℝ)/2-h) * t^(-1-2*h) / t
noncomputable def pathRate (B h a b t m n : ℝ) :=
  pref h t * (((-1-2*h)*m + (1/2-h)*n)*windowMass B h a b 1 +
    (n-m)/2*rim B h a b)
noncomputable def interiorRate (B h a b t : ℝ) :=
  pref h t * ((1+2*h)*windowMass B h a b 1 + rim B h a b/2)
noncomputable def wallRate (B h a b t : ℝ) :=
  pref h t * (-(1/2-h)*windowMass B h a b 1 - rim B h a b/2)

theorem ratioSlope (X Y : ℝ → ℝ) (x t m n : ℝ) (p : 0 < t)
    (hx : X x = t) (hy : Y x = t) (f : HasDerivAt X m x) (g : HasDerivAt Y n x) :
    HasDerivAt (fun v => √(Y v / X v)) ((n-m)/(2*t)) x := by
  have d := g.div f (by rw [hx]; exact p.ne')
  have one : (Y / X) x = 1 := by simp [hy,hx,p.ne']
  have sq : HasDerivAt Real.sqrt (1/2) 1 := by
    have e : Real.sqrt = fun u : ℝ => u^((1:ℝ)/2) := funext Real.sqrt_eq_rpow
    rw [e]
    simpa using powerSlope (1/2) 1 (by norm_num)
  have k := sq.comp_of_eq x d one.symm
  rw [hx,hy] at k
  convert k using 1
  all_goals first | rfl | (field_simp)

theorem modelSlope (B h a b t : ℝ) (X Y : ℝ → ℝ) (x m n : ℝ) (p : 0 < t)
    (dw : HasDerivAt (windowMass B h a b) (rim B h a b) 1)
    (hx : X x = t) (hy : Y x = t) (f : HasDerivAt X m x) (g : HasDerivAt Y n x) :
    HasDerivAt (fun v => modelMass B h a b (X v) (Y v)) (pathRate B h a b t m n) x := by
  have ratio := ratioSlope X Y x t m n p hx hy f g
  have eq : √(Y x / X x) = 1 := by simp [hy,hx,p.ne']
  have w := dw.comp_of_eq x ratio eq.symm
  have d := ((powerSlope (1/2-h) t p).comp_of_eq x g hy.symm).const_mul (heightFactor h)
  have k := (powerSlope (-1-2*h) t p).comp_of_eq x f hx.symm
  have result := (d.mul k).mul w
  simp only [Pi.mul_apply,Function.comp_apply,hx,hy,div_self p.ne',Real.sqrt_one] at result
  convert result using 1
  all_goals try rfl
  unfold pathRate pref
  field_simp
  <;> ring

theorem actualSlope (U : ℝ → Field3) (B h a b t : ℝ) (X Y : ℝ → ℝ)
    (x m n : ℝ) (p : 0 < t) (dw : HasDerivAt (windowMass B h a b) (rim B h a b) 1)
    (near : ∀ᶠ z : ℝ × ℝ in 𝓝 (t,t), actualMass U h a b z.1 z.2 = modelMass B h a b z.1 z.2)
    (hx : X x = t) (hy : Y x = t) (f : HasDerivAt X m x) (g : HasDerivAt Y n x) :
    HasDerivAt (fun v => actualMass U h a b (X v) (Y v)) (pathRate B h a b t m n) x := by
  apply (modelSlope B h a b t X Y x m n p dw hx hy f g).congr_of_eventuallyEq
  have tend : Tendsto (fun v => (X v,Y v)) (𝓝 x) (𝓝 (t,t)) := by
    simpa only [hx,hy] using (f.continuousAt.tendsto.prodMk_nhds g.continuousAt.tendsto)
  exact tend.eventually near

theorem transport (U : ℝ → Field3) (B h a b t : ℝ)
    (hc : 0 < B) (hp : 0 < h) (ha : 0 < a) (hb : a < b) (p : 0 < t)
    (near : ∀ᶠ z : ℝ × ℝ in 𝓝 (t,t), actualMass U h a b z.1 z.2 = modelMass B h a b z.1 z.2) :
    let M := actualMass U h a b t t
    let I := interiorRate B h a b t
    let W := wallRate B h a b t
    0 < M ∧ 0 < I + W ∧ I + W = (1/2+3*h)*M/t ∧
    HasDerivAt (fun v => actualMass U h a b (1-v) t) I (1-t) ∧
    HasDerivAt (fun v => actualMass U h a b t (1-v)) W (1-t) ∧
    HasDerivAt (fun v => actualMass U h a b (1-v) (1-v)) (I+W) (1-t) := by
  obtain ⟨pos,dw⟩ := windowData B h a b hc hp ha hb
  have e : actualMass U h a b t t = modelMass B h a b t t := near.self_of_nhds
  have mass : 0 < actualMass U h a b t t := by
    rw [e]
    unfold modelMass heightFactor
    rw [div_self p.ne',Real.sqrt_one]
    positivity
  have sum : interiorRate B h a b t + wallRate B h a b t =
      (1/2+3*h)*actualMass U h a b t t/t := by
    rw [e]
    unfold interiorRate wallRate pref modelMass
    rw [div_self p.ne',Real.sqrt_one]
    ring
  have d : HasDerivAt (fun v : ℝ => 1-v) (-1) (1-t) := (hasDerivAt_id' (1-t)).const_sub 1
  have c := hasDerivAt_const (1-t) t
  have r := sub_sub_cancel (1:ℝ) t
  refine ⟨mass,by rw [sum]; positivity,sum,?_,?_,?_⟩
  · have z := actualSlope U B h a b t (fun v => 1-v) (fun _ => t) (1-t) (-1) 0 p dw near r rfl d c
    convert z using 1
    all_goals first | rfl | (unfold interiorRate pathRate; ring)
  · have z := actualSlope U B h a b t (fun _ => t) (fun v => 1-v) (1-t) 0 (-1) p dw near rfl r c d
    convert z using 1
    all_goals first | rfl | (unfold wallRate pathRate; ring)
  · have z := actualSlope U B h a b t (fun v => 1-v) (fun v => 1-v) (1-t) (-1) (-1) p dw near r r d d
    convert z using 1
    all_goals first | rfl | (unfold interiorRate wallRate pathRate; ring)
end WardShell
