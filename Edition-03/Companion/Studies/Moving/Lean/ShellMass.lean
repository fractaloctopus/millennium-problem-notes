import Cartesian
open Real Filter MeasureTheory
open scoped Topology
namespace WardShell

noncomputable def ringMass (B h t r : ℝ) := 2*π*r*(omegaR B h t (r^2)^2/2)
noncomputable def windowMass (B h a b v : ℝ) :=
  ∫ r in a*v..b*v, ringMass B h 1 r
noncomputable def rim (B h a b : ℝ) :=
  b * ringMass B h 1 b - a * ringMass B h 1 a
noncomputable def heightFactor (h : ℝ) := 2*((1/2:ℝ)^((1:ℝ)/2-h))
noncomputable def modelMass (B h a b t u : ℝ) :=
  heightFactor h * u^((1:ℝ)/2-h) * t^(-1-2*h) * windowMass B h a b (√(u/t))
noncomputable def actualMass (U : ℝ → Field3) (h a b t u : ℝ) :=
  ∫ p in cylinder (a*√u) (b*√u) (-width h u) (width h u), vortSq (U t) p / 2

theorem ringRegular (B h r : ℝ) (hp : 0 < h) (hr : 0 < r) :
    ContinuousAt (ringMass B h 1) r := by
  have d := (radialSpace B h 1 (r^2) hp (by norm_num) (by positivity)).1.continuousAt
  have c : ContinuousAt (fun x : ℝ => omegaR B h 1 (x^2)) r :=
    d.comp (f := fun x : ℝ => x^2) (by fun_prop)
  exact (show ContinuousAt (fun x : ℝ => 2*π*x) r by fun_prop).mul ((c.pow 2).div_const 2)

theorem windowData (B h a b : ℝ) (hc : 0 < B) (hp : 0 < h) (ha : 0 < a) (hb : a < b) :
    0 < windowMass B h a b 1 ∧ HasDerivAt (windowMass B h a b) (rim B h a b) 1 := by
  have c : ContinuousOn (ringMass B h 1) (Set.Ioi 0) :=
    fun r hr => (ringRegular B h r hp hr).continuousWithinAt
  have i : IntervalIntegrable (ringMass B h 1) volume a b := (c.mono (show Set.Icc a b ⊆ Set.Ioi 0 from fun _ hr => ha.trans_le hr.1)).intervalIntegrable_of_Icc hb.le
  constructor
  · unfold windowMass
    rw [mul_one,mul_one]
    apply intervalIntegral.intervalIntegral_pos_of_pos_on i _ hb
    intro r hr
    have rp := ha.trans hr.1
    have w := (radialSign B h 1 (r^2) hc hp (by norm_num) (by positivity)).1
    unfold ringMass
    exact mul_pos (by positivity) (div_pos (sq_pos_of_ne_zero w.ne) (by norm_num))
  · have bp := ha.trans hb
    have df := intervalIntegral.integral_hasFDerivAt i
      (c.stronglyMeasurableAtFilter isOpen_Ioi _ ha)
      (c.stronglyMeasurableAtFilter isOpen_Ioi _ bp)
      (ringRegular B h a hp ha) (ringRegular B h b hp bp)
    have l : HasDerivAt (fun x : ℝ => (a*x,b*x)) (a,b) 1 := by
      simpa using ((hasDerivAt_id' (1:ℝ)).const_mul a).prodMk ((hasDerivAt_id' (1:ℝ)).const_mul b)
    have m := df.comp_hasDerivAt_of_eq 1 l (by simp)
    simpa [windowMass,rim,Function.comp_def] using! m

theorem scaledRing (B h t x : ℝ) (ht : 0 < t) :
    √t * ringMass B h t (x*√t) = t^(-1-2*h) * ringMass B h 1 x := by
  have w : omegaR B h t ((x*√t)^2) = t^(-(h+1)) * omegaR B h 1 (x^2) := by
    unfold omegaR
    rw [mul_pow,Real.sq_sqrt ht.le,Real.mul_rpow (sq_nonneg x) ht.le,
      show 4*t/(x^2*t) = 4*1/x^2 by rw [mul_div_mul_right _ _ ht.ne',mul_one]]
    ring
  have p : t^(-1-2*h) = t * (t^(-(h+1)))^2 := by
    rw [sq,← Real.rpow_add ht,mul_comm t,← Real.rpow_add_one ht.ne']
    congr 1
    ring
  unfold ringMass
  rw [w,p]
  linear_combination (2*π*x*((t^(-(h+1))*omegaR B h 1 (x^2))^2/2)) * Real.sq_sqrt ht.le

theorem modelIntegral (B h a b t u : ℝ) (ht : 0 < t) (hu : 0 < u) :
    (2*width h u) * (∫ r in a*√u..b*√u, ringMass B h t r) = modelMass B h a b t u := by
  have e (r : ℝ) : r*√(u/t)*√t = r*√u := by
    rw [Real.sqrt_div hu.le,mul_assoc,div_mul_cancel₀ _ (by positivity)]
  have vol : 2*width h u = heightFactor h * u^((1:ℝ)/2-h) := by
    unfold width heightFactor
    rw [show u/2 = (1/2:ℝ)*u by ring,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) hu.le]
    ring
  unfold modelMass windowMass
  rw [vol,← e a,← e b,← intervalIntegral.smul_integral_comp_mul_right (ringMass B h t),
      smul_eq_mul,← intervalIntegral.integral_const_mul]
  simp_rw [scaledRing B h t _ ht]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem physicalMass (U : ℝ → Field3) (B h a b t u : ℝ)
    (hp : 0 < h) (ha : 0 < a) (hb : a < b) (ht : 0 < t) (hu : 0 < u)
    (e : ∀ p : Point3, closedShell h u a b p →
      U t =ᶠ[𝓝 p] swirl3 (swirlG B h t)) :
    actualMass U h a b t u = modelMass B h a b t u := by
  have h0 : 0 < a*√u := by positivity
  have hab := mul_le_mul_of_nonneg_right hb.le (Real.sqrt_nonneg u)
  have wh : 0 < width h u := by unfold width; positivity
  unfold actualMass
  rw [shellVolume _ _ _ _ h0 hab _ (fun r => omegaR B h t (r^2)^2/2) ?_]
  · rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le (by linarith),
      show width h u - -width h u = 2*width h u by ring]
    exact modelIntegral B h a b t u ht hu
  · intro p hm
    have r : radiusXY p.1 ∈ Set.Ioc (a*√u) (b*√u) := hm.1
    have z : p.2 ∈ Set.Ioc (-width h u) (width h u) := hm.2
    have eq := e p ⟨r.1.le,r.2,abs_le.mpr ⟨z.1.le,z.2⟩⟩
    have sr : (radiusXY p.1)^2 = p.1.1^2+p.1.2^2 := Real.sq_sqrt (by positivity)
    have pos : 0 < p.1.1^2+p.1.2^2 := by rw [← sr]; exact sq_pos_of_pos (h0.trans r.1)
    simp only [vortSq,curlLocal _ _ _ eq,swirlCurl,radialCurl B h t _ _ hp ht pos,sr]
    ring
end WardShell
