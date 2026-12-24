
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Real Filter MeasureTheory
open scoped Topology
namespace WardShell

noncomputable def ux (g : ℝ → ℝ) (x y : ℝ) := -y * g (x^2+y^2)
noncomputable def uy (g : ℝ → ℝ) (x y : ℝ) := x * g (x^2+y^2)
noncomputable def curlZ (g : ℝ → ℝ) (x y : ℝ) :=
  deriv (fun u => uy g u y) x - deriv (fun v => ux g x v) y
noncomputable def circ (g : ℝ → ℝ) (r : ℝ) :=
  ∫ t in (0:ℝ)..2*π, ux g (r*cos t) (r*sin t) * deriv (fun s => r*cos s) t +
    uy g (r*cos t) (r*sin t) * deriv (fun s => r*sin s) t
noncomputable def ann (a b : ℝ) :=
  (volume.restrict (Set.Ioc a b)).withDensity (fun r => ENNReal.ofReal (2*π*r))

noncomputable def radiusXY (p : ℝ × ℝ) := Real.sqrt (p.1^2+p.2^2)
noncomputable def band (a b : ℝ) := radiusXY ⁻¹' Set.Ioc a b
noncomputable def cylinder (a b l u : ℝ) := Set.prod (band a b) (Set.Ioc l u)
noncomputable def enstrophy (D : (ℝ × ℝ) × ℝ → ℝ) := (∫ p, D p)/2

noncomputable def density (h x z v : ℝ) :=
  Real.exp (-v) * v^h * (x + z*v)^(-h)
noncomputable def moment (h x z : ℝ) :=
  (1 / Real.Gamma (1+h)) * ∫ v in Set.Ioi (0:ℝ), density h x z v
noncomputable def heat (h z : ℝ) := moment h 1 z
noncomputable def swirlG (B h t s : ℝ) :=
  B * s^(-h) * heat h (4*t/s) / s
noncomputable def gapCoeff (B h a b : ℝ) :=
  2*π*B*(moment h (a^2) 4 - moment h (b^2) 4)

abbrev Point3 := (ℝ × ℝ) × ℝ
abbrev Field3 := Point3 → Point3

noncomputable def curl3 (U : Field3) (p : Point3) : Point3 :=
  ((deriv (fun y => (U ((p.1.1,y),p.2)).2) p.1.2 -
      deriv (fun z => (U (p.1,z)).1.2) p.2,
    deriv (fun z => (U (p.1,z)).1.1) p.2 -
      deriv (fun x => (U ((x,p.1.2),p.2)).2) p.1.1),
    deriv (fun x => (U ((x,p.1.2),p.2)).1.2) p.1.1 -
      deriv (fun y => (U ((p.1.1,y),p.2)).1.1) p.1.2)

noncomputable def vortSq (U : Field3) (p : Point3) :=
  (curl3 U p).1.1^2 + (curl3 U p).1.2^2 + (curl3 U p).2^2

noncomputable def swirl3 (g : ℝ → ℝ) (p : Point3) : Point3 :=
  ((ux g p.1.1 p.1.2, uy g p.1.1 p.1.2), 0)

noncomputable def theta (p : Point3) : Point3 :=
  ((-p.1.2 / radiusXY p.1, p.1.1 / radiusXY p.1), 0)

noncomputable def localized (A : Field3) (B χ : Point3 → ℝ) (p : Point3) : Point3 :=
  curl3 (fun x => χ x • A x) p + (χ p * B p) • theta p

noncomputable def sourceK (c h t r : ℝ) :=
  c*(r^2/2)^(-((1:ℝ)/2+h))*heat h (2*t/(r^2/2))

noncomputable def profile3 (c h t : ℝ) :=
  swirlG (2^((1:ℝ)/2+h)*c) h t

def exteriorData (A : Field3) (B : Point3 → ℝ) (q : ℝ → ℝ) (c h t X Q : ℝ) : Prop :=
  ∀ p : Point3, 0 < q p.2 → q p.2 < Q → X ≤ (radiusXY p.1)^2/(2*q p.2) →
    A p = 0 ∧ B p = sourceK c h t (radiusXY p.1)

def coordinates (q : ℝ → ℝ) (h t : ℝ) : Prop :=
  Continuous q ∧ ∀ z : ℝ, 0 < q z ∧ ∃ e : ℝ,
    z = (q z)^((1:ℝ)/2-h)*e ∧ t = q z*(1-e^2)

def plateau (χ : Point3 → ℝ) (R Z : ℝ) : Prop :=
  ∀ p : Point3, radiusXY p.1 < R → |p.2| < Z → χ p = 1

noncomputable def width (h t : ℝ) := (t/2)^((1:ℝ)/2-h)

def closedShell (h t a b : ℝ) (p : Point3) : Prop :=
  a*Real.sqrt t ≤ radiusXY p.1 ∧ radiusXY p.1 ≤ b*Real.sqrt t ∧ |p.2| ≤ width h t

def sourceSlices (U : ℝ → Field3) (c h X Q R Z : ℝ) : Prop :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ (A : Field3) (B χ : Point3 → ℝ) (q : ℝ → ℝ),
    coordinates q h t ∧ exteriorData A B q c h t X Q ∧ plateau χ R Z ∧
    U t = localized A B χ
theorem axial (t q d z e : ℝ) (ht : 0 < t) (hd : 0 ≤ d)
    (hq : t ≤ q) (hz : z = q ^ d * e) (hs : |z| ≤ t ^ d / 2)
    (he : t = q * (1 - e ^ 2)) : q ≤ 2*t := by
  have qp := ht.trans_le hq
  have a := Real.rpow_le_rpow ht.le hq hd
  rw [hz, abs_mul, abs_of_pos (Real.rpow_pos_of_pos qp d)] at hs
  have b : |e| ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos qp d)
    linarith
  have c : e^2 ≤ 1/4 := by nlinarith [sq_abs e, abs_nonneg e]
  nlinarith [mul_le_mul_of_nonneg_left c qp.le]

theorem outside (t q r R X : ℝ) (ht : 0 < t) (hq : 0 < q) (hX : 0 < X)
    (hq2 : q ≤ 2*t) (hR : 4*X < R^2) (hr : R^2*t ≤ r^2) :
    X < r^2 / (2*q) := by
  apply (lt_div_iff₀ (by positivity : 0 < 2*q)).2
  nlinarith [mul_lt_mul_of_pos_right hR ht, mul_le_mul_of_nonneg_left hq2 hX.le]

theorem radial (t v h r : ℝ) (hr : 0 < r) (ht : 0 < t) (hv : 0 < v) :
    HasDerivAt (fun x : ℝ => (x^2 + 4*t*v) ^ (-h))
      (-2*h*r*(r^2+4*t*v)^(-h-1)) r := by
  have a : HasDerivAt (fun x : ℝ => x^2 + 4*t*v) (2*r) r := by
    simpa using ((hasDerivAt_pow 2 r).add_const (4*t*v))
  have b := a.rpow_const (p := -h) (Or.inl (by dsimp; positivity))
  convert b using 1
  ring

theorem timeCurl (t v h r : ℝ) (ht : 0 < 1-t) (hv : 0 < v) :
    HasDerivAt (fun s : ℝ => (-2*h)*(r^2+4*(1-s)*v)^(-h-1))
      ((-8*h*(h+1)*v)*(r^2+4*(1-t)*v)^(-h-1-1)) t := by
  have a : HasDerivAt (fun s : ℝ => r^2+4*(1-s)*v) (-4*v) t := by
    convert ((((hasDerivAt_id' t).const_sub 1).const_mul 4).mul_const v).const_add (r^2) using 1
    all_goals try rfl
    ring
  have b := (a.rpow_const (p := -h-1) (Or.inl (by dsimp; positivity))).const_mul (-2*h)
  convert b using 1
  all_goals try rfl
  ring

theorem signs (h B G I : ℝ) (hh : 0 < h) (hb : 0 < B) (hg : 0 < G) (hi : 0 < I) :
    (-2*h*B*G < 0) ∧ (-8*h*(1+h)*B*I < 0) ∧
    0 < (-2*h*B*G)*(-8*h*(1+h)*B*I) := by
  have a : -2*h*B*G < 0 := by rw [neg_mul, neg_mul, neg_mul]; exact neg_neg_of_pos (by positivity)
  have b : -8*h*(1+h)*B*I < 0 := by rw [neg_mul, neg_mul, neg_mul, neg_mul]; exact neg_neg_of_pos (by positivity)
  exact ⟨a,b,mul_pos_of_neg_of_neg a b⟩

theorem edgeGap (x y h : ℝ) (hx : 0 < x) (hy : x < y) (hh : 0 < h) :
    0 < x ^ (-h) - y ^ (-h) := by
  rw [Real.rpow_neg hx.le, Real.rpow_neg (hx.trans hy).le]
  apply sub_pos.mpr
  exact (inv_lt_inv₀ (Real.rpow_pos_of_pos (hx.trans hy) h) (Real.rpow_pos_of_pos hx h)).2 (Real.rpow_lt_rpow hx.le hy hh)

theorem scales (t h : ℝ) (ht : 0 < t) :
    (t ^ ((3:ℝ)/2-h) * (t ^ (-(1:ℝ)/2-h))^2 = t ^ ((1:ℝ)/2-3*h)) ∧
    (t ^ ((3:ℝ)/2-h) * (t ^ (-1-h))^2 = t ^ (-(1:ℝ)/2-3*h)) := by
  constructor <;> rw [sq, ← Real.rpow_add ht, ← Real.rpow_add ht] <;> congr 1 <;> ring

theorem normalized (t h : ℝ) (ht : 0 < t) :
    Real.sqrt t * t ^ (-(1:ℝ)/2-3*h) = t ^ (-3*h) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht]
  congr 1
  ring

theorem divergence (h c : ℝ) (Z : ℝ → ℝ) (hh : 0 < h) (hc : 0 < c)
    (hz : ∀ᶠ t in 𝓝[>] (0 : ℝ), c * t ^ (-(1:ℝ)/2-3*h) ≤ Z t) :
    Tendsto (fun t => Real.sqrt t * Z t) (𝓝[>] (0 : ℝ)) atTop := by
  have a := tendsto_rpow_neg_nhdsGT_zero (show -3*h < 0 by linarith)
  apply tendsto_atTop_mono' _ _ (a.const_mul_atTop hc)
  filter_upwards [hz, self_mem_nhdsWithin] with t hZ ht
  change 0 < t at ht
  calc
    c * t ^ (-3*h) = Real.sqrt t * (c * t ^ (-(1:ℝ)/2-3*h)) := by
      rw [← normalized t h ht]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hZ (Real.sqrt_nonneg _)

theorem fullHeight (t q d z e : ℝ) (ht : 0 < t) (hd : 1/4 ≤ d)
    (hz : z = q ^ d * e) (hs : |z| ≤ (t/2) ^ d)
    (he : t = q * (1 - e ^ 2)) : q ≤ 2*t := by
  by_contra! hq
  have qp : 0 < q := by linarith
  have ep : 1/2 < e^2 := by
    apply lt_of_mul_lt_mul_left _ qp.le
    linarith
  have k : 2 ≤ ((4:ℝ)^d)^2 := by
    calc
      (2:ℝ) = 4 ^ ((1:ℝ)/2) := by rw [← Real.sqrt_eq_rpow, show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
      _ ≤ 4 ^ (d * (↑(2:ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
      _ = _ := Real.rpow_mul_natCast (by norm_num) d 2
  have a : (4:ℝ)^d * (t/2)^d ≤ q^d := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity : 0 ≤ t/2)]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  have b : 2*((t/2)^d)^2 ≤ (q^d)^2 := by
    have j := pow_le_pow_left₀ (by positivity) a 2
    rw [mul_pow] at j
    exact (mul_le_mul_of_nonneg_right k (sq_nonneg _)).trans j
  have c := pow_le_pow_left₀ (abs_nonneg z) hs 2
  rw [sq_abs, hz, mul_pow] at c
  nlinarith [mul_lt_mul_of_pos_left ep (show 0 < (q^d)^2 by positivity)]

theorem sectionBound {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) (A F : ℝ) (ha : 0 < A) (area : μ.real Set.univ = A)
    (hf : Integrable f μ) (hs : Integrable (fun x => f x ^ 2) μ)
    (flux : (∫ x, f x ∂μ) = F) :
    F^2 / A ≤ ∫ x, f x ^ 2 ∂μ := by
  have m : (∫ x, (2*A*F)*f x ∂μ) ≤ ∫ x, A^2 * (f x)^2 + F^2 ∂μ := by
    apply integral_mono (hf.const_mul _) ((hs.const_mul _).add (integrable_const _))
    intro x
    change (2*A*F)*f x ≤ A^2 * (f x)^2 + F^2
    nlinarith [sq_nonneg (A*f x-F)]
  rw [integral_const_mul, flux, integral_add (hs.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, area, smul_eq_mul] at m
  apply (div_le_iff₀ ha).2
  apply le_of_mul_le_mul_left _ ha
  linarith

theorem stackedBound {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (w : β → α → ℝ) (A H F : ℝ) (ha : 0 < A) (area : μ.real Set.univ = A)
    (height : ν.real Set.univ = H)
    (hf : ∀ z, Integrable (w z) μ) (hs : ∀ z, Integrable (fun x => w z x ^ 2) μ)
    (flux : ∀ z, (∫ x, w z x ∂μ) = F)
    (hi : Integrable (fun z => ∫ x, w z x ^ 2 ∂μ) ν) :
    H * F^2 / (2*A) ≤ (∫ z, (∫ x, w z x ^ 2 ∂μ) ∂ν) / 2 := by
  have m : (∫ _ : β, F^2 / A ∂ν) ≤ ∫ z, (∫ x, w z x ^ 2 ∂μ) ∂ν := by
    apply integral_mono (integrable_const _) hi
    intro z
    exact sectionBound μ (w z) A F ha area (hf z) (hs z) (flux z)
  rw [integral_const, height, smul_eq_mul] at m
  rw [show H*F^2/(2*A) = H*(F^2/A)/2 by ring]
  exact div_le_div_of_nonneg_right m (by norm_num)

theorem shellBound {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (w : β → α → ℝ) (A H F t h : ℝ) (ha : 0 < A) (ht : 0 < t)
    (area : μ.real Set.univ = A*t) (height : ν.real Set.univ = H*t^((1:ℝ)/2-h))
    (hf : ∀ z, Integrable (w z) μ) (hs : ∀ z, Integrable (fun x => w z x ^ 2) μ)
    (flux : ∀ z, (∫ x, w z x ∂μ) = -F*t^(-h))
    (hi : Integrable (fun z => ∫ x, w z x ^ 2 ∂μ) ν) :
    H*F^2/(2*A)*t^(-(1:ℝ)/2-3*h) ≤ (∫ z, (∫ x, w z x ^ 2 ∂μ) ∂ν) / 2 := by
  refine le_trans (le_of_eq ?_) (stackedBound μ ν w _ _ _ (mul_pos ha ht) area height hf hs flux hi)
  have e : t^(-(1:ℝ)/2-3*h) * t = t^((1:ℝ)/2-h) * (t^(-h))^2 := by
    rw [sq, ← Real.rpow_add ht, ← Real.rpow_add ht, ← Real.rpow_add_one ht.ne']
    congr 1
    ring
  rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (2*A*H*F^2) * e

theorem cartesian (g : ℝ → ℝ) (x y : ℝ) (hg : DifferentiableAt ℝ g (x^2+y^2)) :
    curlZ g x y = 2*g (x^2+y^2) + 2*(x^2+y^2)*deriv g (x^2+y^2) := by
  have dx := (hasDerivAt_id' x).mul (hg.hasDerivAt.comp (h := fun u : ℝ => u^2+y^2) x ((hasDerivAt_pow 2 x).add_const (y^2)))
  have dy := (hasDerivAt_id' y).neg.mul (hg.hasDerivAt.comp (h := fun v : ℝ => x^2+v^2) y ((hasDerivAt_pow 2 y).const_add (x^2)))
  unfold curlZ ux uy
  simp only [Function.comp_def, Pi.mul_def, Pi.neg_def] at dx dy
  rw [dx.deriv, dy.deriv]
  ring

theorem circle (g : ℝ → ℝ) (r : ℝ) :
    circ g r = 2*π*r^2*g (r^2) := by
  unfold circ
  trans ∫ _ in (0:ℝ)..2*π, r^2*g (r^2)
  · apply intervalIntegral.integral_congr
    intro t _
    dsimp only [ux, uy]
    rw [((Real.hasDerivAt_cos t).const_mul r).deriv, ((Real.hasDerivAt_sin t).const_mul r).deriv]
    have e : (r*cos t)^2+(r*sin t)^2 = r^2 := by
      rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
    rw [e]
    linear_combination (g (r^2)) * e
  · rw [intervalIntegral.integral_const, smul_eq_mul]
    ring

theorem radialFlux (g : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hg : ∀ r ∈ Set.Icc a b, DifferentiableAt ℝ g (r^2))
    (hi : IntervalIntegrable (fun r => 2*π*r*curlZ g r 0) volume a b) :
    (∫ r in a..b, 2*π*r*curlZ g r 0) = circ g b - circ g a := by
  rw [circle, circle]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r : ℝ => 2*π*r^2*g (r^2)) ?_ hi
  rw [Set.uIcc_of_le hab]
  intro r hr
  have h := hg r hr
  have p := ((hasDerivAt_pow 2 r).const_mul (2*π)).mul (h.hasDerivAt.comp (h := fun x : ℝ => x^2) r (hasDerivAt_pow 2 r))
  rw [cartesian g r 0 (by simpa using h)]
  simp only [Pi.mul_def, Function.comp_def] at p
  
  convert p using 1
  all_goals try rfl
  simp
  ring

theorem polar (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (w : ℝ → ℝ) :
    (∫ r, w r ∂ann a b) = ∫ r in a..b, 2*π*r*w r := by
  unfold ann
  rw [integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (Filter.Eventually.of_forall (fun r => ENNReal.ofReal_lt_top)), intervalIntegral.integral_of_le hab]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have h := ha.trans hr.1
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

theorem annulusFlux (g : ℝ → ℝ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hg : ∀ r ∈ Set.Icc a b, DifferentiableAt ℝ g (r^2))
    (hi : IntervalIntegrable (fun r => 2*π*r*curlZ g r 0) volume a b) :
    (∫ r, curlZ g r 0 ∂ann a b) = circ g b - circ g a := by
  rw [polar a b ha hab]
  exact radialFlux g a b hab hg hi

theorem swirlBound (g : ℝ → ℝ) (a b A : ℝ) [IsFiniteMeasure (ann a b)]
    (ha : 0 < a) (hab : a ≤ b) (hA : 0 < A) (area : (ann a b).real Set.univ = A)
    (hg : ∀ r ∈ Set.Icc a b, DifferentiableAt ℝ g (r^2))
    (hi : IntervalIntegrable (fun r => 2*π*r*curlZ g r 0) volume a b)
    (hf : Integrable (fun r => curlZ g r 0) (ann a b))
    (hs : Integrable (fun r => (curlZ g r 0)^2) (ann a b)) :
    (circ g b - circ g a)^2/A ≤ ∫ r in a..b, 2*π*r*(curlZ g r 0)^2 := by
  rw [← polar a b ha hab (fun r => (curlZ g r 0)^2)]
  exact sectionBound (ann a b) _ A _ hA area hf hs (annulusFlux g a b ha hab hg hi)

theorem fromEdges {β : Type} [MeasurableSpace β] (ν : Measure β) [IsFiniteMeasure ν]
    (g : ℝ → ℝ) (a b A H F t h : ℝ) [IsFiniteMeasure (ann a b)]
    (ha : 0 < a) (hab : a ≤ b) (hA : 0 < A) (ht : 0 < t)
    (area : (ann a b).real Set.univ = A*t) (height : ν.real Set.univ = H*t^((1:ℝ)/2-h))
    (hg : ∀ r ∈ Set.Icc a b, DifferentiableAt ℝ g (r^2))
    (hi : IntervalIntegrable (fun r => 2*π*r*curlZ g r 0) volume a b)
    (hf : Integrable (fun r => curlZ g r 0) (ann a b))
    (hs : Integrable (fun r => (curlZ g r 0)^2) (ann a b))
    (edges : 2*π*b^2*g (b^2) - 2*π*a^2*g (a^2) = -F*t^(-h)) :
    H*F^2/(2*A)*t^(-(1:ℝ)/2-3*h) ≤
      (∫ _ : β, (∫ r in a..b, 2*π*r*(curlZ g r 0)^2) ∂ν)/2 := by
  rw [← polar a b ha hab (fun r => (curlZ g r 0)^2)]
  apply shellBound (ann a b) ν (fun _ r => curlZ g r 0) A H F t h hA ht area height
    (fun _ => hf) (fun _ => hs)
  · intro z
    rw [annulusFlux g a b ha hab hg hi, circle, circle]
    exact edges
  · exact integrable_const _
theorem angular (g : ℝ → ℝ) (r : ℝ) (hg : DifferentiableAt ℝ g (r^2)) (n : ℕ) :
    (∫ θ in (0:ℝ)..2*π, r*(curlZ g (r*cos θ) (r*sin θ))^n) =
      2*π*r*(curlZ g r 0)^n := by
  trans ∫ _ in (0:ℝ)..2*π, r*(curlZ g r 0)^n
  · apply intervalIntegral.integral_congr
    intro θ _
    have e : (r*cos θ)^2+(r*sin θ)^2 = r^2 := by
      rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
    dsimp only
    rw [cartesian g (r*cos θ) (r*sin θ) (by rw [e]; exact hg), cartesian g r 0 (by simpa using hg), e]
    simp
  · rw [intervalIntegral.integral_const, smul_eq_mul]
    ring

theorem annArea (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (ann a b).real Set.univ = π*(b^2-a^2) := by
  have h := polar a b ha hab (fun _ => 1)
  rw [integral_const, smul_eq_mul, mul_one] at h
  rw [h, mul_sub]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r : ℝ => π*r^2) ?_ ?_
  · intro r _
    convert (hasDerivAt_pow 2 r).const_mul π using 1
    all_goals try rfl
    ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
theorem bandMeas (a b : ℝ) : MeasurableSet (band a b) := by
  exact measurableSet_Ioc.preimage (show Measurable radiusXY by unfold radiusXY; fun_prop)

theorem planar (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ p in band a b, f (radiusXY p)) = ∫ r in a..b, 2*π*r*f r := by
  rw [← integral_indicator (bandMeas a b), ← integral_comp_polarCoord_symm]
  let w : ℝ → ℝ := (Set.Ioc a b).indicator (fun r => r*f r)
  change (∫ p in Set.prod (Set.Ioi (0:ℝ)) (Set.Ioo (-π) π),
    p.1 • (band a b).indicator (fun q => f (radiusXY q)) (polarCoord.symm p)) = _
  trans ∫ p in Set.prod (Set.Ioi (0:ℝ)) (Set.Ioo (-π) π), w p.1 * (1:ℝ)
  · apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    have e : radiusXY (polarCoord.symm p) = p.1 := by
      change Real.sqrt ((p.1*cos p.2)^2+(p.1*sin p.2)^2) = p.1
      rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one,
        Real.sqrt_sq (le_of_lt hp.1)]
    have h : polarCoord.symm p ∈ band a b ↔ p.1 ∈ Set.Ioc a b := by
      change radiusXY (polarCoord.symm p) ∈ Set.Ioc a b ↔ _
      rw [e]
    dsimp only [w]
    by_cases m : p.1 ∈ Set.Ioc a b
    · rw [Set.indicator_of_mem (h.mpr m), Set.indicator_of_mem m, e, smul_eq_mul, mul_one]
    · rw [Set.indicator_of_notMem (mt h.mp m), Set.indicator_of_notMem m, smul_zero, zero_mul]
  · refine (setIntegral_prod_mul (μ := volume) (ν := volume) w (fun _ : ℝ => (1:ℝ)) (Set.Ioi 0) (Set.Ioo (-π) π)).trans ?_
    have sub : Set.Ioc a b ⊆ Set.Ioi (0:ℝ) := fun _ hr => ha.trans hr.1
    unfold w
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right sub,
        setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo,
        max_eq_left (by linarith [Real.pi_pos]), intervalIntegral.integral_of_le hab]
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_const_mul]
    ring

theorem shellVolume (a b l u : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (D : (ℝ × ℝ) × ℝ → ℝ) (f : ℝ → ℝ)
    (localEq : ∀ p ∈ cylinder a b l u, D p = f (radiusXY p.1)) :
    (∫ p in cylinder a b l u, D p) =
      ∫ _ in Set.Ioc l u, (∫ r in a..b, 2*π*r*f r) := by
  unfold cylinder
  trans ∫ p in Set.prod (band a b) (Set.Ioc l u), f (radiusXY p.1) * (1:ℝ)
  · apply setIntegral_congr_fun ((bandMeas a b).prod measurableSet_Ioc)
    intro p hp
    exact (localEq p hp).trans (mul_one _).symm
  · refine (setIntegral_prod_mul (μ := volume) (ν := volume) (fun q => f (radiusXY q)) (fun _ : ℝ => (1:ℝ)) (band a b) (Set.Ioc l u)).trans ?_
    rw [planar a b ha hab f, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
    ring

theorem curlVolume (g : ℝ → ℝ) (a b l u : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hg : ∀ r ∈ Set.Icc a b, DifferentiableAt ℝ g (r^2))
    (D : (ℝ × ℝ) × ℝ → ℝ)
    (localEq : ∀ p ∈ cylinder a b l u, D p = (curlZ g p.1.1 p.1.2)^2) :
    (∫ p in cylinder a b l u, D p) =
      ∫ _ in Set.Ioc l u, (∫ r in a..b, 2*π*r*(curlZ g r 0)^2) := by
  apply shellVolume a b l u ha hab D (fun r => (curlZ g r 0)^2)
  intro p hp
  have hr : radiusXY p.1 ∈ Set.Ioc a b := hp.1
  have h := hg _ ⟨hr.1.le,hr.2⟩
  have e : (radiusXY p.1)^2 = p.1.1^2+p.1.2^2 := Real.sq_sqrt (by positivity)
  rw [localEq p hp, cartesian g p.1.1 p.1.2 (by rw [← e]; exact h),
      cartesian g (radiusXY p.1) 0 (by simpa using h)]
  simp [e]

theorem globalControl (D : (ℝ × ℝ) × ℝ → ℝ) (hd : Integrable D)
    (hn : ∀ p, 0 ≤ D p) (a b l u : ℝ) :
    (∫ p in cylinder a b l u, D p)/2 ≤ enstrophy D := by
  exact div_le_div_of_nonneg_right (setIntegral_le_integral hd
    (Filter.Eventually.of_forall hn)) (by norm_num)

theorem globalFromEdges (g : ℝ → ℝ) (a b l u A H F t h : ℝ) [IsFiniteMeasure (ann a b)]
    (ha : 0 < a) (hab : a ≤ b) (hlu : l ≤ u) (hA : 0 < A) (ht : 0 < t)
    (area : π*(b^2-a^2) = A*t) (height : u-l = H*t^((1:ℝ)/2-h))
    (hg : ∀ r ∈ Set.Icc a b, DifferentiableAt ℝ g (r^2))
    (hi : IntervalIntegrable (fun r => 2*π*r*curlZ g r 0) volume a b)
    (hf : Integrable (fun r => curlZ g r 0) (ann a b))
    (hs : Integrable (fun r => (curlZ g r 0)^2) (ann a b))
    (edges : 2*π*b^2*g (b^2) - 2*π*a^2*g (a^2) = -F*t^(-h))
    (D : (ℝ × ℝ) × ℝ → ℝ) (hd : Integrable D) (hn : ∀ p, 0 ≤ D p)
    (localEq : ∀ p ∈ cylinder a b l u, D p = (curlZ g p.1.1 p.1.2)^2) :
    H*F^2/(2*A)*t^(-(1:ℝ)/2-3*h) ≤ enstrophy D := by
  refine le_trans ?_ (globalControl D hd hn a b l u)
  rw [curlVolume g a b l u ha hab hg D localEq]
  have hv : (volume.restrict (Set.Ioc l u)).real Set.univ = H*t^((1:ℝ)/2-h) := by
    rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact (Real.volume_real_Ioc_of_le hlu).trans height
  exact fromEdges (volume.restrict (Set.Ioc l u)) g a b A H F t h ha hab hA ht
    ((annArea a b ha hab).trans area) hv hg hi hf hs edges

theorem globalLimit (A H F h : ℝ) (D : ℝ → (ℝ × ℝ) × ℝ → ℝ)
    (hA : 0 < A) (hH : 0 < H) (hF : 0 < F) (hh : 0 < h)
    (late : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ (g : ℝ → ℝ) (a b l u : ℝ),
      IsFiniteMeasure (ann a b) ∧ 0 < a ∧ a ≤ b ∧ l ≤ u ∧
      π*(b^2-a^2) = A*t ∧ u-l = H*t^((1:ℝ)/2-h) ∧
      (∀ r ∈ Set.Icc a b, DifferentiableAt ℝ g (r^2)) ∧
      IntervalIntegrable (fun r => 2*π*r*curlZ g r 0) volume a b ∧
      Integrable (fun r => curlZ g r 0) (ann a b) ∧
      Integrable (fun r => (curlZ g r 0)^2) (ann a b) ∧
      2*π*b^2*g (b^2) - 2*π*a^2*g (a^2) = -F*t^(-h) ∧
      Integrable (D t) ∧ (∀ p, 0 ≤ D t p) ∧
      (∀ p ∈ cylinder a b l u, D t p = (curlZ g p.1.1 p.1.2)^2)) :
    Tendsto (fun t => Real.sqrt t * enstrophy (D t)) (𝓝[>] (0:ℝ)) atTop := by
  apply divergence h (H*F^2/(2*A)) (fun t => enstrophy (D t)) hh (by positivity)
  filter_upwards [late, self_mem_nhdsWithin] with t hlate ht
  obtain ⟨g,a,b,l,u,fin,ha,hab,hlu,area,height,hg,hi,hf,hs,edges,hd,hn,he⟩ := hlate
  exact globalFromEdges g a b l u A H F t h ha hab hlu hA ht area height hg hi hf hs edges
    (D t) hd hn he
theorem gammaBound (h x z : ℝ) (hh : 0 < h) (hx : 0 < x) (hz : 0 ≤ z) :
    IntegrableOn (density h x z) (Set.Ioi 0) := by
  have m : IntegrableOn (fun v : ℝ => Real.exp (-v)*v^h) (Set.Ioi 0) := by
    simpa only [show 1+h-1=h by ring] using Real.GammaIntegral_convergent (s := 1+h) (by linarith)
  apply (Integrable.mul_const m (x^(-h))).mono'
  · unfold density
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    change 0 < v at hv
    unfold density
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hx (le_add_of_nonneg_right (by positivity)) (neg_nonpos.mpr hh.le))
      (by positivity)

theorem positiveIntegral (f : ℝ → ℝ) (hi : IntegrableOn f (Set.Ioi 0))
    (hp : ∀ v : ℝ, 0 < v → 0 < f v) : 0 < ∫ v in Set.Ioi (0:ℝ), f v := by
  have e : Function.support f ∩ Set.Ioi 0 = Set.Ioi 0 := by
    rw [Set.inter_eq_right]
    exact fun v hv => (hp v hv).ne'
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · rw [e, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact (hp v hv).le
  · exact hi

theorem heatZero (h : ℝ) (hh : 0 < h) : heat h 0 = 1 := by
  have ep : 0 < Real.Gamma (1+h) := Real.Gamma_pos_of_pos (by linarith)
  have e := Real.Gamma_eq_integral (s := 1+h) (by linarith)
  unfold heat moment density
  simp only [zero_mul, add_zero, Real.one_rpow, mul_one]
  rw [show 1+h-1=h by ring] at e
  rw [← e, one_div, inv_mul_cancel₀ ep.ne']

theorem heatPositive (h z : ℝ) (hh : 0 < h) (hz : 0 ≤ z) : 0 < heat h z := by
  unfold heat moment
  apply mul_pos (one_div_pos.mpr (Real.Gamma_pos_of_pos (by linarith)))
  apply positiveIntegral _ (gammaBound h 1 z hh one_pos hz)
  intro v hv
  unfold density
  positivity

theorem momentGap (h x y : ℝ) (hh : 0 < h) (hx : 0 < x) (hy : x < y) :
    0 < moment h x 4 - moment h y 4 := by
  unfold moment
  rw [← mul_sub, ← integral_sub (gammaBound h x 4 hh hx (by norm_num))
    (gammaBound h y 4 hh (hx.trans hy) (by norm_num))]
  apply mul_pos (one_div_pos.mpr (Real.Gamma_pos_of_pos (by linarith)))
  apply positiveIntegral _ ((gammaBound h x 4 hh hx (by norm_num)).sub
    (gammaBound h y 4 hh (hx.trans hy) (by norm_num)))
  intro v hv
  change 0 < density h x 4 v - density h y 4 v
  unfold density
  rw [← mul_sub]
  exact mul_pos (by positivity) (edgeGap _ _ h (by positivity) (by linarith) hh)

theorem momentHeat (h x : ℝ) (hx : 0 < x) :
    moment h x 4 = x^(-h) * heat h (4/x) := by
  unfold heat moment
  rw [mul_left_comm (x^(-h)), ← integral_const_mul (x^(-h))]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  change 0 < v at hv
  dsimp only [density]
  have e : x+4*v = x*(1+4/x*v) := by field_simp
  rw [e, Real.mul_rpow hx.le (by positivity : 0 ≤ 1+4/x*v)]
  ring
theorem coeffPositive (B h a b : ℝ) (hB : 0 < B) (hh : 0 < h) (ha : 0 < a) (hb : a < b) :
    0 < gapCoeff B h a b := by
  unfold gapCoeff
  apply mul_pos (by positivity)
  exact momentGap h _ _ hh (by positivity) (by nlinarith)

theorem scaledCircle (B h t r : ℝ) (ht : 0 < t) (hr : 0 < r) :
    circ (swirlG B h t) (r*Real.sqrt t) = 2*π*B*moment h (r^2) 4*t^(-h) := by
  rw [circle, momentHeat h (r^2) (by positivity)]
  unfold swirlG
  rw [mul_pow, Real.sq_sqrt ht.le, Real.mul_rpow (sq_nonneg r) ht.le,
    show 4*t/(r^2*t) = 4/r^2 by field_simp]
  field_simp

theorem heatEdges (B h a b t : ℝ) (ht : 0 < t) (ha : 0 < a) (hb : a < b) :
    circ (swirlG B h t) (b*Real.sqrt t) - circ (swirlG B h t) (a*Real.sqrt t) =
      -gapCoeff B h a b * t^(-h) := by
  rw [scaledCircle B h t b ht (ha.trans hb), scaledCircle B h t a ht ha]
  unfold gapCoeff
  ring

theorem sourceVelocity (c h t r : ℝ) (hr : 0 < r) :
    r*swirlG (2^((1:ℝ)/2+h)*c) h t (r^2) =
      c*(r^2/2)^(-((1:ℝ)/2+h))*heat h (2*t/(r^2/2)) := by
  unfold swirlG
  have e : (r^2)^(-((1:ℝ)/2+h)) = (r^2)^(-h)/r := by
    rw [show -((1:ℝ)/2+h) = -h - (1:ℝ)/2 by ring,
      Real.rpow_sub (by positivity : 0 < r^2), ← Real.sqrt_eq_rpow, Real.sqrt_sq hr.le]
  rw [Real.div_rpow (sq_nonneg r) (by norm_num : (0:ℝ) ≤ 2), e,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul,
    show 2*t/(r^2/2) = 4*t/r^2 by ring]
  field_simp

theorem heatLimit (B h a b H : ℝ) (D : ℝ → (ℝ × ℝ) × ℝ → ℝ)
    (hB : 0 < B) (hh : 0 < h) (ha : 0 < a) (hb : a < b) (hH : 0 < H)
    (late : ∀ᶠ t in 𝓝[>] (0:ℝ),
      let x := a*Real.sqrt t
      let y := b*Real.sqrt t
      let g := swirlG B h t
      ∃ l u : ℝ, IsFiniteMeasure (ann x y) ∧ l ≤ u ∧ u-l = H*t^((1:ℝ)/2-h) ∧
      (∀ r ∈ Set.Icc x y, DifferentiableAt ℝ g (r^2)) ∧
      IntervalIntegrable (fun r => 2*π*r*curlZ g r 0) volume x y ∧
      Integrable (fun r => curlZ g r 0) (ann x y) ∧
      Integrable (fun r => (curlZ g r 0)^2) (ann x y) ∧
      Integrable (D t) ∧ (∀ p, 0 ≤ D t p) ∧
      (∀ p ∈ cylinder x y l u, D t p = (curlZ g p.1.1 p.1.2)^2)) :
    Tendsto (fun t => Real.sqrt t * enstrophy (D t)) (𝓝[>] (0:ℝ)) atTop := by
  have hA : 0 < π*(b^2-a^2) := mul_pos Real.pi_pos (by nlinarith)
  apply globalLimit (π*(b^2-a^2)) H (gapCoeff B h a b) h D hA hH
    (coeffPositive B h a b hB hh ha hb) hh
  filter_upwards [late, self_mem_nhdsWithin] with t hlate ht
  change 0 < t at ht
  obtain ⟨l,u,fin,hlu,height,hg,hi,hf,hs,hd,hn,he⟩ := hlate
  refine ⟨swirlG B h t, a*Real.sqrt t,b*Real.sqrt t,l,u,fin,by positivity,
    mul_le_mul_of_nonneg_right hb.le (Real.sqrt_nonneg _),hlu,?_,height,hg,hi,hf,hs,?_,hd,hn,he⟩
  · rw [mul_pow, mul_pow, Real.sq_sqrt ht.le]
    ring
  · have edge := heatEdges B h a b t ht ha hb
    rw [circle, circle] at edge
    exact edge
theorem densityDerivative (h z v : ℝ) (hz : 0 < z) (hv : 0 < v) :
    HasDerivAt (fun y => density h 1 y v) (-h * density (h+1) 1 z v) z := by
  have p := (((hasDerivAt_id' z).mul_const v).const_add 1).rpow_const
    (p := -h) (Or.inl (by dsimp; positivity))
  unfold density
  rw [Real.rpow_add_one hv.ne', show -(h+1) = -h-1 by ring]
  convert p.const_mul (Real.exp (-v)*v^h) using 1
  all_goals try rfl
  ring

theorem densityMajorant (h z v : ℝ) (hh : 0 < h) (hz : 0 < z) (hv : 0 < v) :
    ‖-h * density (h+1) 1 z v‖ ≤ h * density (h+1) 1 0 v := by
  unfold density
  rw [norm_mul, norm_neg, Real.norm_of_nonneg hh.le, Real.norm_of_nonneg (by positivity),
      zero_mul, add_zero, Real.one_rpow]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity))
      (by linarith)) (by positivity)) hh.le

theorem rawDerivative (h z : ℝ) (hh : 0 < h) (hz : 0 < z) :
    HasDerivAt (fun y => ∫ v in Set.Ioi (0:ℝ), density h 1 y v)
      (-h * ∫ v in Set.Ioi (0:ℝ), density (h+1) 1 z v) z := by
  rw [← integral_const_mul]
  have hp : 0 < h+1 := by linarith
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi (0:ℝ))) (F := fun y v => density h 1 y v)
    (F' := fun y v => -h * density (h+1) 1 y v)
    (bound := fun v => h * density (h+1) 1 0 v)
    (Ioi_mem_nhds hz) ?_ (gammaBound h 1 z hh one_pos hz.le) ?_ ?_
    (Integrable.const_mul (gammaBound (h+1) 1 0 hp one_pos le_rfl) h) ?_).2
  · filter_upwards [Ioi_mem_nhds hz] with y hy
    exact (gammaBound h 1 y hh one_pos (le_of_lt hy)).aestronglyMeasurable
  · exact (Integrable.const_mul (gammaBound (h+1) 1 z hp one_pos hz.le) (-h)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact fun y hy => densityMajorant h y v hh hy hv
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact fun y hy => densityDerivative h y v hy hv

theorem heatDerivative (h z : ℝ) (hh : 0 < h) (hz : 0 < z) :
    HasDerivAt (heat h) (-h*(1+h)*heat (h+1) z) z := by
  have hp : 0 < 1+h := by linarith
  have gp := Real.Gamma_pos_of_pos hp
  unfold heat moment
  convert (rawDerivative h z hh hz).const_mul (1 / Real.Gamma (1+h)) using 1
  all_goals try rfl
  rw [← add_assoc, Real.Gamma_add_one hp.ne']
  field_simp

theorem heatC1 (h : ℝ) (hh : 0 < h) :
    ContDiffOn ℝ 1 (heat h) (Set.Ioi 0) := by
  have eq : Set.EqOn (deriv (heat h)) (fun z => -h*(1+h)*heat (h+1) z) (Set.Ioi 0) :=
    fun z hz => (heatDerivative h z hh hz).deriv
  change ContDiffOn ℝ (0+1) (heat h) (Set.Ioi 0)
  rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun z hz => (heatDerivative h z hh hz).differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · simp
  · apply contDiffOn_zero.mpr
    apply ContinuousOn.congr _ eq
    exact continuousOn_const.mul (fun z hz =>
      (heatDerivative (h+1) z (by linarith) hz).continuousAt.continuousWithinAt)

theorem swirlC1 (B h t s : ℝ) (hh : 0 < h) (ht : 0 < t) (hs : 0 < s) :
    ContDiffAt ℝ 1 (swirlG B h t) s := by
  have p : ContDiffAt ℝ 1 (fun x : ℝ => 4*t/x) s :=
    contDiffAt_const.div contDiffAt_id hs.ne'
  have q := (heatC1 h hh).contDiffAt (Ioi_mem_nhds (show 0 < 4*t/s by positivity))
  have k : ContDiffAt ℝ 1 (fun x : ℝ => heat h (4*t/x)) s := q.comp s p
  have r : ContDiffAt ℝ 1 (fun x : ℝ => x^(-h)) s := contDiffAt_id.rpow_const_of_ne hs.ne'
  exact ((contDiffAt_const.mul r).mul k).div contDiffAt_id hs.ne'

theorem curlContinuous (B h t a b : ℝ) (hh : 0 < h) (ht : 0 < t) (ha : 0 < a) :
    ContinuousOn (fun r => curlZ (swirlG B h t) r 0) (Set.Icc a b) := by
  let g := swirlG B h t
  have reg : ∀ r ∈ Set.Icc a b, ContDiffAt ℝ 1 g (r^2) := by
    intro r hr
    have hp := ha.trans_le hr.1
    exact swirlC1 B h t _ hh ht (by positivity)
  apply ContinuousOn.congr (f := fun r : ℝ => 2*g (r^2)+2*r^2*deriv g (r^2))
  · intro r hr
    have sq : ContinuousAt (fun s : ℝ => s^2) r := by fun_prop
    have p : ContinuousAt (fun s : ℝ => g (s^2)) r := (reg r hr).continuousAt.comp (f := fun s : ℝ => s^2) sq
    have q : ContinuousAt (fun s : ℝ => deriv g (s^2)) r :=
      ((reg r hr).derivWithin (m := 0) (by simp)).continuousAt.comp (f := fun s : ℝ => s^2) sq
    exact ((continuousAt_const.mul p).add ((continuousAt_const.mul sq).mul q)).continuousWithinAt
  · intro r hr
    have d := (reg r hr).differentiableAt one_ne_zero
    change curlZ g r 0 = _
    rw [cartesian g r 0 (by simpa using d)]
    simp

theorem finiteAnn (a b : ℝ) : IsFiniteMeasure (ann a b) := by
  have h : IntegrableOn (fun r : ℝ => 2*π*r) (Set.Ioc a b) :=
    Continuous.integrableOn_Ioc (by fun_prop)
  exact isFiniteMeasure_withDensity_ofReal h.2

theorem annIntegrable (a b : ℝ) (f : ℝ → ℝ) (hc : ContinuousOn f (Set.Icc a b)) :
    Integrable f (ann a b) := by
  unfold ann
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have c : Continuous (fun r : ℝ => (ENNReal.ofReal (2*π*r)).toReal) := by
    simp only [ENNReal.toReal_ofReal']
    fun_prop
  exact (c.continuousOn.smul hc).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

theorem curlIntegrable (B h t a b : ℝ) (hh : 0 < h) (ht : 0 < t) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun r => 2*π*r*curlZ (swirlG B h t) r 0) volume a b ∧
    Integrable (fun r => curlZ (swirlG B h t) r 0) (ann a b) ∧
    Integrable (fun r => (curlZ (swirlG B h t) r 0)^2) (ann a b) := by
  have c := curlContinuous B h t a b hh ht ha
  have w : ContinuousOn (fun r : ℝ => 2*π*r) (Set.Icc a b) := by fun_prop
  exact ⟨(w.mul c).intervalIntegrable_of_Icc hab, annIntegrable a b _ c,
    annIntegrable a b _ (c.pow 2)⟩
theorem regularLimit (B h a b H : ℝ) (D : ℝ → (ℝ × ℝ) × ℝ → ℝ)
    (hB : 0 < B) (hh : 0 < h) (ha : 0 < a) (hb : a < b) (hH : 0 < H)
    (late : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ l u : ℝ,
      u-l = H*t^((1:ℝ)/2-h) ∧ Integrable (D t) ∧ (∀ p, 0 ≤ D t p) ∧
      (∀ p ∈ cylinder (a*Real.sqrt t) (b*Real.sqrt t) l u,
        D t p = (curlZ (swirlG B h t) p.1.1 p.1.2)^2)) :
    Tendsto (fun t => Real.sqrt t * enstrophy (D t)) (𝓝[>] (0:ℝ)) atTop := by
  apply heatLimit B h a b H D hB hh ha hb hH
  filter_upwards [late, self_mem_nhdsWithin] with t hlate ht
  change 0 < t at ht
  obtain ⟨l,u,hgt,hd,hn,he⟩ := hlate
  have hlu : l ≤ u := sub_nonneg.mp (hgt.symm ▸ (show 0 ≤ H*t^((1:ℝ)/2-h) by positivity))
  have hx : 0 < a*Real.sqrt t := by positivity
  have hy := mul_le_mul_of_nonneg_right hb.le (Real.sqrt_nonneg t)
  obtain ⟨hi,hf,hs⟩ := curlIntegrable B h t _ _ hh ht hx hy
  refine ⟨l,u,finiteAnn _ _,hlu,hgt,?_,hi,hf,hs,hd,hn,he⟩
  intro r hr
  have hp := hx.trans_le hr.1
  exact (swirlC1 B h t _ hh ht (by positivity)).differentiableAt one_ne_zero
theorem heatAtZero (h : ℝ) (hh : 0 < h) :
    ContinuousWithinAt (heat h) (Set.Ioi 0) 0 := by
  unfold heat moment
  apply ContinuousWithinAt.const_mul
  refine continuousWithinAt_of_dominated
    (F := fun z v => density h 1 z v) (bound := density h 1 0)
    ?_ ?_ (gammaBound h 1 0 hh one_pos le_rfl) ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (gammaBound h 1 z hh one_pos (le_of_lt hz)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with z hz
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    change 0 < z at hz
    change 0 < v at hv
    unfold density
    rw [Real.norm_of_nonneg (by positivity), zero_mul, add_zero, Real.one_rpow]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (by positivity))
        (by linarith)) (by positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    apply ContinuousAt.continuousWithinAt
    unfold density
    apply ContinuousAt.const_mul
    exact (show ContinuousAt (fun z : ℝ => 1+z*v) 0 by fun_prop).rpow_const
      (Or.inl (by norm_num))

theorem heatRightDerivative (h : ℝ) (hh : 0 < h) :
    HasDerivWithinAt (heat h) (-h*(1+h)) (Set.Ici 0) 0 := by
  refine hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun z hz => (heatDerivative h z hh hz).differentiableAt.differentiableWithinAt)
    (heatAtZero h hh) self_mem_nhdsWithin ?_
  have hp : 0 < h+1 := by linarith
  have lim := (heatAtZero (h+1) hp).tendsto.const_mul (-h*(1+h))
  rw [heatZero (h+1) hp, mul_one] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (heatDerivative h z hh hz).deriv.symm
theorem curlLocal (U V : Field3) (p : Point3) (e : U =ᶠ[𝓝 p] V) :
    curl3 U p = curl3 V p := by
  have x : Tendsto (fun s : ℝ => ((s,p.1.2),p.2)) (𝓝 p.1.1) (𝓝 p) :=
    (show ContinuousAt (fun s : ℝ => ((s,p.1.2),p.2)) p.1.1 by fun_prop).tendsto
  have y : Tendsto (fun s : ℝ => ((p.1.1,s),p.2)) (𝓝 p.1.2) (𝓝 p) :=
    (show ContinuousAt (fun s : ℝ => ((p.1.1,s),p.2)) p.1.2 by fun_prop).tendsto
  have z : Tendsto (fun s : ℝ => (p.1,s)) (𝓝 p.2) (𝓝 p) :=
    (show ContinuousAt (fun s : ℝ => (p.1,s)) p.2 by fun_prop).tendsto
  unfold curl3
  exact Prod.ext (Prod.ext
    (congrArg₂ (fun a b : ℝ => a - b) ((e.comp_tendsto y).fun_comp Prod.snd).deriv_eq
      ((e.comp_tendsto z).fun_comp (fun w => w.1.2)).deriv_eq)
    (congrArg₂ (fun a b : ℝ => a - b) ((e.comp_tendsto z).fun_comp (fun w => w.1.1)).deriv_eq
      ((e.comp_tendsto x).fun_comp Prod.snd).deriv_eq))
    (congrArg₂ (fun a b : ℝ => a - b) ((e.comp_tendsto x).fun_comp (fun w => w.1.2)).deriv_eq
      ((e.comp_tendsto y).fun_comp (fun w => w.1.1)).deriv_eq)

theorem swirlCurl (g : ℝ → ℝ) (p : Point3) :
    curl3 (swirl3 g) p = ((0,0),curlZ g p.1.1 p.1.2) := by
  simp [curl3, swirl3, curlZ]

theorem thetaVelocity (c h t : ℝ) (p : Point3) (hr : 0 < radiusXY p.1) :
    sourceK c h t (radiusXY p.1) • theta p = swirl3 (profile3 c h t) p := by
  have e : (radiusXY p.1)^2 = p.1.1^2+p.1.2^2 := Real.sq_sqrt (by positivity)
  have m : sourceK c h t (radiusXY p.1) =
      radiusXY p.1 * profile3 c h t (p.1.1^2+p.1.2^2) := by
    rw [← e]
    exact (sourceVelocity c h t _ hr).symm
  rw [m]
  ext <;> simp [theta, swirl3, ux, uy] <;> field_simp

theorem cutoffLocal (A : Field3) (B χ : Point3 → ℝ) (c h t : ℝ) (p : Point3)
    (near : ∀ᶠ w in 𝓝 p, 0 < radiusXY w.1 ∧ χ w = 1 ∧ A w = 0 ∧
      B w = sourceK c h t (radiusXY w.1)) :
    localized A B χ =ᶠ[𝓝 p] swirl3 (profile3 c h t) := by
  have zero : (fun w => χ w • A w) =ᶠ[𝓝 p] (fun _ => (0:Point3)) := by
    filter_upwards [near] with w hw
    simp [hw.2.2.1]
  filter_upwards [near, eventually_eventually_nhds.mpr zero] with w hw hzero
  unfold localized
  rw [curlLocal _ _ w hzero, hw.2.1, one_mul, hw.2.2.2, thetaVelocity c h t w hw.1]
  simp [curl3]

theorem shellAgreement (A : Field3) (B χ : Point3 → ℝ) (q : ℝ → ℝ)
    (c h t X Q R Z a b : ℝ) (hh : h < 1/100) (ht : 0 < t) (hx : 0 < X)
    (ha : 0 < a) (far : 4*X < a^2) (small : 2*t < Q)
    (rad : b*Real.sqrt t < R) (ax : width h t < Z)
    (co : coordinates q h t) (ex : exteriorData A B q c h t X Q) (cut : plateau χ R Z)
    (p : Point3) (hp : closedShell h t a b p) :
    localized A B χ =ᶠ[𝓝 p] swirl3 (profile3 c h t) := by
  obtain ⟨qp,e,ze,te⟩ := co.2 p.2
  have qm := fullHeight t (q p.2) ((1:ℝ)/2-h) p.2 e ht (by linarith) ze hp.2.2 te
  have rp : 0 < radiusXY p.1 := lt_of_lt_of_le (by positivity) hp.1
  have low : a^2*t ≤ (radiusXY p.1)^2 := by
    simpa only [mul_pow, Real.sq_sqrt ht.le] using pow_le_pow_left₀ (by positivity) hp.1 2
  have out := (lt_div_iff₀ (by positivity : 0 < 2*q p.2)).mp
    (outside t (q p.2) _ a X ht qp hx qm far low)
  have cr : ContinuousAt (fun w : Point3 => radiusXY w.1) p := by unfold radiusXY; fun_prop
  have cq : ContinuousAt (fun w : Point3 => q w.2) p := co.1.continuousAt.comp (f := Prod.snd) continuousAt_snd
  have cz : ContinuousAt (fun w : Point3 => |w.2|) p := by fun_prop
  have cm : ContinuousAt (fun w : Point3 => X*(2*q w.2)) p :=
    continuousAt_const.mul (continuousAt_const.mul cq)
  apply cutoffLocal
  filter_upwards [continuousAt_const.eventually_lt cr rp, cr.eventually_lt continuousAt_const
    (hp.2.1.trans_lt rad), cz.eventually_lt continuousAt_const (hp.2.2.trans_lt ax),
    cq.eventually_lt continuousAt_const (qm.trans_lt small), cm.eventually_lt (cr.pow 2) out]
    with w hw rwS zw qw ow
  exact ⟨hw,cut w rwS zw,ex w (co.2 w.2).1 qw
    ((lt_div_iff₀ (mul_pos (by norm_num) (co.2 w.2).1)).mpr ow).le⟩

theorem localCurls (U : Field3) (g : ℝ → ℝ) (p : Point3)
    (e : U =ᶠ[𝓝 p] swirl3 g) :
    U p = swirl3 g p ∧ curl3 U p = curl3 (swirl3 g) p ∧
    curl3 U p = ((0,0),curlZ g p.1.1 p.1.2) ∧ vortSq U p = (curlZ g p.1.1 p.1.2)^2 := by
  have m := curlLocal U _ p e
  have n := m.trans (swirlCurl g p)
  exact ⟨e.eq_of_nhds,m,n,by simp [vortSq,n]⟩

theorem eventuallySmall (h Q R Z b : ℝ) (hh : h < 1/100)
    (hq : 0 < Q) (hr : 0 < R) (hz : 0 < Z) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ 2*t < Q ∧ b*Real.sqrt t < R ∧ width h t < Z := by
  have hd : 0 < (1:ℝ)/2-h := by linarith
  have cf : ContinuousAt (fun t : ℝ => 2*t) 0 := by fun_prop
  have cg : ContinuousAt (fun t : ℝ => b*Real.sqrt t) 0 := by fun_prop
  have cw : ContinuousAt (width h) 0 :=
    (show ContinuousAt (fun t : ℝ => t/2) 0 by fun_prop).rpow_const (Or.inr hd.le)
  have hw : width h 0 < Z := by simpa only [width,zero_div,Real.zero_rpow hd.ne'] using hz
  have e : ∀ᶠ t in 𝓝 (0:ℝ), 2*t < Q ∧ b*Real.sqrt t < R ∧ width h t < Z :=
    (cf.eventually_lt continuousAt_const (by simpa using hq)).and
      ((cg.eventually_lt continuousAt_const (by simpa using hr)).and
        (cw.eventually_lt continuousAt_const hw))
  exact (eventually_mem_set.mpr self_mem_nhdsWithin).and (e.filter_mono nhdsWithin_le_nhds)
theorem lateAgreement (U : ℝ → Field3) (c h X Q R Z a b : ℝ)
    (hh : h < 1/100) (hx : 0 < X) (hq : 0 < Q) (hr : 0 < R) (hz : 0 < Z)
    (ha : 0 < a) (far : 4*X < a^2) (src : sourceSlices U c h X Q R Z) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p : Point3, closedShell h t a b p →
      (U t =ᶠ[𝓝 p] swirl3 (profile3 c h t)) ∧
      U t p = swirl3 (profile3 c h t) p ∧
      curl3 (U t) p = curl3 (swirl3 (profile3 c h t)) p ∧
      curl3 (U t) p = ((0,0),curlZ (profile3 c h t) p.1.1 p.1.2) ∧
      vortSq (U t) p = (curlZ (profile3 c h t) p.1.1 p.1.2)^2 := by
  filter_upwards [src, eventuallySmall h Q R Z b hh hq hr hz] with t data small
  obtain ⟨A,B,χ,q,co,ex,cut,rep⟩ := data
  obtain ⟨ht,hqS,rad,ax⟩ := small
  intro p hp
  rw [rep]
  have e := shellAgreement A B χ q c h t X Q R Z a b hh ht hx ha far hqS rad ax co ex cut p hp
  exact ⟨e,localCurls _ _ p e⟩

theorem finiteVorticity (U : Field3) (hc : Continuous (curl3 U)) (hs : HasCompactSupport U) :
    Integrable (vortSq U) := by
  have cont : Continuous (vortSq U) :=
    ((hc.fst.fst.pow 2).add (hc.fst.snd.pow 2)).add (hc.snd.pow 2)
  apply cont.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (show IsCompact (tsupport U) from hs)
  intro p hp
  by_contra he
  have z : U =ᶠ[𝓝 p] (fun _ => (0:Point3)) := notMem_tsupport_iff_eventuallyEq.mp he
  apply hp
  unfold vortSq
  rw [curlLocal _ _ p z]
  simp [curl3]

theorem localizedLimit (U : ℝ → Field3) (c h X Q R Z a b : ℝ)
    (hc : 0 < c) (hp : 0 < h) (hh : h < 1/100) (hx : 0 < X)
    (hq : 0 < Q) (hr : 0 < R) (hz : 0 < Z) (ha : 0 < a) (hb : a < b)
    (far : 4*X < a^2) (src : sourceSlices U c h X Q R Z)
    (smooth : ∀ᶠ t in 𝓝[>] (0:ℝ), Continuous (curl3 (U t)) ∧ HasCompactSupport (U t)) :
    Tendsto (fun t => Real.sqrt t * enstrophy (vortSq (U t))) (𝓝[>] (0:ℝ)) atTop := by
  apply regularLimit (2^((1:ℝ)/2+h)*c) h a b (2*(1/2:ℝ)^((1:ℝ)/2-h))
    (fun t => vortSq (U t)) (by positivity) hp ha hb (by positivity)
  filter_upwards [lateAgreement U c h X Q R Z a b hh hx hq hr hz ha far src,
    smooth, self_mem_nhdsWithin] with t agree hs ht
  change 0 < t at ht
  refine ⟨-width h t,width h t,?_,finiteVorticity _ hs.1 hs.2,?_,?_⟩
  · unfold width
    rw [show t/2 = (1/2:ℝ)*t by ring, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) ht.le]
    ring
  · intro p
    unfold vortSq
    positivity
  · intro p hmem
    have r : radiusXY p.1 ∈ Set.Ioc (a*Real.sqrt t) (b*Real.sqrt t) := hmem.1
    have z : p.2 ∈ Set.Ioc (-width h t) (width h t) := hmem.2
    exact (agree p ⟨r.1.le,r.2,abs_le.mpr ⟨z.1.le,z.2⟩⟩).2.2.2.2
theorem swirlDiff (c h t : ℝ) (p : Point3) (hh : 0 < h) (ht : 0 < t)
    (hp : 0 < radiusXY p.1) :
    DifferentiableAt ℝ (swirl3 (profile3 c h t)) p := by
  have hs : 0 < p.1.1^2+p.1.2^2 := Real.sqrt_pos.mp hp
  have sg : DifferentiableAt ℝ (profile3 c h t) (p.1.1^2+p.1.2^2) :=
    (swirlC1 _ _ _ _ hh ht hs).differentiableAt one_ne_zero
  have g : DifferentiableAt ℝ (fun w : Point3 => profile3 c h t (w.1.1^2+w.1.2^2)) p :=
    sg.comp p (f := fun w : Point3 => w.1.1^2+w.1.2^2) (by fun_prop)
  have x : DifferentiableAt ℝ (fun w : Point3 => w.1.1) p := by fun_prop
  have y : DifferentiableAt ℝ (fun w : Point3 => w.1.2) p := by fun_prop
  exact ((y.neg.mul g).prodMk (x.mul g)).prodMk (differentiableAt_const _)

theorem physicalShell (U : ℝ → Field3) (c h X Q R Z a b : ℝ)
    (hp : 0 < h) (hh : h < 1/100) (hx : 0 < X) (hq : 0 < Q) (hr : 0 < R) (hz : 0 < Z)
    (ha : 0 < a) (far : 4*X < a^2) (src : sourceSlices U c h X Q R Z) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p : Point3, closedShell h t a b p →
      DifferentiableAt ℝ (U t) p ∧ DifferentiableAt ℝ (swirl3 (profile3 c h t)) p ∧
      U t p = swirl3 (profile3 c h t) p ∧
      curl3 (U t) p = curl3 (swirl3 (profile3 c h t)) p := by
  filter_upwards [lateAgreement U c h X Q R Z a b hh hx hq hr hz ha far src,
    self_mem_nhdsWithin] with t agree ht
  change 0 < t at ht
  intro p hmem
  have d := swirlDiff c h t p hp ht (lt_of_lt_of_le (by positivity) hmem.1)
  have e := agree p hmem
  exact ⟨d.congr_of_eventuallyEq e.1,d,e.2.1,e.2.2.1⟩
end WardShell
