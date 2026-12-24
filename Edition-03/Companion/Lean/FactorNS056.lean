import Mathlib

/-!
FACTOR NS-056. UNCOMPILED. New algebraic targets only.
The continuum derivations and independent Fourier calculations are separate.
Inputs to these statements are scalar components, pointwise jets, or supplied budgets.
No assumptions about Lean elaboration, adoption or global regularity.
-/
namespace FactorNS056

-- 01-10. A pressure gradient or projection must be dealt with explicitly.
def residual (dt visc lap adv gradP force : ℝ) : ℝ :=
  dt - visc * lap + adv + gradP - force

theorem difference_law (a b ν x y g h p q f : ℝ)
    (hu : residual a ν x g p f = 0) (hv : residual b ν y h q f = 0) :
    (a - b) - ν * (x - y) = -(g - h) - (p - q) := by
  unfold residual at hu hv
  linarith only [hu, hv]

theorem common_history_heat (a b ν x y g p f : ℝ)
    (hu : residual a ν x g p f = 0) (hv : residual b ν y g p f = 0) :
    a - b = ν * (x - y) := by
  have e := difference_law a b ν x y g g p p f hu hv
  linarith only [e]

theorem heat_mode_dissipation (w dw ν k : ℝ) (h : dw = -ν * k * w) :
    2 * w * dw = -2 * ν * k * w^2 := by rw [h]; ring

theorem heat_mode_nonincrease (w dw ν k : ℝ) (hν : 0 ≤ ν) (hk : 0 ≤ k)
    (h : dw = -ν * k * w) : 2 * w * dw ≤ 0 := by
  rw [heat_mode_dissipation w dw ν k h]
  have hn : 0 ≤ 2 * ν * k * w^2 := by positivity
  linarith only [hn]

theorem heat_budget_contraction (e₀ e ν d : ℝ) (hν : 0 ≤ ν) (hd : 0 ≤ d)
    (balance : e + 2*ν*d = e₀) : e ≤ e₀ := by
  have h : 0 ≤ 2*ν*d := by positivity
  linarith only [balance, h]

theorem heat_budget_unique (e ν d : ℝ) (hν : 0 ≤ ν) (hd : 0 ≤ d)
    (he : 0 ≤ e) (balance : e + 2*ν*d = 0) : e = 0 :=
  le_antisymm (heat_budget_contraction 0 e ν d hν hd balance) he

theorem stress_young (ν x y : ℝ) :
    2*ν*x*y ≤ (ν*x)^2 + y^2 := by
  nlinarith only [sq_nonneg (ν*x-y)]

theorem forced_difference_bound (de ν x y : ℝ)
    (balance : de + 2*ν*x^2 ≤ 2*x*y) (hν : 0 < ν) :
    ν*de + (ν*x)^2 ≤ y^2 := by
  have h := mul_le_mul_of_nonneg_left balance hν.le
  nlinarith only [h, stress_young ν x y]

theorem integrated_error (e₀ e ν d z : ℝ) (hν : 0 < ν) (hd : 0 ≤ d)
    (bound : ν*(e-e₀) + ν^2*d ≤ z) : e ≤ e₀ + z/ν := by
  have h := mul_nonneg (sq_nonneg ν) hd
  have step : e-e₀ ≤ z/ν := by
    apply (le_div_iff₀ hν).mpr
    linarith only [h, bound]
  linarith only [step]

theorem required_history_error (e₀ e ν d z : ℝ) (hν : 0 < ν) (hd : 0 ≤ d)
    (bound : ν*(e-e₀) + ν^2*d ≤ z) (sep : e₀ < e) : 0 < z := by
  have h := mul_nonneg (sq_nonneg ν) hd
  have p := mul_pos hν (sub_pos.mpr sep)
  linarith only [p, h, bound]

-- 11-20. For a velocity u and one spatial derivative d:
-- s = |u|², t = |d|², h = u·d, M = d ⊗ u + u ⊗ d.
def norm3 (x y z : ℝ) : ℝ := x^2 + y^2 + z^2
def dot3 (x y z a b c : ℝ) : ℝ := x*a + y*b + z*c
def jetNorm (x y z a b c : ℝ) : ℝ :=
  (2*x*a)^2 + (2*y*b)^2 + (2*z*c)^2 +
  2*((x*b+y*a)^2 + (x*c+z*a)^2 + (y*c+z*b)^2)

theorem jet_norm_identity (x y z a b c : ℝ) :
    jetNorm x y z a b c =
    2*norm3 x y z*norm3 a b c + 2*(dot3 x y z a b c)^2 := by
  unfold jetNorm norm3 dot3
  ring

theorem jet_trace_identity (x y z a b c : ℝ) :
    2*x*a + 2*y*b + 2*z*c = 2*dot3 x y z a b c := by
  unfold dot3
  ring

theorem derivative_numerator (s t h m : ℝ) (hm : m = 2*s*t + 2*h^2) :
    2*m - (2*h)^2 = 4*s*t := by rw [hm]; ring

theorem derivative_recovery (s t h m : ℝ) (hs : 0 < s)
    (hm : m = 2*s*t + 2*h^2) :
    (2*m - (2*h)^2)/(4*s) = t := by
  apply (div_eq_iff (show 4*s ≠ 0 by positivity)).mpr
  rw [derivative_numerator s t h m hm]
  ring

theorem gradient_nonnegative (s t h m : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hm : m = 2*s*t + 2*h^2) : (2*h)^2 ≤ 2*m := by
  have hst := mul_nonneg hs ht
  linarith only [derivative_numerator s t h m hm, hst]

theorem first_jet_silent_at_zero (a b c : ℝ) : jetNorm 0 0 0 a b c = 0 := by
  unfold jetNorm
  ring

theorem jet_ill_conditioned (ε : ℝ) :
    jetNorm ε 0 0 0 1 0 = 2*ε^2 ∧ norm3 0 1 0 = 1 := by
  unfold jetNorm norm3
  constructor <;> ring

theorem stagnation_trace (sxx t z : ℝ) (zero_pair : z = 0)
    (rule : sxx = 2*t + 2*z) : sxx/2 = t := by linarith

theorem stagnation_entry (qxx a b u v du dv : ℝ) (hu : u = 0) (hv : v = 0)
    (rule : qxx = a*v + 2*du*dv + u*b) : qxx/2 = du*dv := by
  rw [hu, hv] at rule
  linarith

theorem weighted_dissipation (s t h m : ℝ) (hm : m = 2*s*t + 2*h^2) :
    s*t + (2*h)^2/2 = m/2 + (2*h)^2/4 := by rw [hm]; ring

-- 21-30. Recover derivative Gram entries and the signed time anchor.
theorem gram_product (ui uj di dj s t h : ℝ) :
    s*di*dj + h*di*uj + h*ui*dj + t*ui*uj =
      s*(di*dj) + h*(di*uj + ui*dj) + t*(ui*uj) := by ring

theorem gram_recovery (s t h m2 m q g : ℝ) (hs : 0 < s)
    (law : m2 = s*g + h*m + t*q) : (m2-h*m-t*q)/s = g := by
  apply (div_eq_iff hs.ne').mpr
  linarith only [law]

theorem gram_uniqueness (s t h m2 m q g g' : ℝ) (hs : 0 < s)
    (a : m2 = s*g + h*m + t*q) (b : m2 = s*g' + h*m + t*q) : g = g' := by
  exact (gram_recovery s t h m2 m q g hs a).symm.trans (gram_recovery s t h m2 m q g' hs b)

def anchor (ν lapQ dtQ gram : ℝ) : ℝ := ν*lapQ - dtQ - 2*ν*gram

theorem time_anchor (ν u v lu lv du dv f g gram : ℝ)
    (hu : du = ν*lu - f) (hv : dv = ν*lv - g) :
    anchor ν (lu*v + u*lv + 2*gram) (du*v+u*dv) gram = f*v + u*g := by
  unfold anchor
  rw [hu,hv]
  ring

theorem anchor_contraction (a r u h f : ℝ) (law : a = r*u+h*f) :
    a*f = r*(u*f)+h*f^2 := by rw [law]; ring

theorem anchor_inverse_numerator (a b r u h f : ℝ)
    (ha : a = r*u + h*f) (hb : b = 2*r*h) :
    2*r*a - b*f = 2*r^2*u := by rw [ha,hb]; ring

theorem anchor_inverse (a b r u h f : ℝ) (hr : 0 < r)
    (ha : a = r*u + h*f) (hb : b = 2*r*h) :
    (2*r*a - b*f)/(2*r^2) = u := by
  apply (div_eq_iff (show 2*r^2 ≠ 0 by positivity)).mpr
  rw [anchor_inverse_numerator a b r u h f ha hb]
  ring

theorem anchor_unique (a b r u v h k f : ℝ) (hr : 0 < r)
    (ha : a = r*u + h*f) (hb : b = 2*r*h)
    (ha' : a = r*v + k*f) (hb' : b = 2*r*k) : u = v := by
  exact (anchor_inverse a b r u h f hr ha hb).symm.trans (anchor_inverse a b r v k f hr ha' hb')

theorem anchor_error (r e δ : ℝ) (hr : 0 < r)
    (h : 2*r*e^2 ≤ δ^2) : e^2 ≤ δ^2/(2*r) := by
  apply (le_div_iff₀ (show 0 < 2*r by positivity)).mpr
  linarith only [h]

theorem anchor_zero_obstruction (u v : ℝ) :
    (0:ℝ)*u + v*0 = 0 ∧ (0:ℝ)*(-u) + (-v)*0 = 0 := by simp

-- 31-40. The quartic energy balance and its missing estimate.
-- F = integral |u|^4, D = weighted dissipation, W = pressure work.
def quarticRate (ν D W : ℝ) := 4*(W - ν*D)

theorem pressure_absorption (ν D W R : ℝ) (h : W ≤ ν*D + R) :
    quarticRate ν D W ≤ 4*R := by unfold quarticRate; linarith

theorem pressure_threshold (ν D W : ℝ) :
    quarticRate ν D W ≤ 0 ↔ W ≤ ν*D := by
  unfold quarticRate
  constructor <;> intro h <;> linarith

theorem pressure_subcritical (ν D W θ : ℝ) (h : W ≤ θ*(ν*D)) :
    quarticRate ν D W ≤ -4*(1-θ)*ν*D := by
  unfold quarticRate
  linarith only [h]

theorem quartic_budget (F₀ F ν diss work : ℝ)
    (law : (F-F₀)/4 + ν*diss = work) (h : work ≤ ν*diss) :
    F ≤ F₀ := by linarith

theorem quartic_remainder (F₀ F ν diss work R : ℝ)
    (law : (F-F₀)/4 + ν*diss = work) (h : work ≤ ν*diss + R) :
    F ≤ F₀ + 4*R := by linarith

theorem pressure_free_decay (F₀ F ν diss : ℝ) (hν : 0 < ν) (hd : 0 < diss)
    (law : (F-F₀)/4 + ν*diss = 0) : F < F₀ := by
  linarith only [law, mul_pos hν hd]

-- For D = d², F = z², absorb an aligned tail coefficient a ≤ ν/2.
theorem centered_work_bound (a ν W R d z : ℝ)
    (ha : a ≤ ν/2) (hw : W ≤ R*d*z + a*d^2) :
    quarticRate ν (d^2) W ≤ 4*(R*d*z - (ν/2)*d^2) := by
  have h := mul_le_mul_of_nonneg_right ha (sq_nonneg d)
  unfold quarticRate
  linarith only [hw,h]

theorem aligned_tail_rate (a ν W R d z : ℝ) (hν : 0 < ν)
    (ha : a ≤ ν/2) (hw : W ≤ R*d*z + a*d^2) :
    ν*quarticRate ν (d^2) W ≤ 2*R^2*z^2 := by
  have h := mul_le_mul_of_nonneg_left (centered_work_bound a ν W R d z ha hw) hν.le
  linarith only [h, sq_nonneg (ν*d-R*z)]

theorem pressure_amplitude (p g D W ν : ℝ)
    (hν : 0 < ν) (h : W ≤ p*g) (hd : g^2 ≤ 2*D) :
    ν*quarticRate ν D W ≤ 2*p^2 := by
  unfold quarticRate
  have h1 := mul_le_mul_of_nonneg_left h hν.le
  have h2 := mul_le_mul_of_nonneg_left hd (sq_nonneg ν)
  nlinarith only [h1,h2,sq_nonneg (p-ν*g)]

theorem pressure_family_threshold (k ν : ℝ) (hk : 0 < k) :
    0 < quarticRate ν (59*k^4/8) (k^5/8) ↔ 59*ν < k := by
  have e : quarticRate ν (59*k^4/8) (k^5/8) = k^4 * (k-59*ν) / 2 := by
    unfold quarticRate
    ring
  rw [e]
  have h : 0 < k^4 := by positivity
  constructor
  · intro hp
    by_contra hbad
    have hn := mul_nonpos_of_nonneg_of_nonpos h.le (sub_nonpos.mpr (le_of_not_gt hbad))
    linarith only [hp,hn]
  · intro hp
    exact div_pos (mul_pos h (sub_pos.mpr hp)) (by norm_num)

-- 41-50. Exact scalar consequences for the three-mode family.
-- The mode-to-scalar derivation is in the accompanying paper and Python checker.
def enstrophy (a b c : ℝ) := (a^2 + b^2 + 2*c^2)/4
def loss (a b c : ℝ) := (a^2+b^2+4*c^2)/2
def transfer (a b c : ℝ) := -(a*b*c)/4
def rate (ν a b c : ℝ) := transfer a b c - ν*loss a b c

theorem enstrophy_even (a b c : ℝ) :
    enstrophy (-a) (-b) (-c) = enstrophy a b c := by unfold enstrophy; ring

theorem loss_even (a b c : ℝ) : loss (-a) (-b) (-c) = loss a b c := by
  unfold loss
  ring

theorem rate_difference (ν a b c : ℝ) :
    rate ν (-a) (-b) (-c) - rate ν a b c = a*b*c/2 := by
  unfold rate transfer loss
  ring

theorem rate_mean (ν a b c : ℝ) :
    (rate ν (-a) (-b) (-c) + rate ν a b c)/2 = -ν*loss a b c := by
  unfold rate transfer loss
  ring

theorem orientation_blind_bound (ν a b c M : ℝ)
    (hp : rate ν a b c ≤ M) (hn : rate ν (-a) (-b) (-c) ≤ M) :
    |a*b*c|/4 - ν*loss a b c ≤ M := by
  unfold rate transfer loss at hp hn
  unfold loss
  rcases le_total 0 (a*b*c) with h | h
  · rw [abs_of_nonneg h]
    linarith only [hn]
  · rw [abs_of_nonpos h]
    linarith only [hp]

theorem growth_threshold (ν k : ℝ) (hk : 0 < k) :
    0 < rate ν (-k) (-k) (-k) ↔ 12*ν < k := by
  have e : rate ν (-k) (-k) (-k) = k^2 * (k-12*ν) / 4 := by
    unfold rate transfer loss
    ring
  rw [e]
  have h : 0 < k^2 := by positivity
  constructor
  · intro hp
    by_contra hbad
    have hn := mul_nonpos_of_nonneg_of_nonpos h.le (sub_nonpos.mpr (le_of_not_gt hbad))
    linarith only [hp,hn]
  · intro hp
    exact div_pos (mul_pos h (sub_pos.mpr hp)) (by norm_num)

theorem paired_rates :
    enstrophy 16 16 16 = 256 ∧ rate 1 16 16 16 = -1792 ∧
    rate 1 (-16) (-16) (-16) = 256 := by
  norm_num [enstrophy, rate, loss, transfer]

theorem even_observation_obstruction {X : Type*} (observe : ℝ → ℝ → ℝ → X)
    (even : observe 16 16 16 = observe (-16) (-16) (-16)) :
    ¬ ∃ predict : X → ℝ, ∀ a b c : ℝ, predict (observe a b c) = rate 1 a b c := by
  rintro ⟨predict, h⟩
  have hp := h 16 16 16
  have hn := h (-16) (-16) (-16)
  rw [even, paired_rates.2.1] at hp
  rw [paired_rates.2.2] at hn
  linarith only [hp,hn]

theorem worst_error_lower (z ε : ℝ) (hp : |z - rate 1 16 16 16| ≤ ε)
    (hn : |z - rate 1 (-16) (-16) (-16)| ≤ ε) : 1024 ≤ ε := by
  rw [paired_rates.2.1] at hp
  rw [paired_rates.2.2] at hn
  linarith only [(abs_le.mp hp).2, (abs_le.mp hn).1]

theorem midpoint_sharp :
    |(-768:ℝ) - rate 1 16 16 16| = 1024 ∧
    |(-768:ℝ) - rate 1 (-16) (-16) (-16)| = 1024 := by
  rw [paired_rates.2.1, paired_rates.2.2]
  norm_num

#print axioms difference_law
#print axioms common_history_heat
#print axioms heat_mode_dissipation
#print axioms heat_mode_nonincrease
#print axioms heat_budget_contraction
#print axioms heat_budget_unique
#print axioms stress_young
#print axioms forced_difference_bound
#print axioms integrated_error
#print axioms required_history_error
#print axioms jet_norm_identity
#print axioms jet_trace_identity
#print axioms derivative_numerator
#print axioms derivative_recovery
#print axioms gradient_nonnegative
#print axioms first_jet_silent_at_zero
#print axioms jet_ill_conditioned
#print axioms stagnation_trace
#print axioms stagnation_entry
#print axioms weighted_dissipation
#print axioms gram_product
#print axioms gram_recovery
#print axioms gram_uniqueness
#print axioms time_anchor
#print axioms anchor_contraction
#print axioms anchor_inverse_numerator
#print axioms anchor_inverse
#print axioms anchor_unique
#print axioms anchor_error
#print axioms anchor_zero_obstruction
#print axioms pressure_absorption
#print axioms pressure_threshold
#print axioms pressure_subcritical
#print axioms quartic_budget
#print axioms quartic_remainder
#print axioms pressure_free_decay
#print axioms centered_work_bound
#print axioms aligned_tail_rate
#print axioms pressure_amplitude
#print axioms pressure_family_threshold
#print axioms enstrophy_even
#print axioms loss_even
#print axioms rate_difference
#print axioms rate_mean
#print axioms orientation_blind_bound
#print axioms growth_threshold
#print axioms paired_rates
#print axioms even_observation_obstruction
#print axioms worst_error_lower
#print axioms midpoint_sharp

end FactorNS056
