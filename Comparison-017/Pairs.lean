-- James Ward | Study 039 v1.0 | 2026-12-23 UTC | Research draft
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open Finset
noncomputable section
namespace JointMean
def W (r : ℕ) : ℝ := if r.Prime then Real.log r else 0
def acc (w : ℕ → ℝ) (n : ℕ) : ℝ := ∑ r ∈ Ioc 0 n, w r
def x (p : ℕ) := (5*p+3)/4
def y (p : ℕ) := (3*p+1)/2
def frac (i : ℕ) : ℝ := (i:ℝ)/(2*(i:ℝ)+1)
def g (f : ℕ → ℝ) (i : ℕ) :=
  f (2*i) + frac i * (f (2*i+1) - f (2*i)) - 2*f i
def slope (w : ℕ → ℝ) (i : ℕ) :=
  g (acc w) i - (1/2 + 1/(8*(i:ℝ)*((i:ℝ)+1)*(2*(i:ℝ)+1)))
def peak (w : ℕ → ℝ) (p : ℕ) := 3 ≤ p ∧ 0 ≤ slope w (p-1) ∧ slope w p ≤ 0
def den (i : ℕ) : ℝ := 2*(i:ℝ)*((i:ℝ)+1)
def rad (i : ℕ) := Real.sqrt (i:ℝ)
def flow (f : ℕ → ℝ) (p i : ℕ) : ℝ := f (2*i) - f (2*p) - 2*(f i - f p)
def block (f : ℕ → ℝ) (p n : ℕ) : ℝ :=
  ∑ i ∈ Ico (p+1) n, flow f p i / den i
def net (f : ℕ → ℝ) (p : ℕ) : ℝ := rad p * ((2*block f p (x p)+block f p (y p))/3)
def claim016 : Prop := ∃ N : ℕ, ∀ p ≥ N, peak W p → 233/10000 ≤ net (acc W) p
def sharedF (p : ℕ) := rad p * block (acc W) p (x p)
def outerF (p : ℕ) := rad p *
  ((∑ i ∈ Ico (x p) (y p), flow (acc W) p i / den i) / 3)
def wt (i : ℕ) : ℝ := 1 / den i
def mass (a b : ℕ) : ℝ := 1/(2*(a:ℝ)) - 1/(2*(b:ℝ))
def slots (p : ℕ) := Ico (x p+1) (y p)
def dur (p i : ℕ) := rad p / 3 * mass i (y p)
def refValue (p : ℕ) (f : ℕ → ℝ) := sharedF p + rad p *
  ((∑ i ∈ Ico (x p) (y p), (flow (acc W) p i - f i) / den i) / 3)
def amount (p : ℕ) (u : ℕ → ℝ) := ∑ i ∈ slots p, u i
def moment (p : ℕ) (d u : ℕ → ℝ) := ∑ i ∈ slots p, d i * u i
def meanD (p : ℕ) (u : ℕ → ℝ) := moment p (dur p) u / amount p u
def removed (p : ℕ) (f u v : ℕ → ℝ) : Prop :=
  f (x p) = 0 ∧ f (y p-1) = 0 ∧
  ∀ j ∈ slots p, 0 ≤ u j ∧ 0 ≤ v j ∧ f j - f (j-1) = u j - v j
def lowerTest (p : ℕ) : Prop := ∃ f u v lo hi : ℕ → ℝ, removed p f u v ∧
  (∀ j ∈ slots p, lo j ≤ dur p j ∧ dur p j ≤ hi j) ∧
  233/10000 ≤ refValue p f + moment p lo u - moment p hi v
def countOK (p k : ℕ) : Prop := 0 < k ∧ 4*(k-1)^2 < p ∧ p ≤ 4*k^2
def nSlots (p : ℕ) := y p - (x p+1)
def span (p k : ℕ) := (nSlots p-1)/k+1
def offset (p j : ℕ) := j-(x p+1)
def leftEnd (p k j : ℕ) := j - offset p j % span p k
def rightEnd (p k j : ℕ) := min (y p-1) (leftEnd p k j + span p k - 1)
def gridFloor (p k : ℕ) (f u v : ℕ → ℝ) :=
  refValue p f + moment p (fun j => dur p (rightEnd p k j)) u -
    moment p (fun j => dur p (leftEnd p k j)) v
def lineD (p a c j : ℕ) : ℝ :=
  dur p a - rad p * ((j:ℝ)-a)/(6*a*c)
def low (p k j : ℕ) := lineD p (leftEnd p k j) (leftEnd p k j) j
def high (p k j : ℕ) := lineD p (leftEnd p k j) (rightEnd p k j) j
def meanFloor (p k : ℕ) (f u v : ℕ → ℝ) :=
  refValue p f + moment p (low p k) u - moment p (high p k) v
def rise (j : ℕ) := max (W (2*j-1) - 2*W j) 0
def fall (j : ℕ) := max (2*W j - W (2*j-1)) 0
def commonMass (p : ℕ) := min (amount p rise) (amount p fall)
def share (p : ℕ) (w : ℕ → ℝ) (j : ℕ) := commonMass p / amount p w * w j
def history (p i : ℕ) :=
  ∑ j ∈ Ico (x p + 1) (i+1), (share p rise j - share p fall j)
def baseScore (p : ℕ) := refValue p (history p)
def signedPart (p : ℕ) := commonMass p * (meanD p rise - meanD p fall)
def cutoff : ℝ := 233/10000
def joint (p : ℕ) : Prop := cutoff ≤ baseScore p ∧
  baseScore p - net (acc W) p ≤ (2/3:ℝ)*(baseScore p - cutoff)
theorem overlapIdentity (p : ℕ) (hp : 3 ≤ p) :
    net (acc W) p = sharedF p + outerF p := by
  have a : p+1 ≤ x p := by unfold x; omega
  have b : x p ≤ y p := by unfold x y; omega
  have c := sum_Ico_consecutive (fun i => flow (acc W) p i / den i) a b
  unfold net sharedF outerF block
  rw [← c]
  ring

theorem massStep (i b : ℕ) (hi : 0 < i) :
    mass i b - mass (i+1) b = wt i := by
  have t : 0 < (i:ℝ) := by exact_mod_cast hi
  unfold mass wt den
  rw [Nat.cast_add_one]
  rw [show ∀ r s t : ℝ, r - t - (s-t) = r-s by intros; ring]
  field_simp
  <;> ring

theorem balances (p : ℕ) (hp : 13 ≤ p) (f u v : ℕ → ℝ) (h : removed p f u v) :
    amount p u = amount p v := by
  have a : x p + 1 ≤ y p := by unfold x y; omega
  have t (m : ℕ) (hm : x p + 1 ≤ m) :
      ∑ j ∈ Ico (x p+1) m, (f j - f (j-1)) = f (m-1) := by
    induction m, hm using Nat.le_induction with
    | base => simp [h.1]
    | succ j hj ih => rw [sum_Ico_succ_top hj,ih,Nat.add_sub_cancel]; ring
  apply sub_eq_zero.mp
  unfold amount
  rw [← sum_sub_distrib, ← h.2.1, ← t _ a]
  exact sum_congr rfl (fun j hj => (h.2.2 j hj).2.2.symm)

theorem abelLoss (p : ℕ) (hp : 13 ≤ p) (f u v : ℕ → ℝ) (h : removed p f u v) :
    net (acc W) p - refValue p f = moment p (dur p) u - moment p (dur p) v := by
  have a : x p + 1 ≤ y p := by unfold x y; omega
  have t (m : ℕ) (hm : x p+1 ≤ m) :
      (∑ j ∈ Ico (x p+1) m, mass j (y p)*(f j - f (j-1))) =
      (∑ j ∈ Ico (x p+1) m, f j / den j) + mass m (y p)*f (m-1) := by
    induction m, hm using Nat.le_induction with
    | base => simp [h.1]
    | succ j hj ih =>
      rw [sum_Ico_succ_top hj,sum_Ico_succ_top hj,ih,Nat.add_sub_cancel]
      have k := congrArg (fun z : ℝ => z * f j) (massStep j (y p) (by omega))
      unfold wt at k
      rw [show 1 / den j * f j = f j / den j by ring] at k
      linarith only [k]
  have w : moment p (dur p) u - moment p (dur p) v =
      rad p / 3 * ∑ j ∈ Ico (x p+1) (y p), mass j (y p)*(f j-f (j-1)) := by
    unfold moment slots
    rw [← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [(h.2.2 j hj).2.2]
    unfold dur
    ring
  rw [w,t _ a,h.2.1,mul_zero,add_zero,overlapIdentity p (by omega)]
  have e := sum_Ico_consecutive (fun i => f i / den i) (show x p ≤ x p+1 by omega) a
  rw [sum_Ico_succ_top (le_refl (x p)),show Ico (x p) (x p) = ∅ by simp,sum_empty,h.1,zero_div,zero_add,zero_add] at e
  unfold refValue outerF
  simp_rw [sub_div]
  rw [sum_sub_distrib]
  linarith only [congrArg (fun z : ℝ => rad p * z) e]

theorem meanMoment (p : ℕ) (u : ℕ → ℝ) (hu : ∀ i ∈ slots p, 0 ≤ u i) :
    amount p u * meanD p u = moment p (dur p) u := by
  by_cases k : amount p u = 0
  · have h := (sum_eq_zero_iff_of_nonneg hu).mp k
    rw [k,zero_mul]
    symm
    apply sum_eq_zero
    intro j hj
    rw [h j hj,mul_zero]
  · unfold meanD
    field_simp

theorem separation (p : ℕ) (hp : 13 ≤ p) (f u v : ℕ → ℝ) (h : removed p f u v) :
    net (acc W) p - refValue p f = amount p u * (meanD p u - meanD p v) := by
  rw [abelLoss p hp f u v h,mul_sub,meanMoment p u (fun j hj => (h.2.2 j hj).1),
    balances p hp f u v h,meanMoment p v (fun j hj => (h.2.2 j hj).2.1)]

theorem momentBound (p : ℕ) (u l r : ℕ → ℝ) (hu : ∀ i ∈ slots p, 0 ≤ u i)
    (hl : ∀ i ∈ slots p, l i ≤ r i) : moment p l u ≤ moment p r u :=
  sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right (hl j hj) (hu j hj))

theorem separationFloor (p : ℕ) (hp : 13 ≤ p) (f u v l r : ℕ → ℝ) (h : removed p f u v)
    (e : ∀ j ∈ slots p, l j ≤ dur p j ∧ dur p j ≤ r j) :
    refValue p f + moment p l u - moment p r v ≤ net (acc W) p := by
  linarith only [abelLoss p hp f u v h,
    momentBound p u l (dur p) (fun j hj => (h.2.2 j hj).1) (fun j hj => (e j hj).1),
    momentBound p v (dur p) r (fun j hj => (h.2.2 j hj).2.1) (fun j hj => (e j hj).2)]

theorem rangeLoss (p : ℕ) (hp : 13 ≤ p) (f u v : ℕ → ℝ) (h : removed p f u v)
    (l r : ℝ) (e : ∀ j ∈ slots p, l ≤ dur p j ∧ dur p j ≤ r) :
    |net (acc W) p - refValue p f| ≤ amount p u * (r-l) := by
  have b (w : ℕ → ℝ) (hw : ∀ i ∈ slots p, 0 ≤ w i) :
      l * amount p w ≤ moment p (dur p) w ∧ moment p (dur p) w ≤ r * amount p w := by
    unfold amount moment
    rw [mul_sum,mul_sum]
    exact ⟨sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right (e j hj).1 (hw j hj)),
      sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right (e j hj).2 (hw j hj))⟩
  have a := b u (fun j hj => (h.2.2 j hj).1)
  have c := b v (fun j hj => (h.2.2 j hj).2.1)
  rw [← balances p hp f u v h] at c
  rw [abelLoss p hp f u v h,abs_le]
  constructor <;> linarith only [a.1,a.2,c.1,c.2]

theorem lostMovement (p : ℕ) (hp : 13 ≤ p) (f u v a b : ℕ → ℝ) (h : removed p f u v)
    (e : ∀ j ∈ slots p, |a j| - |b j| = u j + v j) :
    (∑ j ∈ slots p, |a j|) - (∑ j ∈ slots p, |b j|) = 2 * amount p u := by
  rw [← sum_sub_distrib, sum_congr rfl e,sum_add_distrib]
  change amount p u + amount p v = _
  rw [← balances p hp f u v h]
  ring

theorem eventualSeparation (h : ∃ n : ℕ, ∀ p ≥ n, peak W p → lowerTest p) : claim016 := by
  obtain ⟨n,h⟩ := h
  refine ⟨max n 13, fun p hp pk => ?_⟩
  obtain ⟨f,u,v,l,r,e,k,z⟩ := h p (by omega) pk
  exact z.trans (separationFloor p (by omega) f u v l r e k)
theorem resolution (p : ℕ) (hp : 13 ≤ p) (f u v l r : ℕ → ℝ) (h : removed p f u v)
    (δ : ℝ) (e : ∀ j ∈ slots p, l j ≤ dur p j ∧ dur p j ≤ r j ∧ r j - l j ≤ δ) :
    net (acc W) p - (refValue p f + moment p l u - moment p r v) ≤
      2 * amount p u * δ := by
  have a := momentBound p u (dur p) (fun i => l i + δ) (fun j hj => (h.2.2 j hj).1)
    (fun j hj => by linarith only [(e j hj).2.1,(e j hj).2.2])
  have b := momentBound p v r (fun i => dur p i + δ) (fun j hj => (h.2.2 j hj).2.1)
    (fun j hj => by linarith only [(e j hj).1,(e j hj).2.2])
  have t (w z : ℕ → ℝ) : moment p (fun i => z i + δ) w =
      moment p z w + δ * amount p w := by
    unfold moment amount
    simp_rw [add_mul]
    rw [sum_add_distrib,mul_sum]
  rw [t] at a
  rw [t,← balances p hp f u v h] at b
  linarith only [a,b,abelLoss p hp f u v h]
theorem gridIndex (p k j : ℕ) (hk : countOK p k) (hj : j ∈ slots p) :
    offset p j / span p k < k := by
  have a := hk.1
  have b : offset p j < nSlots p := by
    obtain ⟨u,v⟩ := mem_Ico.mp hj
    unfold offset nSlots
    omega
  have t : nSlots p - 1 < span p k * k := by
    rw [← Nat.div_lt_iff_lt_mul a]
    unfold span
    omega
  apply (Nat.div_lt_iff_lt_mul (show 0 < span p k by exact Nat.zero_lt_succ _)).mpr
  rw [Nat.mul_comm] at t
  omega

theorem gridPosition (p k j : ℕ) (hj : j ∈ slots p) :
    x p+1 ≤ leftEnd p k j ∧ leftEnd p k j ≤ j ∧ j ≤ rightEnd p k j ∧
    rightEnd p k j - leftEnd p k j ≤ span p k - 1 := by
  obtain ⟨a,b⟩ := mem_Ico.mp hj
  have h := Nat.mod_le (offset p j) (span p k)
  have t := Nat.mod_lt (offset p j) (show 0 < span p k by exact Nat.zero_lt_succ _)
  unfold rightEnd leftEnd
  unfold offset at h t ⊢
  omega

theorem gridSpan (p k : ℕ) (hp : 13 ≤ p) (hk : countOK p k) :
    rad p * ((span p k - 1 : ℕ) : ℝ) ≤ (p:ℝ)/2 := by
  have t : 4*(k*(span p k-1)) ≤ p := by
    unfold span
    rw [Nat.add_sub_cancel]
    have b := Nat.mul_div_le (nSlots p-1) k
    unfold nSlots x y at b ⊢
    omega
  have a : (4:ℝ)*(k*((span p k - 1 : ℕ) : ℝ)) ≤ p := by exact_mod_cast t
  have b : (p:ℝ) ≤ 4*(k:ℝ)^2 := by exact_mod_cast hk.2.2
  have c : rad p ≤ 2*(k:ℝ) := by
    unfold rad
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by linarith⟩
  linarith only [a,mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α := ℝ) (span p k-1))]

theorem durationDiff (p a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    dur p a - dur p b = rad p * ((b:ℝ)-a) / (6*a*b) := by
  have aa : 0 < (a:ℝ) := by exact_mod_cast ha
  have bb : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  unfold dur mass
  rw [← mul_sub, sub_sub_sub_cancel_right]
  field_simp
  <;> ring

theorem decreasing (p a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    dur p b ≤ dur p a := by
  apply sub_nonneg.mp
  rw [durationDiff p a b ha hab]
  have h : 0 ≤ (b:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast hab)
  unfold rad
  positivity

theorem gridWidth (p k j : ℕ) (hp : 13 ≤ p) (hk : countOK p k) (hj : j ∈ slots p) :
    dur p (leftEnd p k j) - dur p (rightEnd p k j) ≤ 4/(75*(p:ℝ)) := by
  obtain ⟨ha,hb,hc,hd⟩ := gridPosition p k j hj
  let a := leftEnd p k j
  let b := rightEnd p k j
  have ab : a ≤ b := hb.trans hc
  have h : 5*p ≤ 4*a := by unfold x at ha; change 5*p ≤ 4*leftEnd p k j; omega
  have pa : 0 < a := by omega
  have A : 0 < (a:ℝ) := by exact_mod_cast pa
  have B : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have P : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have H : 5*(p:ℝ) ≤ 4*a := by exact_mod_cast h
  have K : 5*(p:ℝ) ≤ 4*b := by exact_mod_cast (show 5*p ≤ 4*b by omega)
  have d : (b:ℝ)-a ≤ ((span p k-1 : ℕ) : ℝ) := by
    rw [← Nat.cast_sub ab]
    exact_mod_cast hd
  have u := (mul_le_mul_of_nonneg_left d (show 0 ≤ rad p by unfold rad; positivity)).trans (gridSpan p k hp hk)
  rw [durationDiff p a b pa ab]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_right u P.le,mul_le_mul H K (by positivity) (by positivity : (0:ℝ) ≤ 4*a)]

theorem gridEstimate (p k : ℕ) (hp : 13 ≤ p) (hk : countOK p k) (f u v : ℕ → ℝ)
    (h : removed p f u v) :
    gridFloor p k f u v ≤ net (acc W) p ∧
    net (acc W) p - gridFloor p k f u v ≤ 8 * amount p u / (75*p) := by
  have e (j : ℕ) (hj : j ∈ slots p) :
      dur p (rightEnd p k j) ≤ dur p j ∧ dur p j ≤ dur p (leftEnd p k j) := by
    obtain ⟨ha,hb,hc,_⟩ := gridPosition p k j hj
    exact ⟨decreasing p _ _ (by omega) hc,decreasing p _ _ (by omega) hb⟩
  unfold gridFloor
  constructor
  · exact separationFloor p hp f u v _ _ h e
  · have z := resolution p hp f u v (fun j => dur p (rightEnd p k j))
      (fun j => dur p (leftEnd p k j)) h (4/(75*(p:ℝ)))
      (fun j hj => ⟨(e j hj).1,(e j hj).2,gridWidth p k j hp hk hj⟩)
    exact z.trans_eq (by ring)
theorem lines (p a b j : ℕ) (ha : 0 < a) (hj : a ≤ j) (hb : j ≤ b) :
    lineD p a a j ≤ dur p j ∧ dur p j ≤ lineD p a b j ∧
    lineD p a b j - lineD p a a j =
      (dur p a - dur p b) * (((j:ℝ)-a)/a) := by
  have A : 0 < (a:ℝ) := by exact_mod_cast ha
  have B : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have J : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have I : (a:ℝ) ≤ j := by exact_mod_cast hj
  have K : (j:ℝ) ≤ b := by exact_mod_cast hb
  have e := durationDiff p a j ha hj
  have t : 0 ≤ rad p * ((j:ℝ)-a) := mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr I)
  unfold lineD
  refine ⟨?_,?_,?_⟩
  · linarith only [e,div_le_div_of_nonneg_left t (by positivity : (0:ℝ) < 6*a*a)
      (mul_le_mul_of_nonneg_left I (by positivity : (0:ℝ) ≤ 6*a))]
  · linarith only [e,div_le_div_of_nonneg_left t (by positivity : (0:ℝ) < 6*a*j)
      (mul_le_mul_of_nonneg_left K (by positivity : (0:ℝ) ≤ 6*a))]
  · rw [durationDiff p a b ha (hj.trans hb)]
    field_simp
    <;> ring

theorem meanWidth (p k j : ℕ) (hp : 13 ≤ p) (hk : countOK p k) (hj : j ∈ slots p) :
    low p k j ≤ dur p j ∧ dur p j ≤ high p k j ∧
    high p k j - low p k j ≤ 8 / (375 * p * rad p) := by
  obtain ⟨ha,hb,hc,hd⟩ := gridPosition p k j hj
  let a := leftEnd p k j
  have h : 5*p ≤ 4*a := by unfold x at ha; change 5*p ≤ 4*leftEnd p k j; omega
  have pa : 0 < a := by omega
  have A : 0 < (a:ℝ) := by exact_mod_cast pa
  have P : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have H : 5*(p:ℝ) ≤ 4*a := by exact_mod_cast h
  have R : 0 < rad p := Real.sqrt_pos.2 P
  have I : (a:ℝ) ≤ j := by exact_mod_cast hb
  have d : (j:ℝ)-a ≤ ((span p k-1 : ℕ) : ℝ) := by
    rw [← Nat.cast_sub hb]
    exact_mod_cast (show j - leftEnd p k j ≤ span p k - 1 by omega)
  have z : ((j:ℝ)-a)/a ≤ 2/(5*rad p) := by
    apply (div_le_div_iff₀ A (by positivity)).mpr
    linarith only [H,(mul_le_mul_of_nonneg_left d R.le).trans (gridSpan p k hp hk)]
  obtain ⟨l,r,t⟩ := lines p a _ j pa hb hc
  refine ⟨l,r,?_⟩
  unfold high low
  rw [t]
  exact (mul_le_mul (gridWidth p k j hp hk hj) z (div_nonneg (sub_nonneg.mpr I) A.le)
    (by positivity)).trans_eq (by ring)

theorem meanEstimate (p k : ℕ) (hp : 13 ≤ p) (hk : countOK p k) (f u v : ℕ → ℝ)
    (h : removed p f u v) :
    meanFloor p k f u v ≤ net (acc W) p ∧
    net (acc W) p - meanFloor p k f u v ≤ 16 * amount p u / (375 * p * rad p) := by
  constructor
  · exact separationFloor p hp f u v _ _ h (fun j hj =>
      ⟨(meanWidth p k j hp hk hj).1,(meanWidth p k j hp hk hj).2.1⟩)
  · exact (resolution p hp f u v (low p k) (high p k) h _ (fun j hj =>
      meanWidth p k j hp hk hj)).trans_eq (by ring)
open Filter
open scoped Topology

theorem primeMass (p : ℕ) (hp : 13 ≤ p) (u : ℕ → ℝ)
    (hu : ∀ j ∈ slots p, u j ≤ W (2*j-1)) :
    amount p u ≤ (p:ℝ) * Real.log (3*p) := by
  have P : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have L : 0 ≤ Real.log (3*p) := Real.log_nonneg (by linarith)
  have n : (slots p).card ≤ p := by
    unfold slots x y
    rw [Nat.card_Ico]
    omega
  calc
    _ ≤ ∑ _j ∈ slots p, Real.log (3*p) := by
      apply sum_le_sum
      intro j hj
      apply (hu j hj).trans
      unfold W
      split
      · obtain ⟨a,b⟩ := mem_Ico.mp hj
        unfold x at a
        unfold y at b
        apply Real.log_le_log
        · exact_mod_cast (show 0 < 2*j-1 by omega)
        · exact_mod_cast (show 2*j-1 ≤ 3*p by omega)
      · exact L
    _ = ((slots p).card:ℝ) * Real.log (3*p) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast n) L

theorem capLimit :
    Tendsto (fun p : ℕ => 16 * Real.log (3*(p:ℝ)) / (375 * rad p)) atTop (𝓝 0) := by
  have t : Tendsto (fun p : ℕ => rad p) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (show Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop from by
      apply tendsto_atTop.2
      intro r
      obtain ⟨n, hn⟩ := exists_nat_gt r
      filter_upwards [eventually_ge_atTop n] with m hm
      exact hn.le.trans (by exact_mod_cast hm))
  have a : Tendsto (fun p : ℕ => Real.log (rad p) / rad p) atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp t
  have b : Tendsto (fun p : ℕ => Real.log 3 / rad p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop t
  have c := (b.add (a.const_mul 2)).const_mul (16/375 : ℝ)
  rw [mul_zero, add_zero, mul_zero] at c
  apply c.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with p hp
  have P : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  simp only [rad, Real.log_mul (by positivity : (3:ℝ) ≠ 0) P.ne', Real.log_sqrt P.le]
  ring

theorem vanishing (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, ∀ k : ℕ, countOK p k → ∀ f u v : ℕ → ℝ,
    removed p f u v → (∀ j ∈ slots p, u j ≤ W (2*j-1)) →
    0 ≤ net (acc W) p - meanFloor p k f u v ∧ net (acc W) p - meanFloor p k f u v < ε := by
  filter_upwards [eventually_ge_atTop (13 : ℕ),capLimit.eventually (gt_mem_nhds he)] with p hp h
  intro k hk f u v hr hu
  have P : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have R : 0 < rad p := Real.sqrt_pos.2 P
  have z := meanEstimate p k hp hk f u v hr
  refine ⟨sub_nonneg.mpr z.1,z.2.trans_lt (lt_of_le_of_lt ?_ h)⟩
  change 16 * amount p u / (375 * p * rad p) ≤ 16 * Real.log (3*p) / (375 * rad p)
  calc
    _ ≤ 16 * ((p:ℝ) * Real.log (3*p)) / (375 * p * rad p) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (primeMass p hp u hu) (by positivity)) (by positivity)
    _ = _ := by field_simp

theorem requiredGap (p : ℕ) (hp : 13 ≤ p) (f u v : ℕ → ℝ)
    (h : removed p f u v) (hm : 0 < amount p u) :
    233/10000 ≤ net (acc W) p ↔
    (233/10000 - refValue p f)/amount p u ≤ meanD p u - meanD p v := by
  rw [div_le_iff₀ hm,mul_comm _ (amount p u),← separation p hp f u v h]
  exact (sub_le_sub_iff_right _).symm
theorem shareFacts (p : ℕ) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hle : commonMass p ≤ amount p w) :
    amount p (share p w) = commonMass p ∧ (∀ j, 0 ≤ share p w j) ∧
    moment p (dur p) (share p w) = commonMass p * meanD p w := by
  have a : 0 ≤ amount p w := sum_nonneg (fun i _ => hw i)
  have b : 0 ≤ commonMass p := le_min (sum_nonneg (fun i _ => le_max_right _ _))
    (sum_nonneg (fun i _ => le_max_right _ _))
  refine ⟨?_,fun j => mul_nonneg (div_nonneg b a) (hw j),?_⟩
  · change (∑ j ∈ slots p, (commonMass p / amount p w) * w j) = _
    rw [← Finset.mul_sum]
    change commonMass p / amount p w * amount p w = _
    by_cases z : amount p w = 0
    · rw [z,mul_zero,le_antisymm (hle.trans z.le) b]
    · exact div_mul_cancel₀ _ z
  · calc
      _ = (commonMass p / amount p w) * moment p (dur p) w := by
        unfold moment share
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by unfold meanD; ring

theorem actualHistory (p : ℕ) (hp : 13 ≤ p) :
    removed p (history p) (share p rise) (share p fall) := by
  have r := shareFacts p rise (fun _ => le_max_right _ _) (min_le_left _ _)
  have s := shareFacts p fall (fun _ => le_max_right _ _) (min_le_right _ _)
  refine ⟨by simp [history],?_,?_⟩
  · unfold history
    rw [Nat.sub_add_cancel (show 1 ≤ y p by unfold y; omega),sum_sub_distrib]
    exact sub_eq_zero.mpr (r.1.trans s.1.symm)
  · intro j hj
    refine ⟨r.2.1 j,s.2.1 j,?_⟩
    have a := (mem_Ico.mp hj).1
    unfold history
    rw [Nat.sub_add_cancel (show 1 ≤ j by omega),sum_Ico_succ_top a]
    ring

theorem actualSplit (p : ℕ) (hp : 13 ≤ p) :
    net (acc W) p = baseScore p + signedPart p := by
  have r := shareFacts p rise (fun _ => le_max_right _ _) (min_le_left _ _)
  have s := shareFacts p fall (fun _ => le_max_right _ _) (min_le_right _ _)
  have z := abelLoss p hp _ _ _ (actualHistory p hp)
  rw [r.2.2,s.2.2] at z
  unfold baseScore signedPart
  linarith only [z]

theorem jointIff (p : ℕ) (hp : 13 ≤ p) :
    joint p ↔ -2*(net (acc W) p - cutoff) ≤ signedPart p ∧
      signedPart p ≤ net (acc W) p - cutoff := by
  have z := actualSplit p hp
  unfold joint
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith only [a,b,z]

theorem jointTarget (p : ℕ) (h : joint p) :
    cutoff + (baseScore p - cutoff)/3 ≤ net (acc W) p := by
  linarith only [h.2]

theorem sharedSufficient (h : ∃ n : ℕ, ∀ p ≥ n, peak W p → joint p) : claim016 := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n,?_⟩
  intro p hp ht
  have a := hn p hp ht
  change cutoff ≤ _
  linarith only [a.1,jointTarget p a]
theorem positiveBranch (p : ℕ) (hp : 13 ≤ p) (hc : 0 ≤ signedPart p) :
    joint p ↔ cutoff ≤ baseScore p := by
  refine ⟨fun h => h.1, fun b => ⟨b,?_⟩⟩
  linarith only [actualSplit p hp,hc,b]

theorem negativeBranch (p : ℕ) (hp : 13 ≤ p) (hc : signedPart p ≤ 0) :
    joint p ↔ baseScore p - net (acc W) p ≤ (2/3:ℝ)*(baseScore p - cutoff) := by
  refine ⟨fun h => h.2, fun b => ⟨?_,b⟩⟩
  linarith only [actualSplit p hp,hc,b]

theorem zeroBranch (p : ℕ) (hp : 13 ≤ p) (hc : signedPart p = 0) :
    joint p ↔ cutoff ≤ net (acc W) p := by
  rw [positiveBranch p hp hc.ge,actualSplit p hp,hc,add_zero]

theorem branches (p : ℕ) (hp : 13 ≤ p) :
    joint p ↔ (0 ≤ signedPart p → cutoff ≤ baseScore p) ∧
      (signedPart p < 0 → baseScore p - net (acc W) p ≤ (2/3:ℝ)*(baseScore p - cutoff)) := by
  refine ⟨fun h => ⟨fun _ => h.1,fun _ => h.2⟩,?_⟩
  intro h
  rcases le_or_gt 0 (signedPart p) with a | a
  · exact (positiveBranch p hp a).2 (h.1 a)
  · exact (negativeBranch p hp a.le).2 (h.2 a)

theorem centerSquare (d c : ℝ) :
    (-2*d ≤ c ∧ c ≤ d) ↔ (0 ≤ d ∧ (2*c+d)^2 ≤ 9*d^2) := by
  constructor
  · rintro ⟨l,r⟩
    exact ⟨by linarith,by linarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r)]⟩
  · rintro ⟨h,b⟩
    constructor
    · by_contra! t
      have k : 0 < d-c := by linarith
      linarith only [b,mul_pos (sub_pos.mpr t) k]
    · by_contra! t
      have k : 0 < c+2*d := by linarith
      linarith only [b,mul_pos (sub_pos.mpr t) k]

theorem squareMargin (p : ℕ) (hp : 13 ≤ p) :
    joint p ↔ 0 ≤ net (acc W) p - cutoff ∧
      (2*signedPart p + (net (acc W) p - cutoff))^2 ≤ 9*(net (acc W) p - cutoff)^2 :=
  (jointIff p hp).trans (centerSquare _ _)

theorem referenceSquare (p : ℕ) (hp : 13 ≤ p) :
    joint p ↔ 0 ≤ baseScore p - cutoff ∧
      9 * (max 0 (-signedPart p))^2 ≤ 4*(baseScore p - cutoff)^2 := by
  have z := actualSplit p hp
  rcases le_total 0 (signedPart p) with h | h
  · rw [positiveBranch p hp h,max_eq_left (neg_nonpos.mpr h)]
    exact ⟨fun a => ⟨sub_nonneg.mpr a,by linarith only [sq_nonneg (baseScore p - cutoff)]⟩,
      fun a => sub_nonneg.mp a.1⟩
  · rw [max_eq_right (neg_nonneg.mpr h)]
    constructor
    · intro a
      have r : 0 ≤ 2*(baseScore p-cutoff)+3*signedPart p := by linarith only [a.2,z]
      have t : 0 ≤ 2*(baseScore p-cutoff)-3*signedPart p := by linarith only [a.1,h]
      exact ⟨sub_nonneg.mpr a.1,by linarith only [mul_nonneg r t]⟩
    · rintro ⟨a,b⟩
      apply (negativeBranch p hp h).2
      by_contra! t
      have r : 0 < -3*signedPart p-2*(baseScore p-cutoff) := by linarith only [z,t]
      have s : 0 < -3*signedPart p+2*(baseScore p-cutoff) := by linarith only [a,r]
      linarith only [b,mul_pos r s]

theorem eventualBranches
    (pos : ∃ n : ℕ, ∀ p ≥ n, peak W p → 0 ≤ signedPart p → cutoff ≤ baseScore p)
    (neg : ∃ n : ℕ, ∀ p ≥ n, peak W p → signedPart p < 0 →
      baseScore p - net (acc W) p ≤ (2/3:ℝ)*(baseScore p - cutoff)) : claim016 := by
  obtain ⟨a,ha⟩ := pos
  obtain ⟨b,hb⟩ := neg
  apply sharedSufficient
  refine ⟨max 13 (max a b),?_⟩
  intro p hp ht
  exact (branches p (by omega)).2 ⟨ha p (by omega) ht,hb p (by omega) ht⟩
end JointMean
