-- James Ward | Study 041 v1.0 | 2026-12-23 UTC | Research draft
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
def proportion (p : ℕ) (w : ℕ → ℝ) := commonMass p / amount p w
def prefixMass (p i : ℕ) (w : ℕ → ℝ) := ∑ j ∈ Ico (x p + 1) (i+1), w j
def chord (p i : ℕ) : ℝ := ((i:ℝ)-x p) / ((y p:ℝ)-1-x p)
def deviation (p i : ℕ) (w : ℕ → ℝ) :=
  prefixMass p i w - amount p w * chord p i
def area (p : ℕ) (w : ℕ → ℝ) :=
  rad p / 3 * ∑ i ∈ Ico (x p) (y p), deviation p i w / den i
def cheap (p : ℕ) := area p rise - area p fall
def corrected (p : ℕ) :=
  proportion p rise * area p rise - proportion p fall * area p fall
def radius (p : ℕ) :=
  |(proportion p rise - 1) * area p rise| + |(proportion p fall - 1) * area p fall|
def updateRadius (r estimate truth : ℝ) := max r |truth-estimate|
def decideSign (s r : ℝ) : Option Bool :=
  if r < s then some true else if s < -r then some false else none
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

theorem firstShift (avg start last jump : ℝ) :
    avg - (start+last)/2 - jump/2 = avg - ((start+jump)+last)/2 := by ring

theorem scaleMass (p : ℕ) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : commonMass p ≤ amount p w) :
    proportion p w * amount p w = commonMass p := by
  have e := (shareFacts p w hw h).1
  change (∑ i ∈ slots p, proportion p w * w i) = _ at e
  rw [← mul_sum] at e
  exact e

theorem centeredPath (p i : ℕ) :
    proportion p rise * deviation p i rise - proportion p fall * deviation p i fall =
      history p i := by
  have a := scaleMass p rise (fun _ => le_max_right _ _) (min_le_left _ _)
  have b := scaleMass p fall (fun _ => le_max_right _ _) (min_le_right _ _)
  unfold deviation
  rw [mul_sub,mul_sub,← mul_assoc (proportion p rise) (amount p rise) (chord p i),
      ← mul_assoc (proportion p fall) (amount p fall) (chord p i),a,b]
  unfold prefixMass history
  rw [mul_sum,mul_sum,sum_sub_distrib]
  unfold proportion share
  ring

theorem recoverScore (p : ℕ) (hp : 13 ≤ p) :
    baseScore p + corrected p = net (acc W) p := by
  rw [overlapIdentity p (by omega)]
  unfold baseScore refValue corrected area outerF
  have e : (∑ i ∈ Ico (x p) (y p), (flow (acc W) p i - history p i) / den i) =
      (∑ i ∈ Ico (x p) (y p), flow (acc W) p i / den i) -
      (proportion p rise * (∑ i ∈ Ico (x p) (y p), deviation p i rise / den i) -
       proportion p fall * (∑ i ∈ Ico (x p) (y p), deviation p i fall / den i)) := by
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [← centeredPath p i]
    ring
  rw [e]
  ring

theorem recoverDirection (p : ℕ) (hp : 13 ≤ p) :
    corrected p = signedPart p := by
  exact add_left_cancel ((recoverScore p hp).trans (actualSplit p hp))

theorem errorControl (p : ℕ) (hp : 13 ≤ p) :
    |signedPart p - cheap p| ≤ radius p := by
  rw [← recoverDirection p hp]
  unfold corrected cheap radius
  rw [show proportion p rise * area p rise - proportion p fall * area p fall -
        (area p rise - area p fall) =
        (proportion p rise - 1)*area p rise - (proportion p fall - 1)*area p fall by ring]
  exact abs_sub _ _

theorem updateCovers (r s t : ℝ) :
    r ≤ updateRadius r s t ∧ |t-s| ≤ updateRadius r s t :=
  ⟨le_max_left _ _,le_max_right _ _⟩

theorem safeSign (s r t : ℝ) (e : |t-s| ≤ r) :
    (decideSign s r = some true → 0 < t) ∧ (decideSign s r = some false → t < 0) := by
  obtain ⟨lo,hi⟩ := abs_le.mp e
  unfold decideSign
  split
  · exact ⟨fun _ => by linarith,fun h => by contradiction⟩
  · split
    · exact ⟨fun h => by contradiction,fun _ => by linarith⟩
    · simp

theorem primeDecision (p : ℕ) (hp : 13 ≤ p) :
    (decideSign (cheap p) (radius p) = some true → 0 < signedPart p) ∧
    (decideSign (cheap p) (radius p) = some false → signedPart p < 0) :=
  safeSign _ _ _ (errorControl p hp)

theorem eventualCorrected :
    claim016 ↔ ∃ n : ℕ, ∀ p ≥ n, peak W p → cutoff ≤ baseScore p + corrected p := by
  constructor
  · rintro ⟨n,h⟩
    refine ⟨max 13 n,?_⟩
    intro p hp ht
    rw [recoverScore p (by omega)]
    exact h p (by omega) ht
  · rintro ⟨n,h⟩
    refine ⟨max 13 n,?_⟩
    intro p hp ht
    rw [← recoverScore p (by omega)]
    exact h p (by omega) ht
theorem conservativeMemory (s r t prior : ℝ) (e : |t-s| ≤ r) :
    (decideSign s (max r prior) = some true → 0 < t) ∧
    (decideSign s (max r prior) = some false → t < 0) :=
  safeSign _ _ _ (e.trans (le_max_left r prior))

theorem certifiedFloor (p : ℕ) (hp : 13 ≤ p) :
    baseScore p + cheap p - radius p ≤ net (acc W) p := by
  have h := (abs_le.mp (errorControl p hp)).1
  linarith only [actualSplit p hp,h]

theorem lateFromFloor
    (h : ∃ n : ℕ, ∀ p ≥ n, peak W p → cutoff ≤ baseScore p + cheap p - radius p) :
    claim016 := by
  obtain ⟨n,h⟩ := h
  refine ⟨max 13 n,?_⟩
  intro p hp ht
  exact (h p (by omega) ht).trans (certifiedFloor p (by omega))

theorem fullSide (p : ℕ) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (h : commonMass p = amount p w) :
    (proportion p w - 1) * area p w = 0 := by
  unfold proportion
  rw [h]
  by_cases hz : amount p w = 0
  · have zero : ∀ j ∈ slots p, w j = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun j _ => hw j)).mp hz
    have ha : area p w = 0 := by
      unfold area
      refine mul_eq_zero.mpr (Or.inr ?_)
      apply sum_eq_zero
      intro i hi
      have seen : prefixMass p i w = 0 := by
        apply sum_eq_zero
        intro j hj
        apply zero
        simp only [slots,mem_Ico] at *
        omega
      simp [deviation,seen,hz]
    rw [ha,mul_zero]
  · rw [div_self hz,sub_self,zero_mul]

theorem exactRadius (p : ℕ) : radius p = |corrected p - cheap p| := by
  unfold radius corrected cheap
  rw [show proportion p rise * area p rise - proportion p fall * area p fall -
     (area p rise - area p fall) = (proportion p rise - 1)*area p rise -
     (proportion p fall - 1)*area p fall by ring]
  rcases le_total (amount p rise) (amount p fall) with h|h
  · rw [fullSide p rise (fun _ => le_max_right _ _) (min_eq_left h)]
    simp
  · rw [fullSide p fall (fun _ => le_max_right _ _) (min_eq_right h)]
    simp

theorem reflectedTest (p : ℕ) (hp : 13 ≤ p) (t : ℝ) :
    t ≤ baseScore p + cheap p - radius p ↔
    t ≤ net (acc W) p ∧ net (acc W) p ≤ 2*(baseScore p + cheap p)-t := by
  rw [exactRadius, ← recoverScore p hp, le_sub_comm, abs_le]
  constructor
  · rintro ⟨a,b⟩
    constructor <;> linarith
  · rintro ⟨a,b⟩
    constructor <;> linarith
end JointMean
