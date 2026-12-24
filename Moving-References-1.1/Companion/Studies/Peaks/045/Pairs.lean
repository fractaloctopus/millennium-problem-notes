-- James Ward | Study 045 v1.0 | 2026-12-24 UTC | Research draft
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
def spanR (p : ℕ) : ℝ := (y p:ℝ)-1-x p
def chordMass (p : ℕ) := ∑ i ∈ Ico (x p) (y p), chord p i / den i
def lowerMass (p : ℕ) :=
  (Real.log ((y p:ℝ)+1) - Real.log ((x p:ℝ)+1) -
    2*(x p:ℝ)*mass (x p) (y p))/(2*spanR p)
def allowance (p : ℕ) := rad p / 3 * (mass (x p) (y p) - lowerMass p)
def budget (p : ℕ) := |amount p rise - amount p fall| * allowance p
def endScale (p : ℕ) := rad p / 3 * max
  (chordMass p - wt (y p - 1)) (mass (x p) (y p) - wt (x p) - chordMass p)
def endBudget (p : ℕ) := |amount p rise - amount p fall| * endScale p
def combined (p : ℕ) := min (budget p) (endBudget p)
def raw (j : ℕ) := acc W (2*j) - 2*acc W j
def cap (j : ℕ) := (1/2 + 1/(8*(j:ℝ)*((j:ℝ)+1)*(2*(j:ℝ)+1))) -
  frac j * (acc W (2*j+1) - acc W (2*j))
def bottom (p : ℕ) := cap (p-1) + (raw p - raw (p-1))
def anchored (p : ℕ) (b : ℝ) := rad p *
  (∑ i ∈ Ico (p+1) (x p), (raw i - b) / den i) + rad p *
  ((∑ i ∈ Ico (x p) (y p), (raw i - b - history p i) / den i) / 3)
def sensitivity (p : ℕ) := rad p * (mass (p+1) (x p) + mass (x p) (y p)/3)
def weigh (p : ℕ) (v : ℕ → ℝ) := rad p *
  (∑ i ∈ Ico (p+1) (x p), v i / den i) + rad p *
  ((∑ i ∈ Ico (x p) (y p), v i / den i) / 3)
def past (p i : ℕ) := acc W (2*p+1) - 2*acc W i + 2*((i:ℝ)-p) - cap p
def future (p i : ℕ) := acc W (2*i) - acc W (2*p+1) - 2*((i:ℝ)-p)
def needed (p : ℕ) := cutoff - weigh p (past p) + slope W p * sensitivity p
def bump (n : ℕ) : ℝ := if n%4 = 1 then 1/2 else 0
def proxy (n : ℕ) := (n:ℝ) + bump n
def stream (n : ℕ) := proxy n - proxy (n-1)
def stopW (p n : ℕ) := if n ≤ 2*p+1 then W n else 0
def arrivals (p i : ℕ) := acc W (2*i) - acc W (2*p+1)
def compensation (p : ℕ) := if 0 < needed p then 3*needed p/2 else 3*needed p/4
def arm (p b : ℕ) := rad p * ∑ i ∈ Ico (p+1) b, future p i / den i
def blend (p : ℕ) (t : ℝ) := t * arm p (x p) + (1-t) * arm p (y p)

def tailFloor (p : ℕ) (err : ℕ → ℝ) (i : ℕ) :=
  2*(p:ℝ) - acc W (2*p+1) - err (2*i)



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
theorem spanPos (p : ℕ) (hp : 13 ≤ p) : 0 < spanR p := by
  have h : x p + 1 < y p := by unfold x y; omega
  have k : (x p:ℝ)+1 < y p := by exact_mod_cast h
  unfold spanR
  linarith

theorem totalWeight (a b : ℕ) (ha : 0 < a) (h : a ≤ b) :
    ∑ i ∈ Ico a b, wt i = mass a b := by
  induction b, h using Nat.le_induction with
  | base => simp [mass]
  | succ j hj ih =>
    rw [sum_Ico_succ_top hj,ih,← massStep j (j+1) (by omega)]
    unfold mass
    ring

theorem logStep (i : ℕ) (hi : 0 < i) :
    Real.log ((i:ℝ)+1+1) - Real.log ((i:ℝ)+1) ≤ 2*(i:ℝ)*wt i := by
  have h : 0 < (i:ℝ) := by exact_mod_cast hi
  rw [← Real.log_div (by positivity) (by positivity)]
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  apply le_of_eq
  unfold wt den
  field_simp
  <;> ring

theorem lowerChord (p : ℕ) (hp : 13 ≤ p) : lowerMass p ≤ chordMass p := by
  have hx : 0 < x p := by unfold x; omega
  have hy : x p ≤ y p := by unfold x y; omega
  have h (b : ℕ) (hb : x p ≤ b) :
      Real.log ((b:ℝ)+1) - Real.log ((x p:ℝ)+1) ≤
      ∑ i ∈ Ico (x p) b, 2*(i:ℝ)*wt i := by
    induction b, hb using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      rw [sum_Ico_succ_top hi,Nat.cast_add_one]
      linarith only [ih,logStep i (by omega)]
  have hs := spanPos p hp
  unfold lowerMass
  rw [div_le_iff₀ (by positivity),sub_le_iff_le_add,← totalWeight _ _ hx hy]
  apply (h _ hy).trans
  unfold chordMass
  rw [sum_mul,mul_sum,← sum_add_distrib]
  apply le_of_eq
  apply sum_congr rfl
  intro i hi
  have he : chord p i * spanR p = (i:ℝ)-x p := div_mul_cancel₀ _ hs.ne'
  unfold wt
  rw [show chord p i / den i * (2 * spanR p) = 2*(chord p i * spanR p)/den i by ring,he]
  ring

theorem upperChord (p : ℕ) (hp : 13 ≤ p) :
    chordMass p ≤ mass (x p) (y p) - chordMass p := by
  have hx : 0 < x p := by unfold x; omega
  have hy : x p ≤ y p := by unfold x y; omega
  have hs := spanPos p hp
  let s := Ico (x p) (y p)
  let f := fun i : ℕ => x p + y p - 1 - i
  let d := fun i : ℕ => (2*chord p i - 1)*wt i
  have mem (i : ℕ) (hi : i ∈ s) : f i ∈ s := by
    simp only [s,mem_Ico,f] at *
    omega
  have inv (i : ℕ) (hi : i ∈ s) : f (f i) = i := by
    simp only [s,mem_Ico,f] at *
    omega
  have eq : ∑ i ∈ s, d i = ∑ i ∈ s, d (f i) := by
    symm
    apply sum_bij (fun i _ => f i)
    · exact mem
    · intro i hi j hj e
      rw [← inv i hi,← inv j hj,e]
    · intro i hi
      exact ⟨f i,mem i hi,inv i hi⟩
    · intros; rfl
  have pair (i j : ℕ) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≤ j)
      (he : i + j + 1 = x p + y p) : d i + d j ≤ 0 := by
    have e : (i:ℝ)+j+1 = (x p:ℝ)+y p := by exact_mod_cast he
    have ec : chord p i + chord p j = 1 := by
      unfold chord
      unfold spanR at hs
      rw [← add_div,div_eq_iff hs.ne']
      linarith
    have hc : chord p i ≤ chord p j :=
      div_le_div_of_nonneg_right (sub_le_sub_right (by exact_mod_cast hij) _) hs.le
    have ip : 0 < (i:ℝ) := by exact_mod_cast hx.trans_le (mem_Ico.mp hi).1
    have ij : (i:ℝ) ≤ j := by exact_mod_cast hij
    have hw : wt j ≤ wt i := by
      unfold wt den
      apply one_div_le_one_div_of_le (by positivity)
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    unfold d
    rw [show chord p j = 1 - chord p i by linarith]
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg (show 2*chord p i - 1 ≤ 0 by linarith)
      (sub_nonneg.mpr hw)]
  have neg : ∑ i ∈ s, (d i + d (f i)) ≤ 0 := by
    apply sum_nonpos
    intro i hi
    have e : i + f i + 1 = x p + y p := by
      simp only [s,mem_Ico,f] at *
      omega
    rcases le_total i (f i) with h|h
    · exact pair i _ hi (mem i hi) h e
    · rw [add_comm]; exact pair _ i (mem i hi) hi h (by omega)
  rw [sum_add_distrib,← eq] at neg
  have hd : ∑ i ∈ s, d i = 2*chordMass p - mass (x p) (y p) := by
    unfold chordMass
    rw [← totalWeight _ _ hx hy,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold d wt
    ring
  linarith only [hd,neg]

theorem areaLimit (p : ℕ) (hp : 13 ≤ p) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) :
    |area p w| ≤ amount p w * allowance p := by
  have hx : 0 < x p := by unfold x; omega
  have hy : x p ≤ y p := by unfold x y; omega
  have ha : 0 ≤ amount p w := sum_nonneg (fun i _ => hw i)
  let t := ∑ i ∈ Ico (x p) (y p), prefixMass p i w / den i
  have ht : 0 ≤ t := sum_nonneg (fun i _ => div_nonneg
    (sum_nonneg (fun j _ => hw j)) (by unfold den; positivity))
  have hu : t ≤ amount p w * mass (x p) (y p) := by
    rw [← totalWeight _ _ hx hy,mul_sum]
    apply sum_le_sum
    intro i hi
    unfold wt
    rw [← mul_div_assoc,mul_one]
    apply div_le_div_of_nonneg_right _ (by unfold den; positivity)
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [mem_Ico,slots] at hi hj ⊢
      omega
    · exact fun j _ _ => hw j
  have he : area p w = rad p / 3 * (t - amount p w * chordMass p) := by
    unfold area deviation chordMass t
    simp_rw [sub_div,mul_div_assoc]
    rw [sum_sub_distrib,← mul_sum]
  have hl := lowerChord p hp
  have hh := upperChord p hp
  have hr : 0 ≤ rad p / 3 := by unfold rad; positivity
  rw [he,abs_mul,abs_of_nonneg hr]
  unfold allowance
  rw [mul_left_comm (amount p w)]
  apply mul_le_mul_of_nonneg_left _ hr
  rw [abs_le]
  constructor
  · linarith only [ht,mul_le_mul_of_nonneg_left hl ha,mul_le_mul_of_nonneg_left hh ha]
  · linarith only [hu,mul_le_mul_of_nonneg_left hl ha]

theorem excessLimit (p : ℕ) (hp : 13 ≤ p) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : commonMass p ≤ amount p w) (hm : 0 ≤ commonMass p) :
    |(proportion p w - 1)*area p w| ≤ (amount p w - commonMass p)*allowance p := by
  by_cases hz : amount p w = 0
  · have he := le_antisymm h (by linarith)
    rw [fullSide p w hw he,abs_zero,he,sub_self,zero_mul]
  have ha : 0 < amount p w := lt_of_le_of_ne (hm.trans h) (Ne.symm hz)
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_left (areaLimit p hp w hw) (abs_nonneg _)).trans
  rw [← mul_assoc,abs_of_nonpos (show proportion p w - 1 ≤ 0 from
      sub_nonpos.mpr ((div_le_iff₀ ha).mpr (by simpa using h)))]
  unfold proportion
  rw [neg_mul,sub_mul,div_mul_cancel₀ _ hz,one_mul,neg_sub]

theorem reciprocalHistory (p : ℕ) (hp : 13 ≤ p) : radius p ≤ budget p := by
  have hu : 0 ≤ amount p rise := sum_nonneg (fun _ _ => le_max_right _ _)
  have hv : 0 ≤ amount p fall := sum_nonneg (fun _ _ => le_max_right _ _)
  have hm : 0 ≤ commonMass p := le_min hu hv
  apply (add_le_add (excessLimit p hp rise (fun _ => le_max_right _ _) (min_le_left _ _) hm)
    (excessLimit p hp fall (fun _ => le_max_right _ _) (min_le_right _ _) hm)).trans
  unfold budget commonMass
  rcases le_total (amount p rise) (amount p fall) with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h),neg_sub,sub_self,zero_mul,zero_add]
  · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h),sub_self,zero_mul,add_zero]

theorem reciprocalFloor (p : ℕ) (hp : 13 ≤ p) :
    baseScore p + cheap p - budget p ≤ net (acc W) p :=
  (sub_le_sub_left (reciprocalHistory p hp) _).trans (certifiedFloor p hp)

theorem lateReciprocal
    (h : ∃ n : ℕ, ∀ p ≥ n, peak W p → cutoff ≤ baseScore p + cheap p - budget p) :
    claim016 := by
  obtain ⟨n,h⟩ := h
  refine ⟨max 13 n,?_⟩
  intro p hp ht
  exact (h p (by omega) ht).trans (reciprocalFloor p (by omega))

theorem endpointArea (p : ℕ) (hp : 13 ≤ p) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) :
    |area p w| ≤ amount p w * endScale p := by
  have hx : 0 < x p := by unfold x; omega
  have hy : x p + 1 < y p := by unfold x y; omega
  have ha : 0 ≤ amount p w := sum_nonneg (fun i _ => hw i)
  let t := ∑ i ∈ Ico (x p) (y p), prefixMass p i w / den i
  have hd (i : ℕ) : 0 ≤ den i := by unfold den; positivity
  have hlast : prefixMass p (y p - 1) w = amount p w := by
    unfold prefixMass amount slots
    rw [Nat.sub_add_cancel (by omega)]
  have ht : amount p w * wt (y p - 1) ≤ t := by
    have e : y p - 1 ∈ Ico (x p) (y p) := mem_Ico.mpr (by omega)
    have h := single_le_sum (f := fun i => prefixMass p i w / den i)
      (fun i _ => div_nonneg (sum_nonneg (fun j _ => hw j)) (hd i)) e
    rw [hlast] at h
    unfold wt
    rw [← mul_div_assoc,mul_one]
    exact h
  have hu : t ≤ amount p w * (mass (x p) (y p) - wt (x p)) := by
    have e : x p ∈ Ico (x p) (y p) := mem_Ico.mpr (by omega)
    have h := single_le_sum (f := fun i => (amount p w - prefixMass p i w) / den i)
      (fun i hi => div_nonneg (sub_nonneg.mpr (by
        apply sum_le_sum_of_subset_of_nonneg
        · intro j hj
          simp only [mem_Ico,slots] at hi hj ⊢
          omega
        · exact fun j _ _ => hw j)) (hd i)) e
    have hz : prefixMass p (x p) w = 0 := by simp [prefixMass]
    rw [hz,sub_zero] at h
    simp_rw [sub_div] at h
    rw [sum_sub_distrib] at h
    rw [← totalWeight _ _ hx (by omega),mul_sub,mul_sum]
    unfold wt
    simp_rw [← mul_div_assoc,mul_one]
    unfold t
    linarith only [h]
  have he : area p w = rad p / 3 * (t - amount p w * chordMass p) := by
    unfold area deviation chordMass t
    simp_rw [sub_div,mul_div_assoc]
    rw [sum_sub_distrib,← mul_sum]
  have hr : 0 ≤ rad p / 3 := by unfold rad; positivity
  rw [he,abs_mul,abs_of_nonneg hr]
  unfold endScale
  rw [mul_left_comm (amount p w)]
  apply mul_le_mul_of_nonneg_left _ hr
  rw [abs_le]
  constructor
  · rw [neg_le]
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
    linarith only [ht]
  · apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
    linarith only [hu]

theorem endExcess (p : ℕ) (hp : 13 ≤ p) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : commonMass p ≤ amount p w) (hm : 0 ≤ commonMass p) :
    |(proportion p w - 1)*area p w| ≤ (amount p w - commonMass p)*endScale p := by
  by_cases hz : amount p w = 0
  · have he := le_antisymm h (by linarith)
    rw [fullSide p w hw he,abs_zero,he,sub_self,zero_mul]
  have ha : 0 < amount p w := lt_of_le_of_ne (hm.trans h) (Ne.symm hz)
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_left (endpointArea p hp w hw) (abs_nonneg _)).trans
  rw [← mul_assoc,abs_of_nonpos (show proportion p w - 1 ≤ 0 from
      sub_nonpos.mpr ((div_le_iff₀ ha).mpr (by simpa using h)))]
  unfold proportion
  rw [neg_mul,sub_mul,div_mul_cancel₀ _ hz,one_mul,neg_sub]

theorem endHistory (p : ℕ) (hp : 13 ≤ p) : radius p ≤ endBudget p := by
  have hu : 0 ≤ amount p rise := sum_nonneg (fun _ _ => le_max_right _ _)
  have hv : 0 ≤ amount p fall := sum_nonneg (fun _ _ => le_max_right _ _)
  have hm : 0 ≤ commonMass p := le_min hu hv
  apply (add_le_add (endExcess p hp rise (fun _ => le_max_right _ _) (min_le_left _ _) hm)
    (endExcess p hp fall (fun _ => le_max_right _ _) (min_le_right _ _) hm)).trans
  unfold endBudget commonMass
  rcases le_total (amount p rise) (amount p fall) with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h),neg_sub,sub_self,zero_mul,zero_add]
  · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h),sub_self,zero_mul,add_zero]
theorem anchoredMono (p : ℕ) (a b : ℝ) (hab : a ≤ b) : anchored p b ≤ anchored p a := by
  have hr : 0 ≤ rad p := by unfold rad; positivity
  unfold anchored
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hr
    apply sum_le_sum
    intro i _
    exact div_le_div_of_nonneg_right (by linarith only [hab]) (by unfold den; positivity)
  · apply mul_le_mul_of_nonneg_left _ hr
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro i _
    exact div_le_div_of_nonneg_right (by linarith only [hab]) (by unfold den; positivity)

theorem anchoredBase (p : ℕ) : anchored p (raw p) = baseScore p := by
  have h (i : ℕ) : raw i - raw p = flow (acc W) p i := by unfold raw flow; ring
  unfold anchored baseScore refValue sharedF block
  simp_rw [h]

theorem peakAnchor (p : ℕ) (hk : peak W p) :
    anchored p (cap p) ≤ baseScore p ∧ baseScore p ≤ anchored p (bottom p) := by
  have h (i : ℕ) : slope W i = raw i - cap i := by unfold slope g raw cap; ring
  obtain ⟨_,a,b⟩ := hk
  rw [h] at a b
  rw [← anchoredBase]
  unfold bottom
  exact ⟨anchoredMono _ _ _ (by linarith),anchoredMono _ _ _ (by linarith)⟩

theorem peakEnvelope (p : ℕ) (hp : 13 ≤ p) (hk : peak W p) :
    anchored p (cap p) + cheap p - combined p ≤ net (acc W) p ∧
    net (acc W) p ≤ anchored p (bottom p) + cheap p + combined p := by
  obtain ⟨a,b⟩ := peakAnchor p hk
  have e : radius p ≤ combined p := le_min (reciprocalHistory p hp) (endHistory p hp)
  rw [exactRadius] at e
  obtain ⟨l,u⟩ := abs_le.mp e
  rw [← recoverScore p hp]
  constructor <;> linarith

theorem lateEndpoint
    (h : ∃ n : ℕ, ∀ p ≥ n, peak W p →
      cutoff ≤ anchored p (cap p) + cheap p - combined p) : claim016 := by
  obtain ⟨n,h⟩ := h
  refine ⟨max 13 n,?_⟩
  intro p hp hk
  exact (h p (by omega) hk).trans (peakEnvelope p (by omega) hk).1

theorem anchorChange (p : ℕ) (hp : 13 ≤ p) (a b : ℝ) :
    anchored p a - anchored p b = (b-a)*sensitivity p := by
  have aux (l u : ℕ) (hl : 0 < l) (hu : l ≤ u) (f : ℕ → ℝ) :
      (∑ i ∈ Ico l u, (raw i - a - f i)/den i) -
      (∑ i ∈ Ico l u, (raw i - b - f i)/den i) = (b-a)*mass l u := by
    rw [← sum_sub_distrib,← totalWeight l u hl hu,mul_sum]
    apply sum_congr rfl
    intro i _
    unfold wt
    ring
  have h := aux (p+1) (x p) (by omega) (by unfold x; omega) (fun _ => 0)
  simp only [sub_zero] at h
  have j := aux (x p) (y p) (by unfold x; omega) (by unfold x y; omega) (history p)
  unfold anchored sensitivity
  linarith only [congrArg (fun t : ℝ => rad p * t) h,congrArg (fun t : ℝ => rad p * t) j]

theorem measuredAnchor (p : ℕ) (hp : 13 ≤ p) :
    anchored p (cap p) - slope W p * sensitivity p = baseScore p ∧
    anchored p (bottom p) - slope W (p-1) * sensitivity p = baseScore p := by
  have h (i : ℕ) : slope W i = raw i - cap i := by unfold slope g raw cap; ring
  rw [← anchoredBase,h,h]
  constructor
  · linarith only [anchorChange p hp (cap p) (raw p)]
  · unfold bottom
    linarith only [anchorChange p hp (cap (p-1) + (raw p - raw (p-1))) (raw p)]

theorem measuredFloor (p : ℕ) (hp : 13 ≤ p) :
    anchored p (cap p) - slope W p * sensitivity p + cheap p - combined p ≤ net (acc W) p := by
  rw [(measuredAnchor p hp).1]
  exact (sub_le_sub_left (le_min (reciprocalHistory p hp) (endHistory p hp)) _).trans
    (certifiedFloor p hp)

theorem splitHistory (p : ℕ) (hp : 13 ≤ p) :
    net (acc W) p = weigh p (past p) + weigh p (future p) - slope W p * sensitivity p := by
  have part (a b : ℕ) (h : a ≤ b) (ha : 0 < a) :
      (∑ i ∈ Ico a b, flow (acc W) p i / den i) =
      (∑ i ∈ Ico a b, past p i / den i) + (∑ i ∈ Ico a b, future p i / den i) -
        slope W p * mass a b := by
    rw [← totalWeight a b ha h,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold past future flow cap slope g wt
    ring
  have u := part (p+1) (x p) (by unfold x; omega) (by omega)
  have v := part (x p) (y p) (by unfold x y; omega) (by unfold x; omega)
  rw [overlapIdentity p (by omega)]
  unfold sharedF outerF block weigh sensitivity
  rw [u,v]
  ring

theorem bothReadings (p : ℕ) :
    slope W p = slope W (p-1) + bottom p - cap p := by
  have h (i : ℕ) : slope W i = raw i - cap i := by unfold slope g raw cap; ring
  rw [h,h]
  unfold bottom
  ring

theorem exactObligation (p : ℕ) (hp : 13 ≤ p) :
    cutoff ≤ net (acc W) p ↔ needed p ≤ weigh p (future p) := by
  rw [splitHistory p hp]
  unfold needed
  constructor <;> intro h <;> linarith

theorem lateObligation : claim016 ↔
    ∃ N : ℕ, ∀ p ≥ N, peak W p → needed p ≤ weigh p (future p) := by
  constructor
  · rintro ⟨n,h⟩
    refine ⟨max 13 n,?_⟩
    intro p hp hk
    exact (exactObligation p (by omega)).mp (h p (by omega) hk)
  · rintro ⟨n,h⟩
    refine ⟨max 13 n,?_⟩
    intro p hp hk
    exact (exactObligation p (by omega)).mpr (h p (by omega) hk)

theorem proxySum (n : ℕ) : acc stream n = proxy n := by
  induction n with
  | zero => simp [acc,proxy,bump]
  | succ j ih =>
    unfold acc at *
    rw [sum_Ioc_succ_top (Nat.zero_le j),ih]
    unfold stream
    rw [Nat.add_sub_cancel]
    ring

theorem proxyError (n : ℕ) : |acc stream n - (n:ℝ)| ≤ 1/2 ∧ 0 ≤ stream n := by
  rw [proxySum]
  unfold stream proxy bump
  have h : ((n-1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  have a : n ≠ 0 → ((n-1:ℕ):ℝ)+1 = n := by
    intro hn
    exact_mod_cast (show n-1+1=n by omega)
  by_cases hn : n = 0
  · subst n; simp
  have he := a hn
  rw [abs_le]
  split_ifs <;> refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith

theorem proxyPeak (p : ℕ) (h : p%4 = 3) : peak stream p := by
  have sumEq : acc stream = proxy := funext proxySum
  have prev : (p-1)%4 ≠ 1 := by omega
  have h1 : (2*(p-1)+1)%4 = 1 := by omega
  have h2 : (2*p+1)%4 ≠ 1 := by omega
  have hz (i : ℕ) : (2*i)%4 ≠ 1 := by omega
  have gx (j : ℕ) (hj : j%4 ≠ 1) :
      g proxy j = frac j * (1 + bump (2*j+1)) := by
    unfold g proxy
    rw [show bump (2*j) = 0 from if_neg (hz _),show bump j = 0 from if_neg hj]
    push_cast
    ring
  refine ⟨by omega,?_,?_⟩
  · unfold slope
    rw [sumEq,gx _ prev,show bump (2*(p-1)+1) = 1/2 from if_pos h1]
    have hj0 : 2 ≤ p-1 := by omega
    generalize p-1 = j at hj0 ⊢
    have hj : (2:ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
    unfold frac
    have hj' : 0 < (j:ℝ) := by linarith
    have a : (2:ℝ)/5 ≤ (j:ℝ)/(2*j+1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have b : (1:ℝ)/(8*j*((j:ℝ)+1)*(2*j+1)) ≤ 1/16 := by
      apply one_div_le_one_div_of_le (by positivity)
      have c : 16 ≤ 8*(j:ℝ)*((j:ℝ)+1) := by nlinarith
      nlinarith
    linarith
  · unfold slope
    rw [sumEq,gx _ (by omega),show bump (2*p+1) = 0 from if_neg h2]
    unfold frac
    have a : (p:ℝ)/(2*p+1) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have b : (0:ℝ) ≤ 1/(8*p*((p:ℝ)+1)*(2*p+1)) := by positivity
    linarith

theorem proxyFail (p : ℕ) (h : p%4 = 3) : net (acc stream) p < cutoff := by
  have hs : acc stream = proxy := funext proxySum
  have b (n : ℕ) : block (acc stream) p n ≤ 0 := by
    apply sum_nonpos
    intro i _
    apply div_nonpos_of_nonpos_of_nonneg _ (by unfold den; positivity)
    rw [hs]
    unfold flow proxy
    have hz (j : ℕ) : bump (2*j) = 0 := if_neg (by omega)
    rw [hz,hz,show bump p = 0 from if_neg (by omega)]
    push_cast
    have t : 0 ≤ bump i := by unfold bump; split <;> positivity
    linarith
  have ha : (2*block (acc stream) p (x p)+block (acc stream) p (y p))/3 ≤ 0 := by
    linarith [b (x p),b (y p)]
  exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ rad p by unfold rad; positivity) ha)
    (by unfold cutoff; positivity)

theorem proxyLate (n : ℕ) : ∃ p ≥ n, peak stream p ∧ net (acc stream) p < cutoff := by
  refine ⟨4*n+3,by omega,proxyPeak _ (by omega),proxyFail _ (by omega)⟩

theorem errorRoute (p : ℕ) (hp : 13 ≤ p) (err : ℕ → ℝ)
    (h : ∀ i ∈ Ico (p+1) (y p), |acc W (2*i) - ((2*i : ℕ):ℝ)| ≤ err (2*i)) :
    weigh p (tailFloor p err) ≤ weigh p (future p) := by
  have hx : p+1 ≤ x p := by unfold x; omega
  have hy : x p ≤ y p := by unfold x y; omega
  have hh (i : ℕ) (hi : i ∈ Ico (p+1) (y p)) :
      tailFloor p err i / den i ≤ future p i / den i := by
    apply div_le_div_of_nonneg_right _ (by unfold den; positivity)
    have ht := (abs_le.mp (h i hi)).1
    push_cast at ht
    unfold tailFloor future
    linarith
  have hr : 0 ≤ rad p := by unfold rad; positivity
  unfold weigh
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hr
    apply sum_le_sum
    intro i hi
    apply hh
    rw [mem_Ico] at hi ⊢
    omega
  · apply mul_le_mul_of_nonneg_left _ hr
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro i hi
    apply hh
    rw [mem_Ico] at hi ⊢
    omega

theorem conditionalTransfer (p : ℕ) (hp : 13 ≤ p) (err : ℕ → ℝ)
    (h : ∀ i ∈ Ico (p+1) (y p), |acc W (2*i) - ((2*i : ℕ):ℝ)| ≤ err (2*i))
    (margin : needed p ≤ weigh p (tailFloor p err)) :
    cutoff ≤ net (acc W) p :=
  (exactObligation p hp).mpr (margin.trans (errorRoute p hp err h))

theorem prefixIdentity (p n : ℕ) :
    acc (stopW p) n = acc W (min n (2*p+1)) := by
  induction n with
  | zero => simp [acc]
  | succ j ih =>
    unfold acc at *
    rw [sum_Ioc_succ_top (Nat.zero_le j),ih]
    by_cases h : j+1 ≤ 2*p+1
    · rw [min_eq_left h,min_eq_left (show j ≤ 2*p+1 by omega),
        sum_Ioc_succ_top (Nat.zero_le j),stopW,if_pos h]
    · rw [min_eq_right (show 2*p+1 ≤ j by omega),
        min_eq_right (show 2*p+1 ≤ j+1 by omega),stopW,if_neg h,add_zero]

theorem keepSlope (p j : ℕ) (hj : j ≤ p) : slope (stopW p) j = slope W j := by
  unfold slope g
  simp only [prefixIdentity,min_eq_left (show 2*j ≤ 2*p+1 by omega),
    min_eq_left (show 2*j+1 ≤ 2*p+1 by omega),min_eq_left (show j ≤ 2*p+1 by omega)]

theorem samePeak (p : ℕ) : peak (stopW p) p ↔ peak W p := by
  unfold peak
  rw [keepSlope p p le_rfl,keepSlope p (p-1) (by omega)]

theorem splitFlow (p i : ℕ) (hi : i ∈ Ico (p+1) (y p)) :
    flow (acc W) p i = flow (acc (stopW p)) p i + arrivals p i := by
  simp only [mem_Ico,y] at hi
  unfold flow arrivals
  simp only [prefixIdentity,min_eq_right (show 2*p+1 ≤ 2*i by omega),
    min_eq_left (show 2*p ≤ 2*p+1 by omega),min_eq_left (show i ≤ 2*p+1 by omega),
    min_eq_left (show p ≤ 2*p+1 by omega)]
  ring

theorem arrivalIdentity (p : ℕ) (hp : 13 ≤ p) :
    net (acc W) p = net (acc (stopW p)) p + weigh p (arrivals p) := by
  have hx : p+1 ≤ x p := by unfold x; omega
  have hy : x p ≤ y p := by unfold x y; omega
  have aux (f : ℕ → ℝ) : net f p = weigh p (flow f p) := by
    have h := sum_Ico_consecutive (fun i => flow f p i / den i) hx hy
    unfold net weigh block
    rw [← h]
    ring
  have s (a b : ℕ) (ha : p+1 ≤ a) (hb : b ≤ y p) :
      (∑ i ∈ Ico a b, flow (acc W) p i / den i) =
      (∑ i ∈ Ico a b, flow (acc (stopW p)) p i / den i) +
      (∑ i ∈ Ico a b, arrivals p i / den i) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [splitFlow p i (by simp only [mem_Ico] at hi ⊢; omega),add_div]
  rw [aux,aux]
  unfold weigh
  rw [s _ _ le_rfl hy,s _ _ hx le_rfl]
  ring

theorem nonW (n : ℕ) : 0 ≤ W n := by
  unfold W
  split
  next h => exact Real.log_nonneg (by exact_mod_cast h.one_lt.le)
  next => exact le_rfl

theorem tiny (p : ℕ) (hp : 100000000 ≤ p) : 1 + 2*Real.log p ≤ rad p / 200 := by
  have h : (100000000:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
  have a : (10000:ℝ) ≤ rad p := Real.le_sqrt_of_sq_le (by linarith)
  have u : Real.log 2 ≤ 5/6 := by
    have s := Real.log_le_sub_one_of_pos (show 0 < (4:ℝ)/3 by norm_num)
    have t := Real.log_le_sub_one_of_pos (show 0 < (3:ℝ)/2 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num)] at s t
    have b := Real.log_pow 2 2
    norm_num at b
    linarith only [b,s,t]
  have v : Real.log 10000 ≤ 12 := by
    have b := Real.log_le_log (by norm_num : (0:ℝ)<10000)
      (by norm_num : (10000:ℝ) ≤ 2^14)
    rw [Real.log_pow] at b
    push_cast at b
    linarith only [u,b]
  have r : 0 < rad p := by linarith
  have s := Real.log_le_sub_one_of_pos (show 0 < rad p / 10000 by positivity)
  rw [Real.log_div r.ne' (by norm_num)] at s
  have b := Real.log_pow (rad p) 2
  rw [show rad p ^ 2 = (p:ℝ) from Real.sq_sqrt (Nat.cast_nonneg _)] at b
  push_cast at b
  linarith only [a,v,s,b]

theorem edgeBound (p : ℕ) (hp : 100000000 ≤ p) : W (2*p+1) ≤ rad p / 200 := by
  unfold W
  split
  · have b : ((2*p+1:ℕ):ℝ) ≤ (p:ℝ)^2 := by
      exact_mod_cast (show 2*p+1 ≤ p^2 by nlinarith)
    have h := Real.log_le_log (by positivity) b
    rw [Real.log_pow] at h
    push_cast at h ⊢
    linarith only [h,tiny p hp]
  · unfold rad; positivity

theorem stoppedSmall (p : ℕ) (hp : 100000000 ≤ p) :
    net (acc (stopW p)) p ≤ 1/400 := by
  have hr : 0 ≤ rad p := by unfold rad; positivity
  have h (n : ℕ) (hn : p+1 ≤ n) (hy : n ≤ y p) :
      rad p * block (acc (stopW p)) p n ≤ 1/400 := by
    have u : block (acc (stopW p)) p n ≤ rad p / 200 * mass (p+1) n := by
      rw [← totalWeight (p+1) n (by omega) hn,mul_sum]
      apply sum_le_sum
      intro i hi
      simp only [mem_Ico] at hi
      unfold wt
      rw [← mul_div_assoc,mul_one]
      apply div_le_div_of_nonneg_right _ (by unfold den; positivity)
      have hm : acc W p ≤ acc W i := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro j hj
          simp only [mem_Ioc] at hj ⊢
          omega
        · exact fun j _ _ => nonW j
      have step : acc W (2*p+1) = acc W (2*p) + W (2*p+1) := by
        unfold acc
        rw [sum_Ioc_succ_top (Nat.zero_le (2*p))]
      unfold y at hy
      unfold flow
      simp only [prefixIdentity,min_eq_right (show 2*p+1 ≤ 2*i by omega),
        min_eq_left (show 2*p ≤ 2*p+1 by omega),min_eq_left (show i ≤ 2*p+1 by omega),
        min_eq_left (show p ≤ 2*p+1 by omega)]
      linarith only [step,hm,edgeBound p hp]
    apply (mul_le_mul_of_nonneg_left u hr).trans
    rw [← mul_assoc,← mul_div_assoc,← sq,show rad p ^ 2 = (p:ℝ) from Real.sq_sqrt (Nat.cast_nonneg _)]
    have m : mass (p+1) n ≤ 1/(2*((p+1:ℕ):ℝ)) := sub_le_self _ (by positivity)
    apply (mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ (p:ℝ)/200)).trans
    push_cast
    field_simp
    <;> linarith
  have a := h (x p) (by unfold x; omega) (by unfold x y; omega)
  have b := h (y p) (by unfold y; omega) le_rfl
  unfold net
  linarith only [a,b]

theorem requiredMass (p : ℕ) (hp : 100000000 ≤ p) (hf : cutoff ≤ net (acc W) p) :
    208/10000 ≤ weigh p (arrivals p) := by
  unfold cutoff at hf
  linarith only [hf,stoppedSmall p hp,arrivalIdentity p (by omega)]

theorem branchTest (p : ℕ) (hp : 13 ≤ p) (h : compensation p ≤ weigh p (future p)) :
    cutoff ≤ net (acc W) p := by
  apply (exactObligation p hp).mpr
  apply le_trans _ h
  unfold compensation
  split <;> linarith

theorem blendIdentity (p : ℕ) (hp : 13 ≤ p) :
    weigh p (future p) = blend p (2/3) := by
  have hx : p+1 ≤ x p := by unfold x; omega
  have hy : x p ≤ y p := by unfold x y; omega
  have h := sum_Ico_consecutive (fun i => future p i / den i) hx hy
  unfold blend arm weigh
  rw [← h]
  ring

theorem robustAt (p : ℕ) :
    (needed p ≤ arm p (x p) ∧ needed p ≤ arm p (y p)) ↔
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → needed p ≤ blend p t := by
  constructor
  · rintro ⟨a,b⟩ t ht hu
    unfold blend
    linarith only [mul_le_mul_of_nonneg_left a ht,
      mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hu)]
  · intro h
    constructor
    · simpa [blend] using h 1 zero_le_one le_rfl
    · simpa [blend] using h 0 le_rfl zero_le_one

theorem lateArms (h : ∃ n : ℕ, ∀ p ≥ n, peak W p →
    needed p ≤ arm p (x p) ∧ needed p ≤ arm p (y p)) : claim016 := by
  obtain ⟨n,h⟩ := h
  apply lateObligation.mpr
  refine ⟨max 13 n,?_⟩
  intro p hp hk
  rw [blendIdentity p (by omega)]
  exact (robustAt p).mp (h p (by omega) hk) (2/3) (by positivity) (by linarith)

theorem lateBranches (h : ∃ n : ℕ, ∀ p ≥ n, peak W p →
    compensation p ≤ weigh p (future p)) : claim016 := by
  obtain ⟨n,h⟩ := h
  refine ⟨max 13 n,?_⟩
  intro p hp hk
  exact branchTest p (by omega) (h p (by omega) hk)

end JointMean
