import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Filter
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/- 013 R01. Draft for independent review of the sequence argument only.
   No analytic implication, asymptotic estimate, or zero calculation is formalized here. -/
noncomputable section
namespace PrimeSeparator013

def Peak (v : ℕ → ℝ) (p : ℕ) : Prop :=
  2 ≤ p ∧ v (p-1) ≤ v p ∧ v (p+1) ≤ v p

def Last (v : ℕ → ℝ) (a p : ℕ) : Prop :=
  a < p ∧ 0 < v p ∧ (∀ i, a ≤ i → v i ≤ v p) ∧ (∀ i, p < i → v i < v p)

def Vanish (v : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i, k ≤ i → v i < ε

def Osc (v : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, ∃ a b : ℕ, N ≤ a ∧ a < b ∧ v a < 0 ∧ 0 < v b

def M (v : ℕ → ℝ) (p x y : ℕ) : ℝ :=
  (2 * v x + v y) / 3 - v p

def Linked (v L Δ scale : ℕ → ℝ) (x y : ℕ → ℕ) (p : ℕ) : Prop :=
  0 < scale p ∧ p < x p ∧ p < y p ∧ L p - Δ p = scale p * M v p (x p) (y p)

theorem last_is_peak {v : ℕ → ℝ} {a p : ℕ} (ha : 1 ≤ a) (h : Last v a p) :
    Peak v p := by
  obtain ⟨hap, _, high, _⟩ := h
  exact ⟨by omega, high _ (by omega), high _ (by omega)⟩

theorem later_drop {v : ℕ → ℝ} {a p x y : ℕ} (h : Last v a p)
    (hx : p < x) (hy : p < y) : M v p x y < 0 := by
  unfold M
  linarith only [h.2.2.2 x hx, h.2.2.2 y hy]

theorem positive_tail_witness {v : ℕ → ℝ} {a b : ℕ} (hv : Vanish v)
    (hab : a < b) (ha : v a < 0) (hb : 0 < v b) : ∃ p, Last v a p := by
  classical
  obtain ⟨k, hk⟩ := hv (v b) hb
  let I := Finset.Icc a (k+b)
  have bi : b ∈ I := Finset.mem_Icc.mpr ⟨hab.le, by omega⟩
  obtain ⟨j, hj, best⟩ := Finset.exists_max_image I v ⟨b, bi⟩
  have bj : v b ≤ v j := best b bi
  let J := I.filter (fun i => v i = v j)
  have jj : j ∈ J := Finset.mem_filter.mpr ⟨hj, rfl⟩
  obtain ⟨p, hp, right⟩ := Finset.exists_max_image J (fun i => i) ⟨j, jj⟩
  have hp' : p ∈ I ∧ v p = v j := Finset.mem_filter.mp hp
  have ap : a ≤ p := (Finset.mem_Icc.mp hp'.1).1
  have bp : v b ≤ v p := bj.trans hp'.2.ge
  have strict : a < p := by
    apply lt_of_le_of_ne ap
    intro e
    have vEq := congrArg v e
    linarith only [vEq, ha, hb, bp]
  have major : ∀ i, a ≤ i → v i ≤ v p := by
    intro i hi
    rcases le_or_gt i (k+b) with low | high
    · exact (best i (Finset.mem_Icc.mpr ⟨hi, low⟩)).trans hp'.2.ge
    · exact (hk i (by omega)).le.trans bp
  refine ⟨p, strict, hb.trans_le bp, major, ?_⟩
  intro i hi
  refine lt_of_le_of_ne (major i (by omega)) ?_
  intro eq
  have bound : i ≤ k+b := by
    by_contra no
    have vi := hk i (by omega)
    linarith only [vi, bp, eq]
  have ij : i ∈ J := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, bound⟩, eq.trans hp'.2⟩
  exact (not_le_of_gt hi) (right i ij)

theorem eventual_rise_excludes_oscillation {v : ℕ → ℝ} (hv : Vanish v) (N : ℕ)
    (rise : ∀ p, N ≤ p → Peak v p → ∃ q, p < q ∧ v p < v q) : ¬ Osc v := by
  intro ho
  obtain ⟨a, b, hN, hab, ha, hb⟩ := ho (N+1)
  obtain ⟨p, hp⟩ := positive_tail_witness hv hab ha hb
  have hap := hp.1
  obtain ⟨q, hq, h⟩ := rise p (by omega) (last_is_peak (a := a) (by omega) hp)
  exact (not_lt_of_ge (hp.2.2.2 q hq).le) h

theorem separator_forces_rise {v L Δ scale : ℕ → ℝ} {x y : ℕ → ℕ} {p : ℕ} {d : ℝ}
    (linked : Linked v L Δ scale x y p) (left : Δ p < d) (right : d ≤ L p) :
    ∃ q, p < q ∧ v p < v q := by
  obtain ⟨hs, hx, hy, eq⟩ := linked
  rcases lt_or_ge (v p) (v (x p)) with ax | ax
  · exact ⟨x p, hx, ax⟩
  rcases lt_or_ge (v p) (v (y p)) with ay | ay
  · exact ⟨y p, hy, ay⟩
  have nonpos : M v p (x p) (y p) ≤ 0 := by
    unfold M
    linarith only [ax, ay]
  have h := mul_nonpos_of_nonneg_of_nonpos hs.le nonpos
  exact False.elim ((not_lt_of_ge (eq.trans_le h)) (sub_pos.mpr (left.trans_le right)))

theorem eventual_separator {v L Δ scale : ℕ → ℝ} {x y : ℕ → ℕ} (hv : Vanish v)
    (N : ℕ) (d : ℝ)
    (sep : ∀ p, N ≤ p → Peak v p → Linked v L Δ scale x y p ∧ Δ p < d ∧ d ≤ L p) :
    ¬ Osc v := by
  apply eventual_rise_excludes_oscillation hv N
  intro p hn pk
  obtain ⟨link, lo, hi⟩ := sep p hn pk
  exact separator_forces_rise link lo hi

theorem late_failure {v L Δ scale : ℕ → ℝ} {x y : ℕ → ℕ} (hv : Vanish v)
    (ho : Osc v) (N : ℕ) (d : ℝ)
    (control : ∀ p, N ≤ p → Peak v p → Linked v L Δ scale x y p ∧ Δ p < d) :
    ∃ p, N ≤ p ∧ Peak v p ∧ L p < Δ p ∧ Δ p < d := by
  obtain ⟨a, b, hn, ab, va, vb⟩ := ho (N+1)
  obtain ⟨p, hp⟩ := positive_tail_witness hv ab va vb
  have hap := hp.1
  have np : N ≤ p := by omega
  have pk : Peak v p := last_is_peak (a := a) (by omega) hp
  obtain ⟨⟨hs, hx, hy, eq⟩, ltD⟩ := control p np pk
  have neg := mul_neg_of_pos_of_neg hs (later_drop hp hx hy)
  exact ⟨p, np, pk, sub_neg.mp (eq.trans_lt neg), ltD⟩

end PrimeSeparator013
end
