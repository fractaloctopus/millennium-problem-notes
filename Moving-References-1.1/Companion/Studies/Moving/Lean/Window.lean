import Tail
open Finset
namespace WardShell

def through (k m : ℕ) (l u cap : ℝ) : Prop :=
  l ≤ stepH (k+m) ∧ stepH (k+m) ≤ u ∧
  block k m + (stepH (k+m))^2 ≤ cap ∧
  ∀ j : ℕ, 0 < j → j ≤ m → block k j < 0

theorem blockSplit (k m n : ℕ) :
    block k (m+n) = block k m + block (k+m) n := by
  unfold block
  rw [sum_range_add]
  simp only [Nat.add_assoc]

theorem upper (k m : ℕ) : block k m ≤ (stepH k)^2 := by
  unfold block
  rw [windowBudget]
  exact (sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)).trans (sub_le_self _ (sq_nonneg _))

theorem staysNegative (k m : ℕ) (h : block k m + (stepH (k+m))^2 < 0) (n : ℕ) :
    block k (m+n) < 0 := by
  rw [blockSplit]
  exact lt_of_le_of_lt (add_le_add_right (upper (k+m) n) _) h

theorem staysPositive (k m : ℕ) (p : 0 < k+m)
    (h : 1/(32*((k+m:ℕ):ℝ)) ≤ block k m) (n : ℕ) : 0 < block k (m+n) := by
  rw [blockSplit]
  have q : 0 < ((k+m:ℕ):ℝ) := by positivity
  have e : 0 < 1/(32*(((k+m:ℕ):ℝ)+n)) := by positivity
  linarith [blockLower (k+m) n p]

theorem nextBlock (k m : ℕ) :
    block k (m+1) + (stepH (k+m+1))^2 =
    block k m + (stepH (k+m))^2 - (stepH (k+m+1)-stepH (k+m))^2 := by
  unfold block
  rw [sum_range_succ,stepCorrection]
  ring

theorem beginThrough (k : ℕ) (l u : ℝ)
    (b : l ≤ stepH k ∧ stepH k ≤ u) (h : u ≤ 0) :
    through k 0 l u (l^2) := by
  refine ⟨b.1,b.2,?_,by omega⟩
  simp only [block,range_zero,sum_empty,zero_add,Nat.add_zero]
  nlinarith [b.1,b.2]

theorem addThrough (k m : ℕ) (l u cap a b c g : ℝ) (h : through k m l u cap)
    (d : a ≤ stepH (k+m+1) ∧ stepH (k+m+1) ≤ b)
    (gap : 0 ≤ g ∧ (g ≤ a-u ∨ g ≤ l-b ∨ g = 0))
    (bound : cap-g^2 ≤ c) (loss : b ≤ 0 ∧ c < b^2) :
    through k (m+1) a b c := by
  obtain ⟨lo,hi,old,prev⟩ := h
  have dist : g ≤ |stepH (k+m+1)-stepH (k+m)| := by
    rcases gap.2 with e|e|e
    · exact le_trans (by linarith [d.1]) (le_abs_self _)
    · exact le_trans (by linarith [d.2]) (neg_le_abs _)
    · rw [e]; exact abs_nonneg _
  have v := pow_le_pow_left₀ gap.1 dist 2
  rw [sq_abs] at v
  have q : block k (m+1) + (stepH (k+m+1))^2 ≤ c := by
    rw [nextBlock]
    linarith
  refine ⟨d.1,d.2,q,?_⟩
  intro j hj le
  by_cases eq : j = m+1
  · rw [eq]
    nlinarith [loss.1,loss.2,d.2]
  · exact prev j hj (by omega)

theorem finishThrough (k m : ℕ) (l u c : ℝ)
    (h : through k m l u c) (hc : c < 0) :
    ∀ j : ℕ, 0 < j → block k j < 0 := by
  intro j hj
  by_cases le : j ≤ m
  · exact h.2.2.2 j hj le
  · have r := staysNegative k m (lt_of_le_of_lt h.2.2.1 hc) (j-m)
    rwa [Nat.add_sub_of_le (by omega : m ≤ j)] at r
end WardShell
