import Middle
open Real
namespace WardShell

def noHole (a : ℕ) : Prop :=
  ∀ l i k : ℕ, l ≤ i → i ≤ k → eligible a l → eligible a k → eligible a i

theorem staysPastLog (a i k : ℕ) (ha : 10001 ≤ a) (ik : i ≤ k) (t : ℝ)
    (s : t+log ↑(a+i:ℕ) ≤ ↑(a+i:ℕ)) :
    t+log ↑(a+k:ℕ) ≤ ↑(a+k:ℕ) := by
  induction k,ik using Nat.le_induction with
  | base => exact s
  | succ j hj ih =>
    have h : (8:ℝ) ≤ ↑(a+j:ℕ) := by exact_mod_cast (show 8 ≤ a+j by omega)
    rw [← Nat.add_assoc,Nat.cast_succ]
    linarith [(logIncrement _ h).2]

theorem joinEarly (a : ℕ) (ha : 10001 ≤ a)
    (lo : 19*↑(a-1:ℕ) ≤ 20*thetaSum (a-1)) (hi : 20*thetaSum (a-1) ≤ 21*↑(a-1:ℕ))
    (start : ∀ l, eligible a l → thetaSum (a-1)+log ↑(a+l:ℕ) ≤ ↑(a+l:ℕ))
    (reset : ∀ l i, l ≤ i → eligible a l → 0 < resetScore a i) :
    noHole a := by
  intro l i k li ik el ek
  refine ⟨?_,reset l i li el⟩
  let t := thetaSum (a-1)
  change potential a t i < charge t (a+i)
  by_cases left : ↑(a+i:ℕ) ≤ 2*t+1
  · suffices h : retainedScore a t i < 0 from sub_neg.mp h
    clear ik
    induction i,li using Nat.le_induction with
    | base => exact sub_neg.mpr el.1
    | succ j hj ih =>
      have x : (10000:ℝ) ≤ ↑(a+j:ℕ) := by exact_mod_cast (show 10000 ≤ a+j by omega)
      rw [← Nat.add_assoc,Nat.cast_succ] at left
      have y : ↑(a+j:ℕ) ≤ 2*t+1 := by linarith
      exact lt_of_le_of_lt (earlyDescent a j t x y (staysPastLog a l j ha hj t (start l el))) (ih y)
  have x : (10000:ℝ) ≤ ↑(a+i:ℕ) := by exact_mod_cast (show 10000 ≤ a+i by omega)
  by_cases right : ↑(a+i:ℕ) ≤ 2*(t+log ↑(a+i:ℕ))
  · exact sub_neg.mp (bridgeNegative a i t ha lo hi (le_of_not_ge left) right)
  by_contra bad
  have hh : late t ↑(a+i:ℕ) := ⟨by linarith, le_of_not_ge right⟩
  exact permanentExit a i hh (sub_nonneg.mpr (le_of_not_gt bad)) k ik ek
end WardShell
