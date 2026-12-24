import ExitGeometry
open Real
namespace WardShell

noncomputable def retainedScore (a : ℕ) (t : ℝ) (j : ℕ) :=
  potential a t j - charge t (a+j)
theorem strictCharge (t : ℝ) (n : ℕ) (h : late t n) :
    (oldZero t n-oldZero t (n-1))^2 + charge t (n+1) < charge t n := by
  have hn : 1 ≤ n := by
    have u : (1:ℝ) ≤ n := by linarith [h.1]
    exact_mod_cast u
  obtain ⟨p,q,r,s⟩ := exitSigns n t h
  have e : arrive t n-oldZero t n = log n/(2*(n:ℝ)*(n+1)) := by
    unfold arrive oldZero
    ring
  have u : oldZero t (n-1) < oldZero t n := by
    unfold oldZero
    rw [Nat.cast_sub hn,Nat.cast_one,sub_add_cancel]
    exact q
  have f : arrive t (n+1) = (t+log ((n:ℝ)+1)-((n:ℝ)+1))/(2*((n:ℝ)+1)*(n+2)) := by
    unfold arrive
    rw [Nat.cast_succ,show (n:ℝ)+1+1=n+2 by ring]
  have v : arrive t n ≤ arrive t (n+1) := by rw [f]; exact r
  have w : 0 ≤ -(arrive t (n+1))-(arrive t n-oldZero t n) := by
    rw [f,e]
    linarith
  have z := mul_nonneg w (sub_nonneg.mpr v)
  have b := mul_pos (show 0 < arrive t n-oldZero t n by rw [e]; exact p) (sub_pos.mpr u)
  unfold charge
  rw [Nat.add_sub_cancel]
  linarith only [exitIdentity (oldZero t (n-1)) (oldZero t n) (arrive t n) (arrive t (n+1)),z,b]
theorem retainedRises (a j : ℕ) (t : ℝ) (h : late t ((a+j:ℕ):ℝ)) :
    retainedScore a t j < retainedScore a t (j+1) := by
  unfold retainedScore
  rw [potentialStep,← Nat.add_assoc]
  linarith [strictCharge t (a+j) h]
theorem permanentExit (a j : ℕ) (h : late (thetaSum (a-1)) ((a+j:ℕ):ℝ))
    (exit : 0 ≤ retainedScore a (thetaSum (a-1)) j) :
    ∀ k : ℕ, j ≤ k → ¬ eligible a k := by
  intro k hk
  have b : late (thetaSum (a-1)) ((a+k:ℕ):ℝ) ∧
      0 ≤ retainedScore a (thetaSum (a-1)) k := by
    induction k, hk using Nat.le_induction with
    | base => exact ⟨h,exit⟩
    | succ i hi ih =>
      refine ⟨?_,ih.2.trans (retainedRises a i _ ih.1).le⟩
      rw [← Nat.add_assoc,Nat.cast_succ]
      exact lateNext _ _ ih.1
  intro ok
  exact (not_lt_of_ge (sub_nonneg.mp b.2)) ok.1
end WardShell
