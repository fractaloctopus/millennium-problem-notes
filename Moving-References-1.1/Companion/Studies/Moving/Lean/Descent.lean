import EarlySign
open Real
namespace WardShell

theorem earlyDelta (x t L H : ℝ) (p : 1 < x)
    (sg : (x+1-t-H-(1+2/x)*L)*(x-2*t-2*L+x*(H-L)) +
      L*(x-2*t-1)*((x+2)^2/(x*(x-1))) ≤ 0) :
    let o := (t-(x-1))/(2*(x-1)*x)
    let d := (t-x)/(2*x*(x+1))
    let z := (t+L-x)/(2*x*(x+1))
    let y := (t+H-(x+1))/(2*(x+1)*(x+2))
    z^2+(z-o)^2-(d-o)^2-(y^2+(y-d)^2) ≤ 0 := by
  intro o d z y
  have hx : 0 < x := by linarith
  have hm : 0 < x-1 := by linarith
  have q : z-d=L/(2*x*(x+1)) := by unfold z d; ring
  have b : -y-L/(2*x*(x+1))=(x+1-t-H-(1+2/x)*L)/(2*(x+1)*(x+2)) := by
    unfold y
    field_simp <;> ring
  have c : y-z=(x-2*t-2*L+x*(H-L))/(2*x*(x+1)*(x+2)) := by
    unfold y z
    field_simp <;> ring
  have e : d-o=(x-2*t-1)/(2*(x-1)*x*(x+1)) := by
    unfold d o
    field_simp <;> ring
  rw [exitIdentity,q,b,c,e]
  apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
  field_simp at sg ⊢
  linarith only [sg]
theorem earlyDescent (a j : ℕ) (t : ℝ)
    (hx : 10000 ≤ ((a+j:ℕ):ℝ)) (v : ((a+j:ℕ):ℝ) ≤ 2*t+1)
    (s : t+log ((a+j:ℕ):ℝ) ≤ ((a+j:ℕ):ℝ)) :
    retainedScore a t (j+1) ≤ retainedScore a t j := by
  have hn : 1 ≤ a+j := by exact_mod_cast (show (1:ℝ) ≤ ↑(a+j:ℕ) by linarith)
  have z := earlyDelta _ _ _ _ (by linarith : 1 < ((a+j:ℕ):ℝ)) (shapeEstimate _ _ hx v s)
  unfold retainedScore
  rw [potentialStep,← Nat.add_assoc]
  unfold charge
  rw [Nat.add_sub_cancel]
  unfold arrive oldZero
  rw [Nat.cast_sub hn,Nat.cast_one,sub_add_cancel,Nat.cast_succ,
    show ((a+j:ℕ):ℝ)+1+1=↑(a+j:ℕ)+2 by ring]
  dsimp only at z
  linarith only [z]
end WardShell
