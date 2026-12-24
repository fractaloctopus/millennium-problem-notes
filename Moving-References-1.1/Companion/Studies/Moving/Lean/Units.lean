import Connected
open Real
namespace WardShell

noncomputable def unitM (a j : ℕ) := 4*(a:ℝ)*mag a j
noncomputable def unitB (a j : ℕ) := 16*(a:ℝ)^3*baseSum a j
noncomputable def speed (a j : ℕ) :=
  2*unitM a j+2*((a:ℝ)/(a+j:ℝ))*(log ((a:ℝ)+j)-1)

theorem scaledValues (a : ℕ) (ha : 0 < a) :
    unitM a 1 = 1 ∧ unitB a 1 = -4*(a:ℝ)/(a+1) := by
  unfold unitM unitB
  rw [(startPair a ha).1,(startPair a ha).2]
  constructor <;> field_simp <;> ring
theorem unitUpdate (a j : ℕ) (ha : 0 < a) :
    ((j:ℝ)+2)*unitM a (j+1) = j*unitM a j + 2*a/((a:ℝ)+j) := by
  unfold unitM
  rw [mul_left_comm,magRec a j ha]
  field_simp <;> ring
theorem unitStep (a j : ℕ) :
    unitB a (j+1) = unitB a j + 2*a*(((j:ℝ)+2)/(a+(j:ℝ)+1))*
       unitM a (j+1)*(unitM a j-unitM a (j+1)) := by
  unfold unitB unitM
  rw [baseStep a j]
  ring
theorem unitSandwich (a j : ℕ) (ha : 0 < a) (hj : 1 ≤ j) :
    (a:ℝ)/(a+j:ℝ) ≤ unitM a j ∧ unitM a j ≤ 1 ∧
      2*((j:ℝ)-1) ≤ 3*((a:ℝ)+j)*(1-unitM a j) := by
  induction j,hj using Nat.le_induction with
  | base =>
    rw [(scaledValues a ha).1]
    norm_num
    <;> field_simp <;> linarith
  | succ j hj ih =>
    have p : 0 < (a:ℝ)+j := by positivity
    have q : 0 < (j:ℝ)+2 := by positivity
    have u : (a:ℝ)/(a+j:ℝ) ≤ 1 := (div_le_iff₀ p).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have r : (a:ℝ)/(a+j:ℝ) ≤ unitM a (j+1) := by
      apply le_of_mul_le_mul_left _ q
      rw [unitUpdate a j ha,show 2*(a:ℝ)/(a+j:ℝ)=2*(a/(a+j:ℝ)) by ring]
      linarith [mul_le_mul_of_nonneg_left ih.1 (Nat.cast_nonneg (α := ℝ) j)]
    have h : unitM a (j+1) ≤ 1 := by
      apply le_of_mul_le_mul_left _ q
      rw [unitUpdate a j ha,show 2*(a:ℝ)/(a+j:ℝ)=2*(a/(a+j:ℝ)) by ring]
      linarith [mul_le_mul_of_nonneg_left ih.2.1 (Nat.cast_nonneg (α := ℝ) j)]
    refine ⟨le_trans ?_ r,h,?_⟩
    · apply div_le_div_of_nonneg_left (by positivity) p
      push_cast
      linarith
    · have e := unitUpdate a j ha
      field_simp at e
      apply le_of_mul_le_mul_left _ q
      push_cast
      linarith only [e,mul_le_mul_of_nonneg_left ih.2.2 (Nat.cast_nonneg (α := ℝ) j),
        mul_nonneg q.le (sub_nonneg.mpr h)]
theorem scaledScore (a j : ℕ) (ha : 0 < a) :
    16*(a:ℝ)^3*resetScore a j = unitB a j +
      2*((a:ℝ)/(a+j+1:ℝ))*speed a j*(unitM a j-speed a j/(j+2)) := by
  unfold unitB baseSum unitM speed resetScore
  dsimp only [unitM,mag,gain]
  field_simp <;> ring
end WardShell
