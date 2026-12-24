import RunBound
open Finset
namespace WardShell

noncomputable def oldZero (t : ℝ) (n : ℕ) := (t-n)/(2*(n:ℝ)*(n+1))
noncomputable def arrive (t : ℝ) (n : ℕ) :=
  (t+Real.log n-n)/(2*(n:ℝ)*(n+1))
noncomputable def potential (a : ℕ) (t : ℝ) (j : ℕ) :=
  oldZero t (a-1)^2 - ∑ i ∈ range j, (oldZero t (a+i)-oldZero t (a+i-1))^2
noncomputable def charge (t : ℝ) (n : ℕ) :=
  (arrive t n)^2 + (arrive t n-oldZero t (n-1))^2
noncomputable def zeroState (a : ℕ) : ℕ → ℝ × ℝ
  | 0 => (0,0)
  | j+1 =>
    let prev := zeroState a j
    let z := ((j:ℝ)*prev.1 - 1/(2*((a:ℝ)+j)))/(j+2)
    (z,prev.2 + ((j:ℝ)+2)/(a+(j:ℝ)+1)*gain prev.1 z)
noncomputable def resetScore (a j : ℕ) :=
  let prev := zeroState a j
  let z := ((j:ℝ)*prev.1 + (Real.log ((a:ℝ)+j)-1)/(2*((a:ℝ)+j)))/(j+2)
  prev.2 + ((j:ℝ)+2)/(a+(j:ℝ)+1)*gain prev.1 z
def eligible (a j : ℕ) : Prop :=
  potential a (thetaSum (a-1)) j < charge (thetaSum (a-1)) (a+j) ∧ 0 < resetScore a j

theorem potentialStep (a : ℕ) (t : ℝ) (j : ℕ) :
    potential a t (j+1) = potential a t j - (oldZero t (a+j)-oldZero t (a+j-1))^2 := by
  unfold potential
  rw [sum_range_succ]
  ring
theorem potentialMono (a : ℕ) (t : ℝ) : Antitone (potential a t) := by
  apply antitone_nat_of_succ_le
  intro j
  rw [potentialStep]
  exact sub_le_self _ (sq_nonneg _)
theorem actualCost (a : ℕ) (t : ℝ) (j : ℕ) :
    potential a t j - charge t (a+j) =
    potential a t j - oldZero t (a+j-1)^2 + gain (oldZero t (a+j-1)) (arrive t (a+j)) := by
  unfold charge gain
  ring
theorem passBlock (a lo hi : ℕ) (v : ℝ)
    (f : potential a (thetaSum (a-1)) lo < v)
    (c : ∀ j, lo ≤ j → j ≤ hi → v ≤ charge (thetaSum (a-1)) (a+j))
    (b : ∀ j, lo ≤ j → j ≤ hi → 0 < resetScore a j) :
    ∀ j, lo ≤ j → j ≤ hi → eligible a j := by
  intro j l u
  exact ⟨lt_of_le_of_lt (potentialMono a _ l) (lt_of_lt_of_le f (c j l u)),b j l u⟩
theorem failBlock (a lo hi : ℕ) (v : ℝ)
    (f : v ≤ potential a (thetaSum (a-1)) hi)
    (c : ∀ j, lo ≤ j → j ≤ hi → charge (thetaSum (a-1)) (a+j) ≤ v) :
    ∀ j, lo ≤ j → j ≤ hi → ¬ eligible a j := by
  intro j l u h
  exact (not_lt_of_ge ((c j l u).trans (f.trans (potentialMono a _ u)))) h.1
theorem noReturn (a cut : ℕ) (v loss : ℝ)
    (h : v + loss ≤ potential a (thetaSum (a-1)) cut)
    (e : ∀ j, cut ≤ j → potential a (thetaSum (a-1)) cut -
      potential a (thetaSum (a-1)) j ≤ loss)
    (c : ∀ j, cut ≤ j → charge (thetaSum (a-1)) (a+j) ≤ v) :
    ∀ j, cut ≤ j → ¬ eligible a j := by
  intro j hj ok
  linarith [c j hj,e j hj,ok.1]
theorem intervalFromCover (a l u cut : ℕ) (hu : u < cut)
    (cover : ∀ j, j < cut → (eligible a j ↔ l ≤ j ∧ j ≤ u))
    (tail : ∀ j, cut ≤ j → ¬ eligible a j) :
    ∀ j, eligible a j ↔ l ≤ j ∧ j ≤ u := by
  intro j
  by_cases h : j < cut
  · exact cover j h
  · exact iff_of_false (tail j (by omega)) (by omega)
end WardShell
