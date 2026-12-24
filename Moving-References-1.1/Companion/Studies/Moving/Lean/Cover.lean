import Jump
namespace WardShell

def covers (a l u p q : ℕ) : Prop :=
  ∀ j, p ≤ j → j < q → (eligible a j ↔ l ≤ j ∧ j ≤ u)

theorem joinCover (a l u p mid q : ℕ) (left : covers a l u p mid)
    (right : covers a l u mid q) : covers a l u p q := by
  intro j lo hi
  by_cases h : j < mid
  · exact left j lo h
  · exact right j (by omega) hi
theorem acceptCover (a l u p q : ℕ) (lo : l ≤ p) (hi : q ≤ u+1)
    (ok : ∀ j, p ≤ j → j < q → eligible a j) : covers a l u p q := by
  intro j hp hq
  exact iff_of_true (ok j hp hq) (by omega)
theorem rejectCover (a l u p q : ℕ) (out : q ≤ l ∨ u < p)
    (bad : ∀ j, p ≤ j → j < q → ¬ eligible a j) : covers a l u p q := by
  intro j hp hq
  exact iff_of_false (bad j hp hq) (by omega)
theorem completeCover (a l u q : ℕ) (lo : l ≤ u) (endpt : u < q)
    (proof : covers a l u 0 q) (tail : ∀ j, q ≤ j → ¬ eligible a j) :
    eligible a l ∧ eligible a u ∧ ∀ j, eligible a j ↔ l ≤ j ∧ j ≤ u := by
  have h := intervalFromCover a l u q endpt (fun j hj => proof j (Nat.zero_le _) hj) tail
  exact ⟨(h l).mpr ⟨le_rfl,lo⟩,(h u).mpr ⟨lo,le_rfl⟩,h⟩
theorem zeroMove (d z t w : ℝ) (ht : 0 < t) (hd : d ≤ -1/(4*t))
    (hw : 0 ≤ w) (hw1 : w ≤ 1) (r : ℝ) (hr : 0 ≤ r)
    (e : (r+2)*z = r*d-1/(2*t)) :
    d ≤ z ∧ z ≤ -1/(4*t) ∧ 0 ≤ w*gain d z ∧ w*gain d z + z^2 ≤ d^2 := by
  rw [show 1/(2*t) = -2*(-1/(4*t)) by ring] at e
  have dz : d ≤ z := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < r+2)
    linarith
  have zz : z ≤ -1/(4*t) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < r+2)
    linarith [mul_le_mul_of_nonneg_left hd hr]
  have ng : z ≤ 0 := zz.trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have g : 0 ≤ gain d z :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr dz)
  refine ⟨dz,zz,mul_nonneg hw g,?_⟩
  have k := mul_le_mul_of_nonneg_right hw1 g
  unfold gain at *
  nlinarith [sq_nonneg (z-d)]
theorem arrivalSafe (d z t w r x : ℝ) (ht : 0 < t) (hd : d ≤ -1/(4*t))
    (hw : 0 ≤ w) (hr : 0 ≤ r) (hx : 1 ≤ x) (hx2 : 2*x ≤ r)
    (e : (r+2)*z = r*d+(x-1)/(2*t)) : 0 ≤ w*gain d z := by
  have dn : d ≤ 0 := hd.trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have dz : d ≤ z := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < r+2)
    linarith [div_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 2*t by positivity)]
  have ng : z ≤ 0 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < r+2)
    have ub : r*(-1/(4*t))+(x-1)/(2*t) ≤ 0 := by
      field_simp
      linarith
    linarith [mul_le_mul_of_nonneg_left hd hr]
  exact mul_nonneg hw (mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr dz))
theorem arrivalCap (d z w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    w*gain d z ≤ d^2 := by
  have a := mul_le_mul_of_nonneg_left (gainLimit d z) hw
  nlinarith [mul_le_mul_of_nonneg_right hw1 (sq_nonneg d)]
end WardShell
