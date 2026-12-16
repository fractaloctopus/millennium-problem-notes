import Mathlib

/-!
# Yang–Mills 001. What can certify a gap?
Real coordinates for the su(2) bracket, a homogeneous magnetic potential,
finite spectral observations, and conditional lower bounds under refinement.
These models do not construct a four-dimensional quantum gauge theory.
-/

noncomputable section
namespace YM001

section Color
abbrev Color := ℝ × ℝ × ℝ
def inn (u v : Color) := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2
def size2 (u : Color) := u.1^2 + u.2.1^2 + u.2.2^2
def br (u v : Color) : Color :=
  (u.2.1*v.2.2-u.2.2*v.2.1, u.2.2*v.1-u.1*v.2.2, u.1*v.2.1-u.2.1*v.1)
def tri (u v w : Color) := inn u (br v w)
def mag (u v w : Color) := (size2 (br u v) + size2 (br v w) + size2 (br w u))/2

-- 001
theorem bracket_alternates (u : Color) : br u u = 0 := by
  ext <;> simp [br] <;> ring

-- 002
theorem bracket_skew (u v : Color) : br u v = -br v u := by
  ext <;> simp [br] <;> ring

-- 003
theorem bracket_add (u v w : Color) : br (u+v) w = br u w + br v w := by
  ext <;> simp [br] <;> ring

-- 004
theorem bracket_homogeneous (u v : Color) (r s : ℝ) : br (r • u) (s • v) = (r*s) • br u v := by
  ext <;> simp [br] <;> ring

-- 005
theorem jacobi (u v w : Color) : br u (br v w) + br v (br w u) + br w (br u v) = 0 := by
  ext <;> simp [br] <;> ring

-- 006
theorem adjoint_derivation (u v w : Color) : br u (br v w) = br (br u v) w + br v (br u w) := by
  ext <;> simp [br] <;> ring

-- 007
theorem triple_product (u v w : Color) : br u (br v w) = (inn u w) • v - (inn u v) • w := by
  ext <;> simp [br, inn] <;> ring

-- 008
theorem shear_bracket (u v : Color) (r : ℝ) : br u (v + r • u) = br u v := by
  ext <;> simp [br] <;> ring

-- 009
theorem size_nonneg (u : Color) : 0 ≤ size2 u := by
  unfold size2
  positivity

-- 010
theorem size_definite (u : Color) : size2 u = 0 ↔ u = 0 := by
  rcases u with ⟨x,y,z⟩
  simp only [size2, Prod.mk.injEq, Prod.zero_eq_mk]
  constructor
  · intro h
    exact ⟨by nlinarith [sq_nonneg y, sq_nonneg z], by nlinarith [sq_nonneg x, sq_nonneg z],
      by nlinarith [sq_nonneg x, sq_nonneg y]⟩
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num

-- 011
theorem size_scale (u : Color) (r : ℝ) : size2 (r • u) = r^2*size2 u := by
  simp [size2]
  ring

-- 012
theorem inner_polarization (u v : Color) : size2 (u+v) - size2 (u-v) = 4*inn u v := by
  simp [inn, size2]
  ring

-- 013
theorem ad_skew (u v w : Color) : inn (br u v) w + inn v (br u w) = 0 := by
  simp only [inn, br]
  ring

-- 014
theorem tri_cycle (u v w : Color) : tri u v w = tri w u v := by
  simp only [tri, inn, br]
  ring

-- 015
theorem tri_swap (u v w : Color) : tri u w v = -tri u v w := by
  simp only [tri, inn, br]
  ring

-- 016
theorem normal_to_plane (u v : Color) (r s : ℝ) : inn (br u v) (r • u + s • v) = 0 := by
  simp [inn, br]
  ring

-- 017
theorem lagrange (u v : Color) : size2 (br u v) + (inn u v)^2 = size2 u * size2 v := by
  simp only [inn, size2, br]
  ring

-- 018
theorem mixed_gram (u v w z : Color) : inn (br u v) (br w z) = inn u w * inn v z - inn u z * inn v w := by
  simp only [inn, br]
  ring

-- 019
theorem bracket_bound (u v : Color) : size2 (br u v) ≤ size2 u * size2 v := by
  linarith [lagrange u v, sq_nonneg (inn u v)]

-- 020
theorem commuting_iff (u v : Color) : br u v = 0 ↔ (inn u v)^2 = size2 u * size2 v := by
  rw [← size_definite]
  constructor <;> intro h <;> linarith [lagrange u v]

-- 021
theorem volume_bound (u v w : Color) : (tri u v w)^2 ≤ size2 u * size2 (br v w) := by
  unfold tri
  linarith [lagrange u (br v w), size_nonneg (br u (br v w))]

-- 022
theorem magnetic_nonneg (u v w : Color) : 0 ≤ mag u v w := by
  unfold mag
  linarith [size_nonneg (br u v), size_nonneg (br v w), size_nonneg (br w u)]

-- 023
theorem flat_iff (u v w : Color) :
    mag u v w = 0 ↔ br u v = 0 ∧ br v w = 0 ∧ br w u = 0 := by
  unfold mag
  simp only [← size_definite]
  constructor
  · intro h
    have h₁ := size_nonneg (br u v)
    have h₂ := size_nonneg (br v w)
    have h₃ := size_nonneg (br w u)
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁,h₂,h₃⟩
    linarith

-- 024
theorem mag_scale (u v w : Color) (r : ℝ) :
    mag (r • u) (r • v) (r • w) = r^4 * mag u v w := by
  simp only [mag, bracket_homogeneous, size_scale]
  ring

-- 025
theorem equal_sizes_distinct_magnetism :
    ∃ u v w : Color, size2 u = size2 v ∧ size2 v = size2 w ∧
      mag u u u = 0 ∧ mag u v w = 3/2 := by
  refine ⟨(1,0,0), (0,1,0), (0,0,1), ?_⟩
  norm_num [mag, size2, br]

end Color

section Homogeneous

-- Twice the magnetic density in units of coupling one.
def V (a d x : ℝ) := a^2*d^2 + d^2*x^2 + x^2*a^2
def radius2 (a d x : ℝ) := a^2+d^2+x^2
def bend (a d x h : ℝ) := V a d (x+h) + V a d (x-h) - 2*V a d x
variable (a d x h r : ℝ)

-- 026
theorem diagonal_field : 2 * mag (a,0,0) (0,d,0) (0,0,x) = V a d x := by
  simp only [mag, br, size2, V]
  ring

-- 027
theorem pair_squares : V a d x = (a*d)^2+(d*x)^2+(x*a)^2 := by
  unfold V
  ring

-- 028
theorem potential_nonneg : 0 ≤ V a d x := by
  rw [pair_squares]
  positivity

-- 029
theorem cyclic : V a d x = V d x a := by
  unfold V
  ring

-- 030
theorem radial_scaling : V (r*a) (r*d) (r*x) = r^4*V a d x := by
  unfold V
  ring

-- 031
theorem quartic_split : V a d x = (a*d)^2 + (a^2+d^2)*x^2 := by
  unfold V
  ring

-- 032
theorem axis_valley : V a 0 0 = 0 := by
  simp [V]

-- 033
theorem pair_lower : (a*d)^2 ≤ V a d x := by
  rw [quartic_split]
  exact le_add_of_nonneg_right (by positivity)

-- 034
theorem valley_iff : V a d x = 0 ↔ a*d = 0 ∧ d*x = 0 ∧ x*a = 0 := by
  rw [pair_squares]
  constructor
  · intro h0
    exact ⟨by nlinarith [sq_nonneg (d*x), sq_nonneg (x*a), sq_nonneg (a*d)],
      by nlinarith [sq_nonneg (a*d), sq_nonneg (x*a), sq_nonneg (d*x)],
      by nlinarith [sq_nonneg (a*d), sq_nonneg (d*x), sq_nonneg (x*a)]⟩
  · rintro ⟨h₁,h₂,h₃⟩
    simp [h₁,h₂,h₃]

-- 035
theorem nonzero_pair (ha : a ≠ 0) (hd : d ≠ 0) : 0 < V a d x := by
  exact (sq_pos_of_ne_zero (mul_ne_zero ha hd)).trans_le (pair_lower a d x)

-- 036
theorem axis_obstruction (hr : 0 < r) : ¬ ∀ u v w, r*radius2 u v w ≤ V u v w := by
  intro hyp
  have ht := hyp 1 0 0
  norm_num [radius2, V] at ht
  linarith

-- 037
theorem radial_identity : radius2 a d x ^ 2 = a^4 + d^4 + x^4 + 2*V a d x := by
  unfold radius2 V
  ring

-- 038
theorem anisotropy : 2*(radius2 a d x ^ 2 - 3*V a d x) = (a^2-d^2)^2+(d^2-x^2)^2+(x^2-a^2)^2 := by
  unfold radius2 V
  ring

-- 039
theorem radial_ceiling : 3*V a d x ≤ radius2 a d x ^ 2 := by
  linarith [anisotropy a d x, sq_nonneg (a^2-d^2), sq_nonneg (d^2-x^2), sq_nonneg (x^2-a^2)]

-- 040
theorem isotropic_sharp : 3*V a a a = radius2 a a a ^ 2 := by
  unfold radius2 V
  ring

-- 041
theorem step_energy : V a d (x+h)-V a d x = (a^2+d^2)*h*(2*x+h) := by
  unfold V
  ring

-- 042
theorem centered_work : V a d (x+h)-V a d (x-h) = 4*(a^2+d^2)*x*h := by
  unfold V
  ring

-- 043
theorem bend_exact : bend a d x h = 2*(a^2+d^2)*h^2 := by
  unfold bend V
  ring

-- 044
theorem bend_nonnegative : 0 ≤ bend a d x h := by
  rw [bend_exact]
  positivity

-- 045
theorem bend_additive : bend a d x (h+r)+bend a d x (h-r) = 2*bend a d x h+2*bend a d x r := by
  simp only [bend_exact]
  ring

-- 046
theorem bend_trace : bend a d x h + bend d x a h + bend x a d h = 4*h^2*radius2 a d x := by
  simp only [bend_exact, radius2]
  ring

-- 047
theorem recover_axis : bend a d x h + bend x a d h - bend d x a h = 4*h^2*a^2 := by
  simp only [bend_exact]
  ring

-- 048
theorem outward_step (hx : 0 ≤ x) (hh : 0 ≤ h) : V a d x ≤ V a d (x+h) := by
  apply sub_nonneg.mp
  rw [step_energy]
  positivity

-- 049
theorem bend_detects (hh : h ≠ 0) : bend a d x h = 0 ↔ a = 0 ∧ d = 0 := by
  rw [bend_exact, mul_eq_zero, mul_eq_zero]
  simp [hh]
  constructor
  · intro h0
    exact ⟨by nlinarith [sq_nonneg d], by nlinarith [sq_nonneg a]⟩
  · rintro ⟨rfl,rfl⟩
    norm_num

-- 050
theorem flat_but_stiff (ha : a ≠ 0) (hh : h ≠ 0) : V a 0 0 = 0 ∧ 0 < bend a 0 0 h := by
  refine ⟨axis_valley a, ?_⟩
  rw [bend_exact]
  positivity

end Homogeneous

section Mixing

-- Two coupled channels on the complement of a putative vacuum.
def Q (a b c x y : ℝ) := a*x^2 + 2*b*x*y + c*y^2
def det2 (a b c : ℝ) := a*c - b^2
def Lower (a b c m : ℝ) := ∀ x y : ℝ, m*(x^2+y^2) ≤ Q a b c x y
variable (a b c m x y t : ℝ)

-- 051
theorem exchange : Q a b c x y = Q c b a y x := by
  unfold Q
  ring

-- 052
theorem opposite_sign : Q a (-b) c x y = Q a b c x (-y) := by
  unfold Q
  ring

-- 053
theorem read_coupling : Q a b c x y - Q a b c x (-y) = 4*b*x*y := by
  unfold Q
  ring

-- 054
theorem mix_shift : Q a b c x y - m*(x^2+y^2) = Q (a-m) b (c-m) x y := by
  unfold Q
  ring

-- 055
theorem mix_complete : a*Q a b c x y = (a*x+b*y)^2 + det2 a b c*y^2 := by
  unfold Q det2
  ring

-- 056
theorem mix_witness : Q a b c (-b) a = a*det2 a b c := by
  unfold Q det2
  ring

-- 057
theorem det_translate : det2 (a-m) b (c-m) = det2 a b c - m*(a+c)+m^2 := by
  unfold det2
  ring

-- 058
theorem lower_left (hl : Lower a b c m) : m ≤ a := by
  simpa [Q] using hl 1 0

-- 059
theorem lower_right (hl : Lower a b c m) : m ≤ c := by
  simpa [Q] using hl 0 1

-- 060
theorem lower_exchange : Lower a b c m ↔ Lower c b a m := by
  constructor <;> intro hh u v <;> rw [exchange, add_comm] <;> exact hh v u

-- 061
theorem lower_weaken (hl : Lower a b c m) (ht : t ≤ m) : Lower a b c t := by
  intro u v
  exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ u^2+v^2)).trans (hl u v)

-- 062
theorem lower_shift : Lower a b c m ↔ ∀ u v, 0 ≤ Q (a-m) b (c-m) u v := by
  unfold Lower
  simp only [← mix_shift, sub_nonneg]

-- 063
theorem positive_pivot (ha : 0 < a) (hd : 0 ≤ det2 a b c) : 0 ≤ Q a b c x y := by
  apply nonneg_of_mul_nonneg_right _ ha
  rw [mix_complete]
  positivity

-- 064
theorem pivot_test (ha : m < a) : Lower a b c m ↔ b^2 ≤ (a-m)*(c-m) := by
  rw [lower_shift]
  constructor
  · intro h
    have h0 := h (-b) (a-m)
    rw [mix_witness] at h0
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h0 (sub_pos.mpr ha))
  · intro hd u v
    exact positive_pivot _ _ _ _ _ (sub_pos.mpr ha) (sub_nonneg.mpr hd)

-- 065
theorem negative_direction (ha : 0 < a) (hd : a*c < b^2) : Q a b c (-b) a < 0 := by
  rw [mix_witness]
  exact mul_neg_of_pos_of_neg ha (sub_neg.mpr hd)

-- 066
theorem null_direction (hd : a*c = b^2) : Q a b c (-b) a = 0 := by
  rw [mix_witness]
  simp [det2, hd]

-- 067
theorem symmetric_modes : 2*Q a b a x y = (a+b)*(x+y)^2 + (a-b)*(x-y)^2 := by
  unfold Q
  ring

-- 068
theorem symmetric_floor : Lower a b a m ↔ m ≤ a+b ∧ m ≤ a-b := by
  constructor
  · intro hl
    have h1 := hl 1 1
    have h2 := hl 1 (-1)
    unfold Q at h1 h2
    constructor <;> linarith
  · rintro ⟨h1,h2⟩ u v
    linarith [symmetric_modes a b u v, mul_le_mul_of_nonneg_right h1 (sq_nonneg (u+v)),
      mul_le_mul_of_nonneg_right h2 (sq_nonneg (u-v))]

-- 069
theorem absolute_floor : Lower a b a m ↔ m ≤ a - |b| := by
  rw [symmetric_floor]
  rcases le_total 0 b with hb | hn
  · rw [abs_of_nonneg hb]
    constructor
    · exact And.right
    · intro h; exact ⟨by linarith,h⟩
  · rw [abs_of_nonpos hn]
    constructor
    · rintro ⟨h,_⟩; linarith
    · intro h; constructor <;> linarith

-- 070
theorem saturated_mixing : ¬ ∃ m, 0 < m ∧ Lower a a a m := by
  rintro ⟨u,hu,hl⟩
  have h0 := ((symmetric_floor a a u).mp hl).2
  linarith

-- 071
theorem strict_mixing (hb : |b| < a) : ∃ m, 0 < m ∧ Lower a b a m := by
  exact ⟨a - |b|, sub_pos.mpr hb, (absolute_floor a b _).mpr le_rfl⟩

-- 072
theorem channel_penalty (ht : 0 < t) : -(b^2/t)*x^2 ≤ 2*b*x*y+t*y^2 := by
  apply (mul_le_mul_iff_right₀ ht).mp
  field_simp
  nlinarith [sq_nonneg (b*x+t*y)]

-- 073
theorem reserve_floor (ht : 0 < t) (ha : m+b^2/t ≤ a) (hc : m+t ≤ c) : Lower a b c m := by
  intro u v
  unfold Q
  linarith [channel_penalty b u v t ht, mul_le_mul_of_nonneg_right ha (sq_nonneg u),
    mul_le_mul_of_nonneg_right hc (sq_nonneg v)]

-- 074
theorem two_site_example : Lower 3 1 2 1 ∧ ¬ Lower 3 1 2 (3/2) := by
  rw [pivot_test 3 1 2 1 (by norm_num), pivot_test 3 1 2 (3/2) (by norm_num)]
  norm_num

-- 075
theorem same_diagonal_opposite_gap : Lower 1 0 1 1 ∧ ¬ ∃ m, 0 < m ∧ Lower 1 1 1 m := by
  exact ⟨(symmetric_floor 1 0 1).mpr (by norm_num), saturated_mixing 1⟩

end Mixing

section Spectra

-- A list is a finite counting measure. Repeated energies carry multiplicity.
def Obs (f : ℝ → ℝ) (L : List ℝ) := (L.map f).sum
def Above (d : ℝ) (L : List ℝ) := ∀ x ∈ L, d ≤ x
def Edge (d : ℝ) (L : List ℝ) := Above d L ∧ d ∈ L
def Moment (m : ℕ) := Obs (fun x => x^m)
variable (f g : ℝ → ℝ) (a b : ℝ) (L M : List ℝ)

-- 076
theorem obs_join : Obs f (L ++ M) = Obs f L + Obs f M := by
  simp [Obs]

-- 077
theorem obs_add : Obs (fun x => f x + g x) L = Obs f L + Obs g L := by
  induction L with
  | nil => simp [Obs]
  | cons x xs ih => simp [Obs] at ih ⊢; linarith

-- 078
theorem obs_scale : Obs (fun x => a*f x) L = a * Obs f L := by
  induction L with
  | nil => simp [Obs]
  | cons x xs ih => simp [Obs] at ih ⊢; rw [ih, mul_add]

-- 079
theorem obs_shift : Obs f (L.map (fun x => x+a)) = Obs (fun x => f (x+a)) L := by
  simp [Obs, Function.comp_def]

-- 080
theorem obs_mono (h : ∀ x ∈ L, f x ≤ g x) : Obs f L ≤ Obs g L := by
  induction L with
  | nil => simp [Obs]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    simp only [Obs, List.map_cons, List.sum_cons]
    exact add_le_add h.1 (ih h.2)

-- 081
theorem obs_nonneg (h : ∀ x ∈ L, 0 ≤ f x) : 0 ≤ Obs f L := by
  simpa [Obs] using obs_mono (fun _ => 0) f L h

-- 082
theorem atom_le_obs (ha : a ∈ L) (hf : ∀ x ∈ L, 0 ≤ f x) : f a ≤ Obs f L := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at hf
    simp only [Obs, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with h | h
    · subst a
      exact le_add_of_nonneg_right (obs_nonneg f xs hf.2)
    · exact (ih h hf.2).trans (le_add_of_nonneg_left hf.1)

-- 083
theorem obs_zero (hf : ∀ x ∈ L, 0 ≤ f x) :
    Obs f L = 0 ↔ ∀ x ∈ L, f x = 0 := by
  constructor
  · intro h x hx
    exact le_antisymm ((atom_le_obs f x L hx hf).trans_eq h) (hf x hx)
  · intro h
    have hl := obs_mono f (fun _ => 0) L (fun x hx => (h x hx).le)
    exact le_antisymm (by simpa [Obs] using hl) (obs_nonneg f L hf)

-- 084
theorem moment_zero : Moment 0 L = (L.length : ℝ) := by
  induction L with
  | nil => simp [Moment, Obs]
  | cons x xs ih => simp [Moment, Obs] at ih ⊢; linarith

-- 085
theorem moment_two : Moment 2 L ≥ 0 :=
  obs_nonneg _ L (fun x _ => sq_nonneg x)

-- 086
theorem moment_join (m : ℕ) : Moment m (L ++ M) = Moment m L + Moment m M :=
  obs_join _ L M

-- 087
theorem mean_shift :
    Moment 1 (L.map (fun x => x+a)) = Moment 1 L + (L.length : ℝ)*a := by
  induction L with
  | nil => simp [Moment, Obs]
  | cons x xs ih => simp [Moment, Obs] at ih ⊢; linarith

-- 088
theorem centered_second :
    Obs (fun x => (x-a)^2) L = Moment 2 L - 2*a*Moment 1 L + a^2*L.length := by
  induction L with
  | nil => simp [Moment, Obs]
  | cons x xs ih => simp [Moment, Obs] at ih ⊢; linarith

-- 089
theorem moment_constraint :
    2*a*Moment 1 L ≤ Moment 2 L + a^2*L.length := by
  linarith [centered_second a L, obs_nonneg (fun x => (x-a)^2) L (fun x _ => sq_nonneg _)]

-- 090
theorem variance_rigid :
    Moment 2 L + a^2*L.length = 2*a*Moment 1 L ↔ ∀ x ∈ L, x = a := by
  have hz := obs_zero (fun x => (x-a)^2) L (fun x _ => sq_nonneg _)
  rw [centered_second] at hz
  simp only [sq_eq_zero_iff, sub_eq_zero] at hz
  rw [← hz]
  constructor <;> intro h <;> linarith

-- 091
theorem above_join : Above a (L ++ M) ↔ Above a L ∧ Above a M := by
  constructor
  · intro h
    exact ⟨fun x hx => h x (List.mem_append.mpr (.inl hx)),
           fun x hx => h x (List.mem_append.mpr (.inr hx))⟩
  · rintro ⟨hl,hm⟩ x hx
    exact (List.mem_append.mp hx).elim (hl x) (hm x)

-- 092
theorem above_weaken (hab : a ≤ b) (h : Above b L) : Above a L :=
  fun x hx => hab.trans (h x hx)

-- 093
theorem above_shift (h : Above a L) : Above (a+b) (L.map (fun x => x+b)) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  linarith [h x hx]

-- 094
theorem edge_unique (h : Edge a L) (k : Edge b L) : a = b :=
  le_antisymm (h.1 b k.2) (k.1 a h.2)

-- 095
theorem edge_maximal (h : Edge a L) : Above b L ↔ b ≤ a :=
  ⟨fun k => k a h.2, fun k => above_weaken b a L k h.1⟩

-- 096
theorem edge_join (h : Edge a L) (k : Above a M) : Edge a (L ++ M) :=
  ⟨(above_join a L M).mpr ⟨h.1,k⟩, List.mem_append.mpr (.inl h.2)⟩

-- 097
theorem edge_shift (h : Edge a L) : Edge (a+b) (L.map (fun x => x+b)) :=
  ⟨above_shift a b L h.1, List.mem_map.mpr ⟨a,h.2,rfl⟩⟩

-- 098
theorem floor_first (h : Above a L) : a*L.length ≤ Moment 1 L := by
  induction L with
  | nil => simp [Moment, Obs]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp [Moment, Obs] at ht ⊢
    linarith

-- 099
theorem same_mean_different_edge :
    Moment 1 [0,2] = Moment 1 [1,1] ∧ Edge 0 [0,2] ∧ Edge 1 [1,1] := by
  norm_num [Moment, Obs, Edge, Above]

-- 100
theorem variance_separates : Moment 2 [1,1] < Moment 2 [0,2] := by
  norm_num [Moment, Obs]

end Spectra

section Parity

-- Split all binary paths by parity. The input x shifts every excitation.
-- Four bits give two lists of length eight. Their first unequal power sum
-- has degree four and difference 24, by path_length and first_power.
def paths : ℕ → ℝ → List ℝ × List ℝ
  | 0, x => ([x], [])
  | n+1, x => ((paths n x).1 ++ (paths n (x+1)).2,
               (paths n x).2 ++ (paths n (x+1)).1)

def ev (n : ℕ) (x : ℝ) := (paths n x).1
def od (n : ℕ) (x : ℝ) := (paths n x).2
def diff (n : ℕ) (f : ℝ → ℝ) (x : ℝ) := Obs f (ev n x) - Obs f (od n x)
def powerD (n m : ℕ) := diff n (fun y => y^m)
variable (n m : ℕ) (x : ℝ) (f g : ℝ → ℝ)

-- 101
theorem even_step : ev (n+1) x = ev n x ++ od n (x+1) := by
  simp [ev, od, paths]

-- 102
theorem odd_step : od (n+1) x = od n x ++ ev n (x+1) := by
  simp [ev, od, paths]

-- 103
theorem path_bounds : Edge x (ev n x) ∧ Above (x+1) (od n x) := by
  induction n generalizing x with
  | zero => simp [Edge, Above, ev, od, paths]
  | succ n ih =>
    rw [even_step, odd_step, above_join]
    exact ⟨edge_join _ _ _ (ih x).1 (above_weaken _ _ _ (by linarith : x ≤ x+1+1) (ih (x+1)).2),
      (ih x).2, (ih (x+1)).1.1⟩

-- 104
theorem odd_edge : Edge (x+1) (od (n+1) x) := by
  refine ⟨(path_bounds (n+1) x).2, ?_⟩
  rw [odd_step]
  exact List.mem_append.mpr (.inr (path_bounds n (x+1)).1.2)

-- 105
theorem path_length :
    (ev (n+1) x).length = 2^n ∧ (od (n+1) x).length = 2^n := by
  induction n generalizing x with
  | zero => simp [ev, od, paths]
  | succ n ih =>
    rw [even_step (n+1) x, odd_step (n+1) x, List.length_append, List.length_append,
      (ih x).1, (ih x).2, (ih (x+1)).1, (ih (x+1)).2, pow_succ]
    constructor <;> omega

-- 106
theorem diff_base : diff 0 f x = f x := by
  simp [diff, Obs, ev, od, paths]

-- 107
theorem diff_step : diff (n+1) f x = diff n f x - diff n f (x+1) := by
  unfold diff
  rw [even_step, odd_step, obs_join, obs_join]
  ring

-- 108
theorem diff_add : diff n (fun t => f t + g t) x = diff n f x + diff n g x := by
  simp only [diff, obs_add]
  ring

-- 109
theorem diff_scale (a : ℝ) : diff n (fun t => a*f t) x = a * diff n f x := by
  simp only [diff, obs_scale]
  ring

-- 110
theorem diff_const (a : ℝ) : diff (n+1) (fun _ => a) x = 0 := by
  induction n generalizing x with
  | zero => rw [diff_step, diff_base, diff_base, sub_self]
  | succ n ih => rw [diff_step, ih, ih, sub_zero]

-- 111
theorem diff_translate (a : ℝ) : diff n (fun t => f (t+a)) x = diff n f (x+a) := by
  induction n generalizing x with
  | zero => simp only [diff_base]
  | succ n ih =>
    rw [diff_step, ih, ih, diff_step, show x+1+a = x+a+1 by ring]

-- 112
theorem diff_product :
    diff (n+1) (fun t => t*f t) x =
    x*diff (n+1) f x - (n+1 : ℝ)*diff n f (x+1) := by
  induction n generalizing x with
  | zero => simp only [diff_step, diff_base, Nat.cast_zero]; ring
  | succ n ih =>
    rw [diff_step, ih x, ih (x+1), diff_step (n+1) x f,
      diff_step n (x+1) f, Nat.cast_succ]
    ring

-- 113
theorem power_rec :
    powerD (n+1) (m+1) x = x*powerD (n+1) m x - (n+1 : ℝ)*powerD n m (x+1) := by
  unfold powerD
  simp only [pow_succ']
  exact diff_product n x (fun t => t^m)

-- 114
theorem power_vanish (h : m < n) : powerD n m x = 0 := by
  induction m generalizing n x with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simpa only [powerD, pow_zero] using diff_const n x 1
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [power_rec, ih (n+1) x (by omega), ih n (x+1) (by omega)]
      ring

-- 115
theorem first_power :
    powerD n n x = (-1 : ℝ)^n * n.factorial := by
  induction n generalizing x with
  | zero => simp [powerD, diff_base]
  | succ n ih =>
    rw [power_rec, power_vanish (n+1) n x (by omega), ih, Nat.factorial_succ, pow_succ]
    push_cast
    ring

-- 116
theorem moment_agreement (h : m < n) : Moment m (ev n x) = Moment m (od n x) :=
  sub_eq_zero.mp (power_vanish n m x h)

-- 117
theorem moment_separates : Moment n (ev n x) ≠ Moment n (od n x) := by
  apply sub_ne_zero.mp
  change powerD n n x ≠ 0
  rw [first_power]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast Nat.factorial_ne_zero n)

-- 118
theorem shifted_agreement (a : ℝ) (h : m < n) :
    Obs (fun t => (t+a)^m) (ev n x) = Obs (fun t => (t+a)^m) (od n x) := by
  apply sub_eq_zero.mp
  exact (diff_translate n x (fun t => t^m) a).trans (power_vanish n m (x+a) h)

-- 119
theorem finite_ambiguity :
    ∃ L M, Edge x L ∧ Edge (x+1) M ∧ (∀ k ≤ n, Moment k L = Moment k M) ∧
      Moment (n+1) L ≠ Moment (n+1) M :=
  ⟨ev (n+1) x, od (n+1) x, (path_bounds _ _).1, odd_edge _ _,
    fun k hk => moment_agreement _ _ _ (by omega), moment_separates _ _⟩

-- 120
theorem no_reconstruction (R : (ℕ → ℝ) → ℝ)
    (locality : ∀ f g, (∀ k ≤ n, f k = g k) → R f = R g) :
    ¬ ∀ (L : List ℝ) d, 0 < d → Edge d L → R (fun k => Moment k L) = d := by
  intro hr
  obtain ⟨L,M,hl,hm,he,_⟩ := finite_ambiguity n 1
  have hp := locality (fun k => Moment k L) (fun k => Moment k M) he
  rw [hr L 1 (by norm_num) hl, hr M (1+1) (by norm_num) hm] at hp
  norm_num at hp

-- 121
theorem edge_error (y : ℝ) : 1/2 ≤ |y-x| ∨ 1/2 ≤ |y-(x+1)| := by
  by_contra! h
  linarith [le_abs_self (y-x), neg_le_abs (y-(x+1))]

-- 122
theorem even_positive (hx : 0 < x) : ∀ t ∈ ev n x, 0 < t :=
  fun t ht => hx.trans_le ((path_bounds n x).1.1 t ht)

-- 123
theorem odd_uniform (hx : 0 ≤ x) : Above 1 (od n x) :=
  above_weaken _ _ _ (by linarith : (1:ℝ) ≤ x+1) (path_bounds n x).2

-- 124
theorem even_nonuniform : ¬ ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ, 0 < y → Above c (ev n y) := by
  rintro ⟨c,hc,h⟩
  have h0 := h (c/2) (by positivity) (c/2) (path_bounds n (c/2)).1.2
  linarith

-- 125
theorem opposite_families :
    ∃ A B : ℝ → List ℝ, (∀ y : ℝ, 0 < y → (∀ t ∈ A y, 0 < t) ∧ Above 1 (B y) ∧
      ∀ k ≤ n, Moment k (A y) = Moment k (B y)) ∧
      ¬ ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ, 0 < y → Above c (A y) :=
  ⟨ev (n+1), od (n+1), fun y hy => ⟨even_positive _ _ hy, odd_uniform _ _ hy.le,
    fun k hk => moment_agreement _ _ _ (by omega)⟩, even_nonuniform _⟩

end Parity

section Decay

def heat (t x : ℝ) := Real.exp (-t*x)
def corr (L : List ℝ) (t : ℝ) := Obs (heat t) L
variable (t s x y d : ℝ) (L M : List ℝ) (n : ℕ)

-- 126
theorem heat_pos : 0 < heat t x := Real.exp_pos _

-- 127
theorem heat_initial : heat 0 x = 1 := by simp [heat]

-- 128
theorem heat_comp : heat (t+s) x = heat t x * heat s x := by
  unfold heat
  rw [← Real.exp_add]
  congr 1
  ring

-- 129
theorem heat_translate : heat t (x+y) = heat t x * heat t y := by
  simp [heat, mul_add, Real.exp_add]

-- 130
theorem heat_order (ht : 0 < t) : heat t x ≤ heat t y ↔ y ≤ x := by
  simp only [heat, Real.exp_le_exp]
  constructor <;> intro h <;> nlinarith

-- 131
theorem heat_bound (ht : 0 ≤ t) (hxy : x ≤ y) : heat t y ≤ heat t x := by
  rcases ht.eq_or_lt with h | h
  · subst t
    simp [heat_initial]
  · exact (heat_order t y x h).mpr hxy

-- 132
theorem heat_at_most_one (ht : 0 ≤ t) (hx : 0 ≤ x) : heat t x ≤ 1 := by
  simpa [heat] using heat_bound t 0 x ht hx

-- 133
theorem corr_initial : corr L 0 = (L.length : ℝ) := by
  unfold corr
  rw [show heat 0 = (fun _ => 1) from funext heat_initial]
  simpa [Moment] using moment_zero L

-- 134
theorem corr_join : corr (L ++ M) t = corr L t + corr M t :=
  obs_join _ _ _

-- 135
theorem corr_nonneg : 0 ≤ corr L t :=
  obs_nonneg (heat t) L (fun z _ => (heat_pos t z).le)

-- 136
theorem corr_lower (hx : x ∈ L) : heat t x ≤ corr L t :=
  atom_le_obs (heat t) x L hx (fun z _ => (heat_pos t z).le)

-- 137
theorem corr_positive (h : Edge x L) : 0 < corr L t :=
  (heat_pos t x).trans_le (corr_lower t x L h.2)

-- 138
theorem corr_shift :
    corr (L.map (fun z => z+x)) t = heat t x * corr L t := by
  unfold corr
  rw [obs_shift, ← obs_scale]
  congr 1
  funext z
  rw [heat_translate, mul_comm]

-- 139
theorem corr_decay (hs : 0 ≤ s) (h : Above d L) :
    corr L (t+s) ≤ heat s d * corr L t := by
  unfold corr
  rw [← obs_scale]
  apply obs_mono
  intro z hz
  rw [heat_comp, mul_comm]
  exact mul_le_mul_of_nonneg_right (heat_bound s d z hs (h z hz)) (heat_pos t z).le

-- 140
theorem corr_upper (ht : 0 ≤ t) (h : Above d L) :
    corr L t ≤ heat t d * L.length := by
  simpa only [zero_add, corr_initial] using corr_decay 0 t d L ht h

-- 141
theorem corr_sandwich (ht : 0 ≤ t) (h : Edge d L) :
    heat t d ≤ corr L t ∧ corr L t ≤ heat t d * L.length :=
  ⟨corr_lower t d L h.2, corr_upper t d L ht h.1⟩

-- 142
theorem corr_antitone (h : Above 0 L) : Antitone (corr L) := by
  intro u v huv
  have hc := corr_decay u (v-u) 0 L (sub_nonneg.mpr huv) h
  simpa [heat, show u+(v-u) = v by ring] using hc

-- 143
theorem heat_ratio : heat t x / heat t y = heat t (x-y) := by
  unfold heat
  rw [← Real.exp_sub, mul_sub]

-- 144
theorem diff_exponential :
    diff n (heat t) x = heat t x * (1-heat t 1)^n := by
  induction n generalizing x with
  | zero => simp [diff_base]
  | succ n ih =>
    rw [diff_step, ih, ih, heat_translate, pow_succ]
    ring

-- 145
theorem heat_separates (ht : 0 < t) : corr (od n x) t < corr (ev n x) t := by
  apply sub_pos.mp
  change 0 < diff n (heat t) x
  rw [diff_exponential]
  have hs : heat t 1 < 1 := by simp [heat, ht]
  exact mul_pos (heat_pos t x) (pow_pos (sub_pos.mpr hs) n)

-- 146
theorem one_step_loss : 1 - heat t 1 ≤ t := by
  simp only [heat, mul_one]
  linarith [Real.add_one_le_exp (-t)]

-- 147
theorem heat_resolution (ht : 0 ≤ t) (hx : 0 ≤ x) :
    corr (ev n x) t - corr (od n x) t ≤ t^n := by
  change diff n (heat t) x ≤ _
  rw [diff_exponential]
  have h : 0 ≤ 1 - heat t 1 := sub_nonneg.mpr (heat_at_most_one t 1 ht (by norm_num))
  have hp := pow_le_pow_left₀ h (one_step_loss t) n
  exact (mul_le_of_le_one_left (pow_nonneg h n) (heat_at_most_one t x ht hx)).trans hp

-- 148
theorem decay_implies_edge (h : Edge x L)
    (bound : ∀ u : ℝ, 0 ≤ u → corr L u ≤ heat u d * L.length) : d ≤ x := by
  by_contra! hx
  let u : ℝ := L.length / (d-x)
  have hu : 0 ≤ u := div_nonneg (by positivity) (sub_nonneg.mpr hx.le)
  have hr := (div_le_iff₀ (heat_pos u d)).mpr
    (show heat u x ≤ (L.length:ℝ) * heat u d by
      rw [mul_comm]
      exact (corr_lower _ _ _ h.2).trans (bound u hu))
  rw [heat_ratio, heat] at hr
  have he : -u*(x-d) = L.length := by
    unfold u
    rw [show x-d = -(d-x) by ring, neg_mul_neg]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hx.ne')
  rw [he] at hr
  linarith [Real.add_one_le_exp (L.length:ℝ)]

-- 149
theorem decay_iff (h : Edge x L) :
    (∀ u : ℝ, 0 ≤ u → corr L u ≤ heat u d * L.length) ↔ d ≤ x :=
  ⟨decay_implies_edge x d L h, fun hd _ hu =>
    corr_upper _ _ _ hu ((edge_maximal x d L h).mpr hd)⟩

-- 150
theorem matched_but_detectable (ht : 0 < t) (hx : 0 ≤ x) :
    (∀ k ≤ n, Moment k (ev (n+1) x) = Moment k (od (n+1) x)) ∧
    0 < corr (ev (n+1) x) t - corr (od (n+1) x) t ∧
    corr (ev (n+1) x) t - corr (od (n+1) x) t ≤ t^(n+1) :=
  ⟨fun k hk => moment_agreement _ _ _ (by omega),
    sub_pos.mpr (heat_separates t x _ ht), heat_resolution t x _ ht.le hx⟩

end Decay

section Refinement

-- A certified reference floor and an additive loss at each refinement.
def cost (e : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, e i
def Steps (g e : ℕ → ℝ) := ∀ n, g n - e n ≤ g (n+1)
def Uniform (g : ℕ → ℝ) := ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ g n

variable (e g h : ℕ → ℝ) (n : ℕ) (b c r : ℝ)

-- 151
theorem cost_next : cost e (n+1) = cost e n + e n := Finset.sum_range_succ e n

-- 152
theorem cost_add : cost (fun k => e k + g k) n = cost e n + cost g n := by
  simp only [cost, Finset.sum_add_distrib]

-- 153
theorem cost_scale : cost (fun k => r*e k) n = r * cost e n := by
  simp only [cost, Finset.mul_sum]

-- 154
theorem cost_mono (hle : ∀ k, e k ≤ g k) : cost e n ≤ cost g n :=
  Finset.sum_le_sum (fun i _ => hle i)

-- 155
theorem cost_nonneg (he : ∀ k, 0 ≤ e k) : 0 ≤ cost e n :=
  Finset.sum_nonneg (fun i _ => he i)

-- 156
theorem accumulated (hs : Steps g e) : g 0 - cost e n ≤ g n := by
  induction n with
  | zero => simp [cost]
  | succ n ih => rw [cost_next]; linarith [hs n]

-- 157
theorem paid_floor (hs : Steps g e) (he : ∀ k, cost e k ≤ b) :
    g 0 - b ≤ g n :=
  (sub_le_sub_left (he n) _).trans (accumulated e g n hs)

-- 158
theorem survives (hs : Steps g e) (he : ∀ k, cost e k ≤ b) (hb : b < g 0) :
    Uniform g :=
  ⟨g 0-b, sub_pos.mpr hb, fun k => paid_floor e g k b hs he⟩

-- 159
theorem uniform_weaken (hg : Uniform g) (hle : ∀ k, g k ≤ h k) : Uniform h := by
  obtain ⟨d,hd,hg⟩ := hg
  exact ⟨d,hd,fun k => (hg k).trans (hle k)⟩

-- 160
theorem uniform_rescale (hg : Uniform g) (hr : 0 < r) : Uniform (fun k => r*g k) := by
  obtain ⟨d,hd,hg⟩ := hg
  exact ⟨r*d,mul_pos hr hd,fun k => mul_le_mul_of_nonneg_left (hg k) hr.le⟩

-- 161
theorem uniform_min : Uniform (fun k => min (g k) (h k)) ↔ Uniform g ∧ Uniform h := by
  constructor
  · intro hh
    exact ⟨uniform_weaken _ _ hh (fun k => min_le_left _ _),
      uniform_weaken _ _ hh (fun k => min_le_right _ _)⟩
  · rintro ⟨⟨a,ha,ga⟩,⟨d,hd,hd'⟩⟩
    exact ⟨min a d, lt_min ha hd, fun k => min_le_min (ga k) (hd' k)⟩

-- 162
theorem uniform_failure : ¬ Uniform g ↔ ∀ d : ℝ, 0 < d → ∃ k, g k < d := by
  unfold Uniform
  push Not
  rfl

-- 163
theorem steps_relax (hs : Steps g e) (hle : ∀ k, e k ≤ h k) : Steps g h :=
  fun k => (sub_le_sub_left (hle k) _).trans (hs k)

-- 164
theorem steps_combine (hs : Steps g e) (ht : Steps h (fun k => b*e k)) :
    Steps (fun k => g k + h k) (fun k => (1+b)*e k) := by
  intro k
  linarith [hs k, ht k]

-- 165
theorem telescope : cost (fun k => h k - h (k+1)) n = h 0 - h n := by
  induction n with
  | zero => simp [cost]
  | succ n ih => rw [cost_next, ih]; ring

-- 166
theorem reserve_cost (hl : ∀ k, e k ≤ h k - h (k+1)) (hh : ∀ k, 0 ≤ h k) :
    cost e n ≤ h 0 := by
  exact (cost_mono e _ n hl).trans ((telescope h n).le.trans (sub_le_self _ (hh n)))

-- 167
theorem reserve_survives (hs : Steps g e) (hl : ∀ k, e k ≤ h k - h (k+1))
    (hh : ∀ k, 0 ≤ h k) (hm : h 0 < g 0) : Uniform g :=
  survives e g (h 0) hs (fun k => reserve_cost e h k hl hh) hm

-- 168
theorem geometric_bill :
    cost (fun k => b*(1-r)*r^k) n = b-b*r^n := by
  induction n with
  | zero => simp [cost]
  | succ n ih => rw [cost_next, ih, pow_succ]; ring

-- 169
theorem geometric_survival (hs : Steps g e) (hl : ∀ k, e k ≤ b*(1-r)*r^k)
    (hb : 0 ≤ b) (hr : 0 ≤ r) (hm : b < g 0) : Uniform g := by
  apply survives e g b hs _ hm
  intro k
  refine (cost_mono e _ k hl).trans ?_
  rw [geometric_bill]
  exact sub_le_self _ (by positivity)

-- 170
theorem shrink_positive (hr : 0 < r) : 0 < r^n := pow_pos hr n

-- 171
theorem shrink_fails (hs : r < 1) : ¬ Uniform (fun k => r^k) := by
  rw [uniform_failure]
  intro a ha
  exact exists_pow_lt_of_lt_one ha hs

-- 172
theorem critical_loss : Steps (fun k => r^k) (fun k => (1-r)*r^k) := by
  intro k
  change r^k - (1-r)*r^k ≤ r^(k+1)
  rw [pow_succ]
  exact le_of_eq (by ring)

-- 173
theorem strict_budget_needed (hr : 0 < r) (hs : r < 1) :
    (∀ k : ℕ, 0 < r^k) ∧ (∀ k, cost (fun i => (1-r)*r^i) k < 1) ∧
    ¬ Uniform (fun k => r^k) := by
  refine ⟨fun k => pow_pos hr k, fun k => ?_, shrink_fails r hs⟩
  have hq := geometric_bill k 1 r
  simp only [one_mul] at hq
  rw [hq]
  exact sub_lt_self _ (pow_pos hr _)

-- 174
theorem step_from_blocks (a u v : ℕ → ℝ)
    (blocks : ∀ k, Lower (a k) (u k) (v k) (g k-e k))
    (probe : ∀ k, ∃ x y, x^2+y^2 = 1 ∧ Q (a k) (u k) (v k) x y ≤ g (k+1)) :
    Steps g e := by
  intro k
  obtain ⟨x,y,hxy,hq⟩ := probe k
  have hb := blocks k x y
  rw [hxy, mul_one] at hb
  exact hb.trans hq

-- 175
theorem schur_survival (a u v : ℕ → ℝ)
    (hp : ∀ k, g k-e k < a k)
    (hd : ∀ k, (u k)^2 ≤ (a k-(g k-e k))*(v k-(g k-e k)))
    (probe : ∀ k, ∃ x y, x^2+y^2 = 1 ∧ Q (a k) (u k) (v k) x y ≤ g (k+1))
    (he : ∀ k, cost e k ≤ b) (hb : b < g 0) : Uniform g :=
  survives e g b (step_from_blocks e g a u v
    (fun k => (pivot_test _ _ _ _ (hp k)).mpr (hd k)) probe) he hb

end Refinement

section Probes
open Filter Topology

-- Bounds are on the excited sector. A channel missing an excitation
-- need not see its energy. No cyclicity or gauge reduction is presumed.
def Decays (F : ℝ → ℝ) (B d : ℝ) := ∀ t : ℝ, 0 ≤ t → F t ≤ B*heat t d
def Visible (F : ℝ → ℝ) (x : ℝ) := ∃ p : ℝ, 0 < p ∧ ∀ t : ℝ, 0 ≤ t → p*heat t x ≤ F t
def LimitProbe (P : ℕ → ℝ → ℝ) (F : ℝ → ℝ) :=
  ∀ t : ℝ, 0 ≤ t → Tendsto (fun n => P n t) atTop (𝓝 (F t))
variable (F G : ℝ → ℝ) (P : ℕ → ℝ → ℝ) (A B d x y p : ℝ)

-- 176
theorem pure_decay : Decays (heat · x) 1 x := by
  intro t _
  simp

-- 177
theorem pure_visible : Visible (heat · x) x :=
  ⟨1, by norm_num, fun _ _ => by simp⟩

-- 178
theorem visible_positive (hv : Visible F x) (t : ℝ) (ht : 0 ≤ t) : 0 < F t := by
  obtain ⟨w,hw,h⟩ := hv
  exact (mul_pos hw (heat_pos t x)).trans_le (h t ht)

-- 179
theorem decay_initial (hd : Decays F B d) : F 0 ≤ B := by
  simpa [heat_initial] using hd 0 le_rfl

-- 180
theorem visible_budget (hv : Visible F x) (hd : Decays F B d) : 0 < B :=
  (visible_positive F x hv 0 le_rfl).trans_le (decay_initial F B d hd)

-- 181
theorem weaker_exponent (hd : Decays F B d) (hb : 0 ≤ B) (hx : x ≤ d) :
    Decays F B x :=
  fun t ht => (hd t ht).trans (mul_le_mul_of_nonneg_left (heat_bound t x d ht hx) hb)

-- 182
theorem larger_budget (hd : Decays F A d) (hab : A ≤ B) : Decays F B d :=
  fun t ht => (hd t ht).trans (mul_le_mul_of_nonneg_right hab (heat_pos t d).le)

-- 183
theorem add_decay (hf : Decays F A d) (hg : Decays G B d) :
    Decays (fun t => F t + G t) (A+B) d := by
  intro t ht
  rw [add_mul]
  exact add_le_add (hf t ht) (hg t ht)

-- 184
theorem scale_decay (hf : Decays F B d) (hp : 0 ≤ p) :
    Decays (fun t => p*F t) (p*B) d := by
  intro t ht
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf t ht) hp

-- 185
theorem add_visible (hf : Visible F x) (hg : ∀ t, 0 ≤ t → 0 ≤ G t) :
    Visible (fun t => F t + G t) x := by
  obtain ⟨w,hw,h⟩ := hf
  exact ⟨w,hw,fun t ht => (h t ht).trans (le_add_of_nonneg_right (hg t ht))⟩

-- 186
theorem scale_visible (hf : Visible F x) (hp : 0 < p) :
    Visible (fun t => p*F t) x := by
  obtain ⟨w,hw,h⟩ := hf
  refine ⟨p*w,mul_pos hp hw,fun t ht => ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h t ht) hp.le

-- 187
theorem product_decay (hf : Decays F A x) (hg : Decays G B y)
    (ha : 0 ≤ A) (hn : ∀ t, 0 ≤ t → 0 ≤ G t) :
    Decays (fun t => F t * G t) (A*B) (x+y) := by
  intro t ht
  rw [heat_translate, mul_mul_mul_comm]
  exact mul_le_mul (hf t ht) (hg t ht) (hn t ht) (mul_nonneg ha (heat_pos _ _).le)

-- 188
theorem product_visible (hf : Visible F x) (hg : Visible G y) :
    Visible (fun t => F t * G t) (x+y) := by
  have hn := visible_positive F x hf
  obtain ⟨w,hw,h⟩ := hf
  obtain ⟨v,hv,k⟩ := hg
  refine ⟨w*v,mul_pos hw hv,fun t ht => ?_⟩
  rw [heat_translate, mul_mul_mul_comm]
  exact mul_le_mul (h t ht) (k t ht) (mul_pos hv (heat_pos _ _)).le (hn t ht).le

-- 189
theorem separation_time (hp : 0 < p) (hb : 0 ≤ B) (hx : x < d) :
    ∃ t : ℝ, 0 ≤ t ∧ B*heat t d < p*heat t x := by
  let t := (B/p)/(d-x)
  have ht : 0 ≤ t := div_nonneg (div_nonneg hb hp.le) (sub_pos.mpr hx).le
  refine ⟨t,ht,?_⟩
  have he : -t*(x-d) = B/p := by
    unfold t
    rw [show x-d = -(d-x) by ring, neg_mul_neg]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hx.ne')
  have hq : B/p < heat t x / heat t d := by
    rw [heat_ratio, heat, he]
    linarith [Real.add_one_le_exp (B/p)]
  have hr := (div_lt_div_iff₀ hp (heat_pos t d)).mp hq
  rwa [mul_comm (heat t x) p] at hr

-- 190
theorem visible_floor (hv : Visible F x) (hd : Decays F B d) : d ≤ x := by
  have hb := visible_budget F B d x hv hd
  obtain ⟨w,hw,h⟩ := hv
  by_contra! hx
  obtain ⟨t,ht,hs⟩ := separation_time B d x w hw hb.le hx
  exact (not_lt_of_ge ((h t ht).trans (hd t ht))) hs

-- 191
theorem invisible_below (hd : Decays F B d) (hx : x < d) : ¬ Visible F x :=
  fun hv => (not_lt_of_ge (visible_floor F B d x hv hd)) hx

-- 192
theorem pure_iff : Decays (heat · x) 1 d ↔ d ≤ x := by
  constructor
  · exact visible_floor _ 1 d x (pure_visible x)
  · exact weaker_exponent _ 1 x d (pure_decay x) (by norm_num)

-- 193
theorem count_visible (L : List ℝ) (hx : x ∈ L) : Visible (corr L) x :=
  ⟨1, by norm_num, fun t _ => by simpa using corr_lower t x L hx⟩

-- 194
theorem count_decay (L : List ℝ) (hl : Above d L) : Decays (corr L) L.length d :=
  fun t ht => by rw [mul_comm]; exact corr_upper t d L ht hl

-- 195
theorem pass_decay (hl : LimitProbe P F) (hd : ∀ n, Decays (P n) B d) : Decays F B d := by
  intro t ht
  exact le_of_tendsto (hl t ht) (Eventually.of_forall (fun n => hd n t ht))

-- 196
theorem pass_visibility (hl : LimitProbe P F) (hp : 0 < p)
    (hv : ∀ n t, 0 ≤ t → p*heat t x ≤ P n t) : Visible F x :=
  ⟨p,hp,fun t ht => ge_of_tendsto (hl t ht) (Eventually.of_forall (fun n => hv n t ht))⟩

-- 197
theorem refining_decay (g : ℕ → ℝ) (hl : LimitProbe P F) (hb : 0 ≤ B)
    (hd : ∀ n, Decays (P n) B (g n)) (hg : Uniform g) :
    ∃ m : ℝ, 0 < m ∧ Decays F B m := by
  obtain ⟨m,hm,hm'⟩ := hg
  exact ⟨m,hm,pass_decay F P B m hl (fun n => weaker_exponent _ _ _ _ (hd n) hb (hm' n))⟩

-- 198
theorem loss_to_edge (e g : ℕ → ℝ) (hl : LimitProbe P F) (hb : 0 ≤ B)
    (hd : ∀ n, Decays (P n) B (g n)) (hs : Steps g e)
    (he : ∀ n, cost e n ≤ A) (hv : Visible F x) : g 0 - A ≤ x := by
  apply visible_floor F B _ x hv
  exact pass_decay F P B _ hl (fun n => weaker_exponent _ _ _ _ (hd n) hb (paid_floor e g n A hs he))

-- 199
theorem gapless_limit_obstruction (hl : LimitProbe P F) (hd : 0 < d)
    (hv : ∀ m : ℝ, 0 < m → ∃ z, z < m ∧ Visible F z) :
    ¬ ∀ n, Decays (P n) B d := by
  intro h
  obtain ⟨z,hz,hv'⟩ := hv d hd
  exact invisible_below F B d z (pass_decay F P B d hl h) hz hv'

-- Coverage of the target set by probes is a substantive input.
-- 200
theorem uniform_conditional {ι : Type*} (S : Set ℝ) (C : ι → ℝ → ℝ)
    (R : ι → ℕ → ℝ → ℝ) (budget : ι → ℝ) (e g a u v : ℕ → ℝ)
    (cover : ∀ z ∈ S, ∃ i, Visible (C i) z)
    (lim : ∀ i, LimitProbe (R i) (C i))
    (hb : ∀ i, 0 ≤ budget i)
    (hd : ∀ i n, Decays (R i n) (budget i) (g n))
    (hp : ∀ k, g k-e k < a k)
    (hdet : ∀ k, (u k)^2 ≤ (a k-(g k-e k))*(v k-(g k-e k)))
    (trial : ∀ k, ∃ r s, r^2+s^2 = 1 ∧ Q (a k) (u k) (v k) r s ≤ g (k+1))
    (he : ∀ k, cost e k ≤ A) (h0 : A < g 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ S, δ ≤ z := by
  have hs := step_from_blocks e g a u v (fun k => (pivot_test _ _ _ _ (hp k)).mpr (hdet k)) trial
  refine ⟨g 0-A, sub_pos.mpr h0, ?_⟩
  intro z hz
  obtain ⟨i,hi⟩ := cover z hz
  exact loss_to_edge (C i) (R i) A (budget i) z e g (lim i) (hb i) (hd i) hs he hi

end Probes

-- One dependency query per theorem in declaration order.
#print axioms bracket_alternates
#print axioms bracket_skew
#print axioms bracket_add
#print axioms bracket_homogeneous
#print axioms jacobi
#print axioms adjoint_derivation
#print axioms triple_product
#print axioms shear_bracket
#print axioms size_nonneg
#print axioms size_definite
#print axioms size_scale
#print axioms inner_polarization
#print axioms ad_skew
#print axioms tri_cycle
#print axioms tri_swap
#print axioms normal_to_plane
#print axioms lagrange
#print axioms mixed_gram
#print axioms bracket_bound
#print axioms commuting_iff
#print axioms volume_bound
#print axioms magnetic_nonneg
#print axioms flat_iff
#print axioms mag_scale
#print axioms equal_sizes_distinct_magnetism
#print axioms diagonal_field
#print axioms pair_squares
#print axioms potential_nonneg
#print axioms cyclic
#print axioms radial_scaling
#print axioms quartic_split
#print axioms axis_valley
#print axioms pair_lower
#print axioms valley_iff
#print axioms nonzero_pair
#print axioms axis_obstruction
#print axioms radial_identity
#print axioms anisotropy
#print axioms radial_ceiling
#print axioms isotropic_sharp
#print axioms step_energy
#print axioms centered_work
#print axioms bend_exact
#print axioms bend_nonnegative
#print axioms bend_additive
#print axioms bend_trace
#print axioms recover_axis
#print axioms outward_step
#print axioms bend_detects
#print axioms flat_but_stiff
#print axioms exchange
#print axioms opposite_sign
#print axioms read_coupling
#print axioms mix_shift
#print axioms mix_complete
#print axioms mix_witness
#print axioms det_translate
#print axioms lower_left
#print axioms lower_right
#print axioms lower_exchange
#print axioms lower_weaken
#print axioms lower_shift
#print axioms positive_pivot
#print axioms pivot_test
#print axioms negative_direction
#print axioms null_direction
#print axioms symmetric_modes
#print axioms symmetric_floor
#print axioms absolute_floor
#print axioms saturated_mixing
#print axioms strict_mixing
#print axioms channel_penalty
#print axioms reserve_floor
#print axioms two_site_example
#print axioms same_diagonal_opposite_gap
#print axioms obs_join
#print axioms obs_add
#print axioms obs_scale
#print axioms obs_shift
#print axioms obs_mono
#print axioms obs_nonneg
#print axioms atom_le_obs
#print axioms obs_zero
#print axioms moment_zero
#print axioms moment_two
#print axioms moment_join
#print axioms mean_shift
#print axioms centered_second
#print axioms moment_constraint
#print axioms variance_rigid
#print axioms above_join
#print axioms above_weaken
#print axioms above_shift
#print axioms edge_unique
#print axioms edge_maximal
#print axioms edge_join
#print axioms edge_shift
#print axioms floor_first
#print axioms same_mean_different_edge
#print axioms variance_separates
#print axioms even_step
#print axioms odd_step
#print axioms path_bounds
#print axioms odd_edge
#print axioms path_length
#print axioms diff_base
#print axioms diff_step
#print axioms diff_add
#print axioms diff_scale
#print axioms diff_const
#print axioms diff_translate
#print axioms diff_product
#print axioms power_rec
#print axioms power_vanish
#print axioms first_power
#print axioms moment_agreement
#print axioms moment_separates
#print axioms shifted_agreement
#print axioms finite_ambiguity
#print axioms no_reconstruction
#print axioms edge_error
#print axioms even_positive
#print axioms odd_uniform
#print axioms even_nonuniform
#print axioms opposite_families
#print axioms heat_pos
#print axioms heat_initial
#print axioms heat_comp
#print axioms heat_translate
#print axioms heat_order
#print axioms heat_bound
#print axioms heat_at_most_one
#print axioms corr_initial
#print axioms corr_join
#print axioms corr_nonneg
#print axioms corr_lower
#print axioms corr_positive
#print axioms corr_shift
#print axioms corr_decay
#print axioms corr_upper
#print axioms corr_sandwich
#print axioms corr_antitone
#print axioms heat_ratio
#print axioms diff_exponential
#print axioms heat_separates
#print axioms one_step_loss
#print axioms heat_resolution
#print axioms decay_implies_edge
#print axioms decay_iff
#print axioms matched_but_detectable
#print axioms cost_next
#print axioms cost_add
#print axioms cost_scale
#print axioms cost_mono
#print axioms cost_nonneg
#print axioms accumulated
#print axioms paid_floor
#print axioms survives
#print axioms uniform_weaken
#print axioms uniform_rescale
#print axioms uniform_min
#print axioms uniform_failure
#print axioms steps_relax
#print axioms steps_combine
#print axioms telescope
#print axioms reserve_cost
#print axioms reserve_survives
#print axioms geometric_bill
#print axioms geometric_survival
#print axioms shrink_positive
#print axioms shrink_fails
#print axioms critical_loss
#print axioms strict_budget_needed
#print axioms step_from_blocks
#print axioms schur_survival
#print axioms pure_decay
#print axioms pure_visible
#print axioms visible_positive
#print axioms decay_initial
#print axioms visible_budget
#print axioms weaker_exponent
#print axioms larger_budget
#print axioms add_decay
#print axioms scale_decay
#print axioms add_visible
#print axioms scale_visible
#print axioms product_decay
#print axioms product_visible
#print axioms separation_time
#print axioms visible_floor
#print axioms invisible_below
#print axioms pure_iff
#print axioms count_visible
#print axioms count_decay
#print axioms pass_decay
#print axioms pass_visibility
#print axioms refining_decay
#print axioms loss_to_edge
#print axioms gapless_limit_obstruction
#print axioms uniform_conditional

end YM001
end
