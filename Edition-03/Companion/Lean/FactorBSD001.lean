import Mathlib

/-!
FACTOR-BSD-001 · Local arithmetic and rational points
research draft. Lean elaboration and independent replay pending.

For C = (A,B), study y² = x³ + A x + B. Abundant means infinitely many
distinct rational x-coordinates. The Lean target is a statement about this
set. Its rank interpretation uses the Mordell-Weil theorem externally.

Part I gives an elementary doubling certificate. Part II studies the
quartic construction. Part III supplies a second family with a finite
base via Fermat's Last Theorem for cubes. Part IV compares residue data.
The proof uses no BSD hypothesis, analytic rank, or unproved rank oracle.
-/

noncomputable section
namespace FactorBSD001

structure Model where
  A : ℤ
  B : ℤ

def On (C : Model) (x y : ℚ) : Prop :=
  y^2 = x^3 + (C.A : ℚ) * x + (C.B : ℚ)

def xs (C : Model) : Set ℚ := {x | ∃ y, On C x y}
def Abundant (C : Model) : Prop := (xs C).Infinite
def disc (C : Model) : ℤ := -16 * (4 * C.A^3 + 27 * C.B^2)

def curve (C : Model) : WeierstrassCurve.Affine ℚ :=
  ⟨0, 0, 0, (C.A : ℚ), (C.B : ℚ)⟩

theorem affine_equation (C : Model) (x y : ℚ) :
    (curve C).Equation x y ↔ On C x y := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [curve, On]

theorem discriminant_eq (C : Model) :
    (curve C).Δ = (disc C : ℚ) := by
  simp only [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, disc]
  push_cast
  ring

/- I. Repeated doubling. No claim about a singular cubic is needed
   for the rank interpretation. The formulas work whenever y is nonzero. -/

def slope (C : Model) (x y : ℚ) : ℚ := (3*x^2 + C.A) / (2*y)
def doubleX (C : Model) (x y : ℚ) : ℚ := slope C x y ^ 2 - 2*x
def doubleY (C : Model) (x y : ℚ) : ℚ := slope C x y * (x - doubleX C x y) - y

theorem tangent_eq (C : Model) (x y : ℚ) (hy : y ≠ 0) :
    slope C x y * (2*y) = 3*x^2 + C.A := by
  unfold slope
  exact div_mul_cancel₀ _ (mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) hy)

theorem tangent_intersection (C : Model) (x y s z : ℚ) (h : On C x y)
    (ht : s * (2*y) = 3*x^2 + C.A) (hz : z = s^2 - 2*x) :
    On C z (s * (x-z) - y) := by
  unfold On at h ⊢
  linear_combination h + (z-x) * ht - (z-x)^2 * hz

theorem double_on (C : Model) (x y : ℚ) (h : On C x y) (hy : y ≠ 0) :
    On C (doubleX C x y) (doubleY C x y) :=
  tangent_intersection C x y (slope C x y) (doubleX C x y) h (tangent_eq C x y hy) rfl

theorem double_identity (C : Model) (x y : ℚ) (h : On C x y) (hy : y ≠ 0) :
    doubleX C x y * (4*y^2) = (x^2 - (C.A : ℚ))^2 - 8*(C.B : ℚ)*x := by
  unfold On at h
  calc
    _ = (slope C x y * (2*y))^2 - 8*x*y^2 := by unfold doubleX; ring
    _ = _ := by rw [tangent_eq C x y hy, h]; ring

def top (C : Model) (a b : ℤ) : ℤ := (a^2 - C.A*b^2)^2 - 8*C.B*a*b^3
def core (C : Model) (a b : ℤ) : ℤ := a^3 + C.A*a*b^2 + C.B*b^3

theorem top_odd (C : Model) (a b : ℤ) (ha : Odd a) (hb : Even b) : Odd (top C a b) := by
  have h2 : Even (b^2) := hb.pow_of_ne_zero (by decide)
  have h3 : Even (b^3) := hb.pow_of_ne_zero (by decide)
  have u : Odd (a^2 - C.A*b^2) := ha.pow.sub_even (h2.mul_left _)
  exact u.pow.sub_even (h3.mul_left _)

theorem core_odd (C : Model) (a b : ℤ) (ha : Odd a) (hb : Even b) : Odd (core C a b) := by
  have h2 : Even (b^2) := hb.pow_of_ne_zero (by decide)
  have h3 : Even (b^3) := hb.pow_of_ne_zero (by decide)
  have u : Odd (a^3 + C.A*a*b^2) := ha.pow.add_even (h2.mul_left _)
  exact u.add_even (h3.mul_left _)

theorem core_value (C : Model) (x y : ℚ) (a b : ℤ) (h : On C x y)
    (hx : x * (b : ℚ) = a) : (core C a b : ℚ) = y^2 * (b : ℚ)^3 := by
  unfold core
  push_cast
  unfold On at h
  rw [← hx, h]
  ring

theorem layer_y_ne (C : Model) (x y : ℚ) (a b : ℤ) (h : On C x y)
    (hx : x * (b : ℚ) = a) (ha : Odd a) (hb : Even b) : y ≠ 0 := by
  intro hz
  have v := core_value C x y a b h hx
  rw [hz] at v
  have e : (core C a b : ℚ) = 0 := by simpa using v
  have e' : core C a b = 0 := by exact_mod_cast e
  obtain ⟨t, ht⟩ := core_odd C a b ha hb
  omega

theorem scaled_double (C : Model) (x y : ℚ) (a b : ℤ) (h : On C x y)
    (hx : x * (b : ℚ) = a) (hy : y ≠ 0) :
    doubleX C x y * ((4*b*core C a b : ℤ) : ℚ) = (top C a b : ℚ) := by
  push_cast
  rw [core_value C x y a b h hx]
  calc
    _ = (doubleX C x y * (4*y^2)) * (b : ℚ)^4 := by ring
    _ = _ := by
      rw [double_identity C x y h hy]
      unfold top
      push_cast
      rw [← hx]
      ring

/- The fixed, nonzero even d is never divided out of a rational number.
   Every step multiplies its denominator by four and an odd factor. -/

def Layer (d : ℤ) (j : ℕ) (x : ℚ) : Prop :=
  ∃ a b : ℤ, Odd a ∧ Odd b ∧ x * ((d * 4^j * b : ℤ) : ℚ) = a

theorem layer_start (d a : ℤ) (x : ℚ) (ho : Odd a) (hx : x * (d : ℚ) = a) :
    Layer d 0 x := by
  exact ⟨a,1,ho,odd_one,by simpa using hx⟩

theorem layer_step (C : Model) (d : ℤ) (hd : Even d) (j : ℕ) (x y : ℚ)
    (h : On C x y) (hL : Layer d j x) :
    On C (doubleX C x y) (doubleY C x y) ∧ Layer d (j+1) (doubleX C x y) := by
  obtain ⟨a,b,ha,hb,hx⟩ := hL
  let q := d * 4^j * b
  have hq : Even q := (hd.mul_right _).mul_right _
  have hy := layer_y_ne C x y a q h hx ha hq
  refine ⟨double_on C x y h hy, top C a q, b * core C a q, top_odd C a q ha hq,
    hb.mul (core_odd C a q ha hq), ?_⟩
  have e : d * 4^(j+1) * (b * core C a q) = 4*q*core C a q := by
    rw [pow_succ]
    unfold q
    ring
  rw [e]
  exact scaled_double C x y a q h hx hy

theorem every_layer (C : Model) (d : ℤ) (hd : Even d) (x y : ℚ)
    (h : On C x y) (h0 : Layer d 0 x) (j : ℕ) :
    ∃ z ∈ xs C, Layer d j z := by
  induction j with
  | zero => exact ⟨x,⟨y,h⟩,h0⟩
  | succ j ih =>
    obtain ⟨u,⟨v,hv⟩,hu⟩ := ih
    obtain ⟨h1,h2⟩ := layer_step C d hd j u v hv hu
    exact ⟨doubleX C u v, ⟨doubleY C u v,h1⟩,h2⟩

theorem layers_disjoint (d : ℤ) (hd : d ≠ 0) (x : ℚ) (i j : ℕ) (lt : i < j)
    (hi : Layer d i x) (hj : Layer d j x) : False := by
  obtain ⟨a,b,_,hb,hx⟩ := hi
  obtain ⟨c,e,hc,_,hy⟩ := hj
  have cross : a * (d * 4^j * e) = c * (d * 4^i * b) := by
    have hq : ((a * (d * 4^j * e) : ℤ) : ℚ) = ((c * (d * 4^i * b) : ℤ) : ℚ) := by
      push_cast at hx hy ⊢
      rw [← hx, ← hy]
      ring
    exact_mod_cast hq
  let k := j-i-1
  have jk : j = i + (k+1) := by unfold k; omega
  have eq : (d * 4^i) * (a * 4^(k+1) * e) = (d * 4^i) * (c*b) := by
    rw [jk, pow_add] at cross
    linear_combination cross
  have ne : d * 4^i ≠ 0 := mul_ne_zero hd (pow_ne_zero _ (by norm_num))
  have eq' := mul_left_cancel₀ ne eq
  have ev : Even (a * 4^(k+1) * e) := by
    have hf : Even (4 : ℤ) := ⟨2, by norm_num⟩
    exact ((hf.pow_of_ne_zero (Nat.succ_ne_zero k)).mul_left a).mul_right e
  obtain ⟨s,hs⟩ := ev
  obtain ⟨t,ht⟩ := hc.mul hb
  omega

theorem infinite_from_seed (C : Model) (x y : ℚ) (h : On C x y)
    (d a : ℤ) (hd : Even d) (hn : d ≠ 0) (ha : Odd a) (hx : x * (d : ℚ) = a) :
    Abundant C := by
  have w := every_layer C d hd x y h (layer_start d a x ha hx)
  let f (j : ℕ) : ℚ := Classical.choose (w j)
  have wf (j : ℕ) : f j ∈ xs C ∧ Layer d j (f j) := Classical.choose_spec (w j)
  have hl (j : ℕ) : Layer d j (f j) := (wf j).2
  have inj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i j with hlt | he | hgt
    · exact False.elim (layers_disjoint d hn (f j) i j hlt (e ▸ hl i) (hl j))
    · exact he
    · exact False.elim (layers_disjoint d hn (f i) j i hgt (e.symm ▸ hl j) (hl i))
  unfold Abundant
  apply (Set.infinite_range_of_injective inj).mono
  rintro z ⟨j,rfl⟩
  exact (wf j).1

/- II. Congruent-number curves. The obstruction at n = 1 requires
   Fermat's right-triangle theorem. That step is external in this family. -/

def congruentCurve (n : ℤ) : Model := ⟨-(n^2), 0⟩
def quartic (k : ℤ) : ℤ := k^4 - 1
def qx (k : ℤ) : ℚ := (k : ℚ)^2 * quartic k
def qy (k : ℤ) : ℚ := (k : ℚ) * (quartic k : ℚ)^2

theorem congruent_disc (n : ℤ) : disc (congruentCurve n) = 64 * n^6 := by
  simp only [disc, congruentCurve]
  ring

theorem quartic_pos (k : ℤ) (hk : 2 ≤ k) : 0 < quartic k := by
  have h2 : 4 ≤ k^2 := by nlinarith [sq_nonneg (k-2)]
  unfold quartic
  nlinarith [sq_nonneg (k^2 - 4)]

theorem quartic_triangle (k : ℚ) (hk : k ≠ 0) :
    ((k^4-1)/k)^2 + (2*k)^2 = ((k^4+1)/k)^2 ∧
    ((k^4-1)/k) * (2*k) / 2 = k^4-1 := by
  constructor <;> field_simp <;> ring

theorem quartic_point (k : ℤ) :
    On (congruentCurve (quartic k)) (qx k) (qy k) := by
  simp only [On, congruentCurve, qx, qy, quartic]
  push_cast
  ring

theorem quartic_double (k : ℤ) (hk : 2 ≤ k) :
    doubleX (congruentCurve (quartic k)) (qx k) (qy k) * ((4*k^2 : ℤ) : ℚ) =
      (((k^4+1)^2 : ℤ) : ℚ) := by
  have hp := quartic_pos k hk
  have kp : 0 < k := by omega
  have pn : (0 : ℚ) < quartic k := by exact_mod_cast hp
  have hy : qy k ≠ 0 := by unfold qy; positivity
  have iden := double_identity _ _ _ (quartic_point k) hy
  apply mul_right_cancel₀ (pow_ne_zero 4 pn.ne')
  rw [mul_assoc]
  have e : ((4*k^2 : ℤ) : ℚ) * (quartic k : ℚ)^4 = 4 * qy k ^ 2 := by
    unfold qy
    push_cast
    ring
  rw [e, iden]
  simp only [congruentCurve, qx]
  push_cast
  ring

theorem quartic_infinite (k : ℤ) (hk : 2 ≤ k) (he : Even k) :
    Abundant (congruentCurve (quartic k)) := by
  have kp : 0 < k := by omega
  have pn : (0 : ℚ) < quartic k := by exact_mod_cast quartic_pos k hk
  have hy : qy k ≠ 0 := by unfold qy; positivity
  have ho : Odd (k^4 + 1) := (he.pow_of_ne_zero (by decide : (4 : ℕ) ≠ 0)).add_one
  exact infinite_from_seed _ _ _ (double_on _ _ _ (quartic_point k) hy)
    (4*k^2) ((k^4+1)^2) ((show Even (4 : ℤ) from ⟨2,by norm_num⟩).mul_right _)
    (by positivity) ho.pow (quartic_double k hk)

theorem quartic_regular (k : ℤ) (hk : 2 ≤ k) :
    disc (congruentCurve (quartic k)) ≠ 0 := by
  rw [congruent_disc]
  have h := quartic_pos k hk
  positivity

/- III. The cubic companion. E(n) is y² = x³ - 432 n².
   An affine point on E(1) gives a rational solution of a³ + b³ = 1.
   Fermat's exponent-three theorem forces one summand to vanish. -/

def cubeCurve (n : ℤ) : Model := ⟨0, -432 * n^2⟩
def cubic (k : ℤ) : ℤ := k^3 + 1
def factorQ (k : ℤ) : ℤ := k^2 - k + 1
def cx (k : ℤ) : ℚ := 12 * (factorQ k : ℚ)
def cy (k : ℤ) : ℚ := 36 * ((k : ℚ)-1) * factorQ k

theorem cube_disc (n : ℤ) :
    disc (cubeCurve n) = -(2^12 * 3^9) * n^4 := by
  simp only [disc, cubeCurve]
  ring

theorem cube_regular (n : ℤ) (hn : n ≠ 0) : disc (cubeCurve n) ≠ 0 := by
  rw [cube_disc]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn)

theorem cube_equation (n : ℤ) (x y : ℚ) :
    On (cubeCurve n) x y ↔ y^2 = x^3 - 432 * (n : ℚ)^2 := by
  simp only [On, cubeCurve, Int.cast_zero, zero_mul, add_zero]
  push_cast
  simp [sub_eq_add_neg, neg_mul]

theorem base_cube_sum (x y : ℚ) (h : On (cubeCurve 1) x y) :
    (36+y)^3 + (36-y)^3 = (6*x)^3 := by
  have a := (cube_equation 1 x y).mp h
  norm_num at a
  linear_combination 216 * a

theorem base_x_ne (x y : ℚ) (h : On (cubeCurve 1) x y) : x ≠ 0 := by
  intro hx
  have a := (cube_equation 1 x y).mp h
  rw [hx] at a
  norm_num at a
  nlinarith [sq_nonneg y]

theorem base_y_cases (x y : ℚ) (h : On (cubeCurve 1) x y) :
    y = -36 ∨ y = 36 := by
  have flt : FermatLastTheoremWith ℚ 3 :=
    fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree
  by_cases l : 36+y = 0
  · exact Or.inl (by linarith only [l])
  by_cases r : 36-y = 0
  · exact Or.inr (by linarith only [r])
  exact False.elim (flt (36+y) (36-y) (6*x) l r
    (mul_ne_zero (by norm_num) (base_x_ne x y h)) (base_cube_sum x y h))

theorem base_x_only (x y : ℚ) (h : On (cubeCurve 1) x y) : x = 12 := by
  have a := (cube_equation 1 x y).mp h
  have v : x^3 = 1728 := by
    rcases base_y_cases x y h with e | e <;> rw [e] at a <;> norm_num at a <;> linarith
  have p : 0 < x^2 + 12*x + 144 := by nlinarith [sq_nonneg (x+6)]
  have q : (x-12) * (x^2 + 12*x + 144) = 0 := by linear_combination v
  exact sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_right p.ne')

theorem base_x_set : xs (cubeCurve 1) = {12} := by
  ext x
  constructor
  · rintro ⟨y,h⟩
    exact Set.mem_singleton_iff.mpr (base_x_only x y h)
  · intro h
    have e : x = 12 := Set.mem_singleton_iff.mp h
    subst x
    exact ⟨36, (cube_equation 1 12 36).mpr (by norm_num)⟩

theorem base_finite : ¬ Abundant (cubeCurve 1) := by
  unfold Abundant
  rw [base_x_set]
  exact fun h => h (Set.finite_singleton _)

theorem factor_pos (k : ℤ) : 0 < factorQ k := by
  unfold factorQ
  nlinarith [sq_nonneg (2*k-1)]

theorem cubic_point (k : ℤ) :
    On (cubeCurve (cubic k)) (cx k) (cy k) := by
  rw [cube_equation]
  unfold cx cy cubic factorQ
  push_cast
  ring

theorem cubic_y_ne (k : ℤ) (hk : 1 < k) : cy k ≠ 0 := by
  have hp : (1 : ℚ) < k := by exact_mod_cast hk
  have hd : (0 : ℚ) < factorQ k := by exact_mod_cast factor_pos k
  unfold cy
  exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hp.ne')) hd.ne'

theorem cubic_slope (k h : ℤ) (hk : 1 < k) (e : k = 4*h+1) :
    slope (cubeCurve (cubic k)) (cx k) (cy k) * (2 * (h : ℚ)) = 3 * (factorQ k : ℚ) := by
  have td := tangent_eq (cubeCurve (cubic k)) (cx k) (cy k) (cubic_y_ne k hk)
  have hd : (0 : ℚ) < factorQ k := by exact_mod_cast factor_pos k
  have eq : (k : ℚ) = 4 * (h : ℚ) + 1 := by exact_mod_cast e
  apply mul_right_cancel₀ (show (144 : ℚ) * (factorQ k : ℚ) ≠ 0 by positivity)
  rw [mul_assoc]
  have v : 2 * (h : ℚ) * (144 * (factorQ k : ℚ)) = 2 * cy k := by
    unfold cy
    rw [eq]
    ring
  rw [v, td]
  simp only [cubeCurve, cx, Int.cast_zero]
  ring

theorem cubic_double (k h : ℤ) (hk : 1 < k) (e : k = 4*h+1) :
    doubleX (cubeCurve (cubic k)) (cx k) (cy k) * ((4*h^2 : ℤ) : ℚ) =
      (((3*factorQ k)^2 - 96*factorQ k*h^2 : ℤ) : ℚ) := by
  have td := cubic_slope k h hk e
  push_cast
  unfold doubleX
  calc
    _ = (slope (cubeCurve (cubic k)) (cx k) (cy k) * (2 * (h : ℚ)))^2 -
        8 * cx k * (h : ℚ)^2 := by ring
    _ = _ := by rw [td]; unfold cx; ring

theorem cubic_infinite (k h : ℤ) (hk : 1 < k) (e : k = 4*h+1) :
    Abundant (cubeCurve (cubic k)) := by
  have hp : 0 < h := by omega
  have hd : Odd (factorQ k) := by
    refine ⟨8*h^2 + 2*h, ?_⟩
    unfold factorQ
    rw [e]
    ring
  have ht : Odd (3*factorQ k) := (show Odd (3 : ℤ) from ⟨1,by norm_num⟩).mul hd
  have hv : Even (96*factorQ k*h^2) :=
    ((show Even (96 : ℤ) from ⟨48,by norm_num⟩).mul_right _).mul_right _
  exact infinite_from_seed _ _ _ (double_on _ _ _ (cubic_point k) (cubic_y_ne k hk))
    (4*h^2) ((3*factorQ k)^2 - 96*factorQ k*h^2)
    ((show Even (4 : ℤ) from ⟨2,by norm_num⟩).mul_right _) (by positivity)
    (ht.pow.sub_even hv) (cubic_double k h hk e)

/- IV. Local observations. The prime panel is arbitrary and may be empty.
   A coefficient pair fixes the whole affine equation modulo p. For a
   good prime the point at infinity contributes one to the count. -/

def coeff (C : Model) (p : ℕ) : ZMod p × ZMod p :=
  ((C.A : ZMod p), (C.B : ZMod p))

def localSet (p : ℕ) (q : ZMod p × ZMod p) : Set (ZMod p × ZMod p) :=
  {z | z.2^2 = z.1^3 + q.1*z.1 + q.2}

def observed (S : Finset ℕ) (C : Model) : {p // p ∈ S} → ℕ :=
  fun p => (localSet p.val (coeff C p.val)).ncard + 1

def Matches (S : Finset ℕ) (C D : Model) : Prop :=
  ∀ p ∈ S, coeff C p = coeff D p

def Good (S : Finset ℕ) (C : Model) : Prop :=
  disc C ≠ 0 ∧ ∀ p ∈ S, (disc C : ZMod p) ≠ 0

theorem local_counts_equal (S : Finset ℕ) (C D : Model) (h : Matches S C D) :
    observed S C = observed S D := by
  funext p
  unfold observed
  rw [h p.val p.property]

theorem odd_cover (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p ∧ 2 < p) :
    ∃ m : ℤ, 1 < m ∧ Odd m ∧ ∀ p ∈ S, (m : ZMod p) = 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨3, by norm_num, ⟨1, by norm_num⟩, by simp⟩
  | @insert p S _ ih =>
    have h := hp p (Finset.mem_insert_self p S)
    obtain ⟨m,hm,ho,hs⟩ := ih (fun q hq => hp q (Finset.mem_insert_of_mem hq))
    have hpi : (2 : ℤ) < p := by exact_mod_cast h.2
    have op : Odd (p : ℤ) := by
      obtain ⟨a,ha⟩ := h.1.odd_of_ne_two (by omega)
      exact ⟨(a : ℤ), by exact_mod_cast ha⟩
    refine ⟨(p : ℤ)*m, ?_, op.mul ho, ?_⟩
    · nlinarith [mul_pos (sub_pos.mpr hpi) (sub_pos.mpr hm)]
    · intro q hq
      rcases Finset.mem_insert.mp hq with eq | inside
      · subst q
        rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
      · rw [Int.cast_mul, hs q inside, mul_zero]

theorem quartic_reduction (k : ℤ) (p : ℕ) (h : (k : ZMod p) = 0) :
    coeff (congruentCurve (quartic k)) p = coeff (congruentCurve 1) p := by
  simp only [coeff, congruentCurve, quartic]
  push_cast
  rw [h]
  norm_num

theorem quartic_panel (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p ∧ 2 < p) :
    ∃ n : ℤ, 1 < n ∧ disc (congruentCurve n) ≠ 0 ∧ Abundant (congruentCurve n) ∧
      Matches S (congruentCurve n) (congruentCurve 1) := by
  obtain ⟨m,hm,_,hs⟩ := odd_cover S hp
  have hk : 2 ≤ 2*m := by omega
  refine ⟨quartic (2*m), ?_, quartic_regular _ hk, quartic_infinite _ hk ⟨m,by ring⟩, ?_⟩
  · have h2 : 4 ≤ (2*m)^2 := by nlinarith [sq_nonneg (2*m-2)]
    unfold quartic
    nlinarith [sq_nonneg ((2*m)^2-4)]
  · intro p h
    apply quartic_reduction
    rw [Int.cast_mul, hs p h, mul_zero]

theorem cube_reduction (k : ℤ) (p : ℕ) (h : (k : ZMod p) = 0) :
    coeff (cubeCurve (cubic k)) p = coeff (cubeCurve 1) p := by
  simp only [coeff, cubeCurve, cubic]
  push_cast
  rw [h]
  norm_num

theorem cube_base_good (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p ∧ 3 < p) :
    Good S (cubeCurve 1) := by
  refine ⟨cube_regular 1 one_ne_zero, ?_⟩
  intro p h
  have prime := (hp p h).1
  have big := (hp p h).2
  letI : Fact (Nat.Prime p) := ⟨prime⟩
  have t2 : ((2 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have t3 : ((3 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) big
  have u : (2 : ZMod p) ≠ 0 := by simpa only [Nat.cast_ofNat] using t2
  have v : (3 : ZMod p) ≠ 0 := by simpa only [Nat.cast_ofNat] using t3
  simp only [cube_disc, one_pow, mul_one]
  push_cast
  exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ u) (pow_ne_zero _ v))

theorem transfer_good (S : Finset ℕ) (C D : Model) (h : Matches S C D)
    (hc : disc C ≠ 0) (hd : Good S D) : Good S C := by
  refine ⟨hc, ?_⟩
  intro p hp
  have ea : (C.A : ZMod p) = (D.A : ZMod p) := congrArg Prod.fst (h p hp)
  have eb : (C.B : ZMod p) = (D.B : ZMod p) := congrArg Prod.snd (h p hp)
  have de : (disc C : ZMod p) = (disc D : ZMod p) := by
    unfold disc
    push_cast
    rw [ea,eb]
  rw [de]
  exact hd.2 p hp

theorem cubic_panel (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p ∧ 3 < p) :
    ∃ n : ℤ, 1 < n ∧ Good S (cubeCurve n) ∧ Abundant (cubeCurve n) ∧
      Matches S (cubeCurve n) (cubeCurve 1) := by
  obtain ⟨m,hm,ho,hs⟩ := odd_cover S (fun p h => ⟨(hp p h).1, by have := (hp p h).2; omega⟩)
  have hk : 1 < m^2 := by nlinarith [sq_nonneg (m-1)]
  have hn : 1 < cubic (m^2) := by
    unfold cubic
    have pos : 0 < (m^2)^3 := pow_pos (by omega) _
    omega
  have same : Matches S (cubeCurve (cubic (m^2))) (cubeCurve 1) := by
    intro p h
    apply cube_reduction
    rw [Int.cast_pow, hs p h, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  obtain ⟨s,he⟩ := ho
  have e : m^2 = 4*(s^2+s)+1 := by rw [he]; ring
  exact ⟨_, hn, transfer_good S _ _ same (cube_regular _ (by omega)) (cube_base_good S hp),
    cubic_infinite _ _ hk e, same⟩

theorem no_count_decoder (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p ∧ 3 < p) :
    ¬ ∃ decideFrom : ({p // p ∈ S} → ℕ) → Prop,
      ∀ C, Good S C → (decideFrom (observed S C) ↔ Abundant C) := by
  rintro ⟨f,correct⟩
  obtain ⟨n,_,good,many,same⟩ := cubic_panel S hp
  have yes := (correct (cubeCurve n) good).mpr many
  rw [local_counts_equal S _ _ same] at yes
  exact base_finite ((correct _ (cube_base_good S hp)).mp yes)

theorem no_finite_stop (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p ∧ 3 < p)
    (verdict : Model → Prop)
    (stable : ∀ C, Good S C → Matches S C (cubeCurve 1) →
      (verdict C ↔ verdict (cubeCurve 1))) :
    ¬ ∀ C, Good S C → (verdict C ↔ Abundant C) := by
  intro correct
  obtain ⟨n,_,good,many,same⟩ := cubic_panel S hp
  have yes := (stable _ good same).mp ((correct _ good).mpr many)
  exact base_finite ((correct _ (cube_base_good S hp)).mp yes)

/- A fresh coefficient observation can separate a known pair. This
   does not assert that point counts differ at the same prime. -/

theorem avoiding_prime (a : ℤ) (ha : a ≠ 0) :
    ∃ p : ℕ, Nat.Prime p ∧ 3 < p ∧ (a : ZMod p) ≠ 0 := by
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (a.natAbs + 4)
  refine ⟨p, pr, by omega, ?_⟩
  intro h
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h
  have e : a.natAbs = p * k.natAbs := by simp [hk, Int.natAbs_mul]
  have dv : p ∣ a.natAbs := ⟨k.natAbs,e⟩
  have pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  have bound := Nat.le_of_dvd pos dv
  omega

theorem fresh_coefficient (S : Finset ℕ) (C D : Model) (same : Matches S C D)
    (hc : disc C ≠ 0) (hd : disc D ≠ 0) (diff : C.B ≠ D.B) :
    ∃ p : ℕ, Nat.Prime p ∧ 3 < p ∧ p ∉ S ∧
      (disc C : ZMod p) ≠ 0 ∧ (disc D : ZMod p) ≠ 0 ∧ coeff C p ≠ coeff D p := by
  obtain ⟨p,pr,big,nz⟩ := avoiding_prime (disc C * disc D * (C.B - D.B))
    (mul_ne_zero (mul_ne_zero hc hd) (sub_ne_zero.mpr diff))
  rw [Int.cast_mul, Int.cast_mul, Int.cast_sub] at nz
  have a : (disc C : ZMod p) ≠ 0 := by intro e; apply nz; rw [e, zero_mul, zero_mul]
  have b : (disc D : ZMod p) ≠ 0 := by intro e; apply nz; rw [e, mul_zero, zero_mul]
  have d : coeff C p ≠ coeff D p := by
    intro eq
    have v : (C.B : ZMod p) = (D.B : ZMod p) := congrArg Prod.snd eq
    apply nz
    rw [v, sub_self, mul_zero]
  exact ⟨p, pr, big, fun h => d (same p h), a, b, d⟩

end FactorBSD001
end

#print axioms FactorBSD001.affine_equation
#print axioms FactorBSD001.discriminant_eq
#print axioms FactorBSD001.tangent_eq
#print axioms FactorBSD001.tangent_intersection
#print axioms FactorBSD001.double_on
#print axioms FactorBSD001.double_identity
#print axioms FactorBSD001.top_odd
#print axioms FactorBSD001.core_odd
#print axioms FactorBSD001.core_value
#print axioms FactorBSD001.layer_y_ne
#print axioms FactorBSD001.scaled_double
#print axioms FactorBSD001.layer_start
#print axioms FactorBSD001.layer_step
#print axioms FactorBSD001.every_layer
#print axioms FactorBSD001.layers_disjoint
#print axioms FactorBSD001.infinite_from_seed
#print axioms FactorBSD001.congruent_disc
#print axioms FactorBSD001.quartic_pos
#print axioms FactorBSD001.quartic_triangle
#print axioms FactorBSD001.quartic_point
#print axioms FactorBSD001.quartic_double
#print axioms FactorBSD001.quartic_infinite
#print axioms FactorBSD001.quartic_regular
#print axioms FactorBSD001.cube_disc
#print axioms FactorBSD001.cube_regular
#print axioms FactorBSD001.cube_equation
#print axioms FactorBSD001.base_cube_sum
#print axioms FactorBSD001.base_x_ne
#print axioms FactorBSD001.base_y_cases
#print axioms FactorBSD001.base_x_only
#print axioms FactorBSD001.base_x_set
#print axioms FactorBSD001.base_finite
#print axioms FactorBSD001.factor_pos
#print axioms FactorBSD001.cubic_point
#print axioms FactorBSD001.cubic_y_ne
#print axioms FactorBSD001.cubic_slope
#print axioms FactorBSD001.cubic_double
#print axioms FactorBSD001.cubic_infinite
#print axioms FactorBSD001.local_counts_equal
#print axioms FactorBSD001.odd_cover
#print axioms FactorBSD001.quartic_reduction
#print axioms FactorBSD001.quartic_panel
#print axioms FactorBSD001.cube_reduction
#print axioms FactorBSD001.cube_base_good
#print axioms FactorBSD001.transfer_good
#print axioms FactorBSD001.cubic_panel
#print axioms FactorBSD001.no_count_decoder
#print axioms FactorBSD001.no_finite_stop
#print axioms FactorBSD001.avoiding_prime
#print axioms FactorBSD001.fresh_coefficient
