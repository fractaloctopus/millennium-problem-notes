import Mathlib

/-!
# Rational Hodge reductions and a signed-trace obstruction
This file proves an arithmetic obstruction and rational linear algebra.
It does not construct cycles or assume the general Hodge conjecture.
A submodule H is a supplied space of candidate classes. A is a supplied
rational cycle span. Theorems about maps specify their own hypotheses.
-/
namespace Hodge001

-- A. Signed double-point counts, then the rational span problem.
section Traces
variable {m p r q s : ℕ} {z : ℤ}

def net (z : ℤ) (p r : ℕ) : ℤ := z + p - r
def clears (m p r : ℕ) := net (-(m : ℤ)) p r = 0

-- 001
theorem net_join (w : ℤ) : net (net w p r) q s = net w (p + q) (r + s) := by
  unfold net
  omega

-- 002
theorem same_effect : net z p r = net z q s ↔ p + s = q + r := by
  unfold net
  omega

-- 003
theorem orientation_reversal : net (-z) r p = -net z p r := by
  unfold net
  omega

-- 004
theorem reverse_only : net (-(m : ℤ)) 0 m = -2 * (m : ℤ) := by
  unfold net
  omega

-- 005
theorem reverse_failure (h : 0 < m) : ¬ clears m 0 m := by
  unfold clears
  rw [reverse_only]
  omega

-- 006
theorem reverse_never (h : 0 < m) : net (-(m : ℤ)) 0 r < 0 := by
  unfold net
  omega

-- 007
theorem clears_iff : clears m p r ↔ p = m + r := by
  unfold clears net
  omega

-- 008
theorem clear_extend (e : clears m p r) : clears m (p+q) (r+s) ↔ q = s := by
  rw [clears_iff] at *
  omega

-- 009
theorem clear_lengths (e : clears m p r) : p+r = m + 2*r := by
  rw [clears_iff] at e
  omega

-- 010
theorem minimum_length (e : clears m p r) : m ≤ p+r := by
  have := clear_lengths e
  omega

-- 011
theorem shortest_unique (e : clears m p r) (b : p+r ≤ m) : p = m ∧ r = 0 := by
  rw [clears_iff] at e
  omega

-- 012
theorem fixed_length {n : ℕ} : (∃ p r, clears m p r ∧ p+r = n) ↔
    m ≤ n ∧ n % 2 = m % 2 := by
  constructor
  · rintro ⟨u,v,e,h⟩
    have := clear_lengths e
    omega
  · intro h
    exact ⟨m + (n-m)/2, (n-m)/2, clears_iff.mpr rfl, by omega⟩

-- 013
theorem fixed_unique (e : clears m p r) (f : clears m q s) (b : p+r = q+s) :
    p = q ∧ r = s := by
  rw [clears_iff] at e f
  omega

-- 014
theorem capacity {a b : ℕ} : (∃ p r, clears m p r ∧ p ≤ a ∧ b ≤ r) ↔ m+b ≤ a := by
  constructor
  · rintro ⟨u,v,e,h,g⟩
    rw [clears_iff] at e
    omega
  · intro h
    exact ⟨m+b,b,clears_iff.mpr rfl,h,le_rfl⟩

-- 015
theorem after_reverses : net (net (-(m : ℤ)) 0 m) p r = 0 ↔ p = 2*m+r := by
  rw [reverse_only]
  unfold net
  omega

-- 016
theorem repair_lower (e : net (net (-(m : ℤ)) 0 m) p r = 0) : 2*m ≤ p+r := by
  rw [after_reverses] at e
  omega

-- 017
theorem repair_exact (m : ℕ) : net (net (-(m : ℤ)) 0 m) (2*m) 0 = 0 :=
  after_reverses.mpr (by omega)

def walk (z : ℤ) : List Bool → ℤ
  | [] => z
  | b :: t => walk (if b then z+1 else z-1) t
variable {u v : List Bool}

-- 018
theorem walk_append (u v : List Bool) (z : ℤ) : walk z (u++v) = walk (walk z u) v := by
  induction u generalizing z with
  | nil => rfl
  | cons b t ih => exact ih _

-- 019
theorem walk_count (u : List Bool) (z : ℤ) :
    walk z u = net z (u.count true) (u.count false) := by
  induction u generalizing z with
  | nil => simp [walk,net]
  | cons b t ih =>
    cases b <;> simp [walk,ih,net] <;> omega

-- 020
theorem walk_invariant (e : u.Perm v) : walk z u = walk z v := by
  rw [walk_count,walk_count,e.count_eq true,e.count_eq false]

-- 021
theorem walk_translate (u : List Bool) (z : ℤ) : walk z u = z + walk 0 u := by
  rw [walk_count,walk_count]
  unfold net
  omega

-- 022
theorem walk_deficit : walk (-(m : ℤ)) u = 0 ↔ u.count true = m + u.count false := by
  rw [walk_count]
  exact clears_iff

-- 023
theorem walk_size (u : List Bool) : u.count true + u.count false = u.length := by
  induction u with
  | nil => rfl
  | cons b t ih => cases b <;> simp <;> omega

-- 024
theorem walk_budget (e : walk (-(m : ℤ)) u = 0) : u.length = m + 2 * u.count false := by
  have h := walk_deficit.mp e
  have k := walk_size u
  omega

-- 025
theorem only_negative (h : 0 < m) (e : u.count true = 0) : walk (-(m : ℤ)) u < 0 := by
  rw [walk_count,e]
  exact reverse_never h

-- 026
theorem positive_run (p : ℕ) : walk z (List.replicate p true) = z + p := by
  induction p generalizing z with
  | zero => simp [walk]
  | succ k ih => simp only [List.replicate_succ,walk,ite_true,ih]; omega

-- 027
theorem negative_run (r : ℕ) : walk z (List.replicate r false) = z - r := by
  induction r generalizing z with
  | zero => simp [walk]
  | succ k ih => simp only [List.replicate_succ,walk,Bool.false_eq_true,ite_false,ih]; omega

-- 028
theorem count_realized (z : ℤ) (p r : ℕ) :
    walk z (List.replicate p true ++ List.replicate r false) = net z p r := by
  rw [walk_append,positive_run,negative_run]
  rfl

-- 029
theorem walk_exists {n : ℕ} : (∃ u : List Bool, u.length = n ∧ walk (-(m : ℤ)) u = 0) ↔
    m ≤ n ∧ n % 2 = m % 2 := by
  constructor
  · rintro ⟨t,b,e⟩
    have := walk_budget e
    omega
  · intro h
    obtain ⟨a,b,e,l⟩ := fixed_length.mpr h
    exact ⟨List.replicate a true ++ List.replicate b false,
      by simp [l], by rw [count_realized]; exact e⟩

-- 030
theorem trace_guard (m : ℕ) (h : 0 < m) :
    (∀ n, walk (-(m : ℤ)) (List.replicate n false) < 0) ∧
    (∀ t : List Bool, walk (-(m : ℤ)) (List.replicate m false ++ t) = 0 →
      2*m ≤ t.length) := by
  constructor
  · intro n
    rw [negative_run]
    omega
  · intro t e
    rw [walk_append,negative_run] at e
    have g : walk (-((2*m : ℕ) : ℤ)) t = 0 := by
      rw [show -((2*m : ℕ) : ℤ) = -(m : ℤ) - m by omega]
      exact e
    have := walk_budget g
    omega
end Traces

section Coverage
variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {A B H K L : Submodule ℚ V} {x y : V}

def Covers (A H : Submodule ℚ V) := H ≤ A
def Defect (A H : Submodule ℚ V) (x : V) := x ∈ H ∧ x ∉ A

-- 031
theorem defect_blocks (h : Defect A H x) : ¬ Covers A H := fun e => h.2 (e h.1)

-- 032
theorem missing_iff : ¬ Covers A H ↔ ∃ x, Defect A H x := by
  classical
  constructor
  · intro h
    by_contra n
    exact h (fun x hx => by by_contra a; exact n ⟨x,hx,a⟩)
  · rintro ⟨x,hx⟩
    exact defect_blocks hx

-- 033
theorem defect_nonzero (h : Defect A H x) : x ≠ 0 := by
  intro g
  exact h.2 (g.symm ▸ A.zero_mem)

-- 034
theorem translate_defect (h : Defect A H x) (a : y ∈ A) (b : y ∈ H) : Defect A H (x+y) := by
  refine ⟨H.add_mem h.1 b,fun g => h.2 ?_⟩
  simpa using A.sub_mem g a

-- 035
theorem rescale_defect (h : Defect A H x) {c : ℚ} (hc : c ≠ 0) : Defect A H (c • x) := by
  refine ⟨H.smul_mem c h.1,fun g => h.2 ?_⟩
  simpa [smul_smul,hc] using A.smul_mem c⁻¹ g

-- 036
theorem enlarge_cycles (e : Covers A H) (h : A ≤ B) : Covers B H := le_trans e h

-- 037
theorem restrict_target (e : Covers A H) (h : K ≤ H) : Covers A K := le_trans h e

-- 038
theorem cover_sum : Covers A (H ⊔ K) ↔ Covers A H ∧ Covers A K := sup_le_iff

-- 039
theorem cover_intersection : Covers (A ⊓ B) H ↔ Covers A H ∧ Covers B H := le_inf_iff

-- 040
theorem exact_span (u : A ≤ H) : Covers A H ↔ A = H :=
  ⟨fun v => le_antisymm u v,fun h => le_of_eq h.symm⟩

-- 041
theorem cover_generators {s : Set V} : Covers A (Submodule.span ℚ s) ↔ s ⊆ A :=
  Submodule.span_le

-- 042
theorem one_generator : Covers A (ℚ ∙ x) ↔ x ∈ A := by
  rw [cover_generators]
  exact Set.singleton_subset_iff

-- 043
theorem join_correction (a : x ∈ A) : Covers A (H ⊔ ℚ ∙ x) ↔ Covers A H := by
  rw [cover_sum,one_generator,and_iff_left a]

-- 044
theorem failure_in_sum : (∃ x, Defect A (H ⊔ K) x) ↔
    (∃ x, Defect A H x) ∨ (∃ x, Defect A K x) := by
  rw [← missing_iff,← missing_iff,← missing_iff,cover_sum,not_and_or]

-- 045
theorem cover_finite_split (u : H ≤ K ⊔ L) (v : Covers A K) (w : Covers A L) :
    Covers A H := le_trans u (sup_le v w)

-- 046
theorem reduce_known (u : H = K ⊔ L) (v : Covers A K) : Covers A H ↔ Covers A L := by
  rw [u,cover_sum,and_iff_right v]

-- 047
theorem reduce_mod_cycles : Covers A H ↔ Covers A (H ⊔ A) := by
  rw [cover_sum]
  exact ⟨fun h => ⟨h,le_rfl⟩,And.left⟩

-- 048
theorem residual_cover (u : A ≤ H) (v : H ≤ A ⊔ K) (w : K ≤ H) :
    A = H ↔ Covers A K := by
  rw [← exact_span u]
  exact ⟨fun e => restrict_target e w,fun e => cover_finite_split v le_rfl e⟩

-- 049
theorem two_vectors {s : Set V} (u : s ⊆ A) (h : x ∈ A) (k : y ∈ A) :
    Covers A (Submodule.span ℚ (insert x (insert y s))) :=
  cover_generators.mpr (Set.insert_subset h (Set.insert_subset k u))

-- 050
theorem cyclic_reduction (e : H = K ⊔ ℚ ∙ x) (h : Covers A K) : Covers A H ↔ x ∈ A :=
  (reduce_known e h).trans one_generator
end Coverage

-- B. Cycle-preserving maps, quotient tests and recursive splitting.
section Transport
variable {V W U : Type} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W] [AddCommGroup U] [Module ℚ U]
variable {A H K : Submodule ℚ V} {B G : Submodule ℚ W} {C : Submodule ℚ U}
  {f g : V →ₗ[ℚ] W} {k : W →ₗ[ℚ] U} {x : V} {y : W}

def Sends (f : V →ₗ[ℚ] W) (A : Submodule ℚ V) (B : Submodule ℚ W) :=
  ∀ ⦃x⦄, x ∈ A → f x ∈ B

-- 051
theorem image_test : Sends f A B ↔ A.map f ≤ B := by
  constructor
  · rintro e _ ⟨v,h,rfl⟩
    exact e h
  · exact fun e x hx => e ⟨x,hx,rfl⟩

-- 052
theorem preimage_test : Sends f A B ↔ A ≤ B.comap f := Iff.rfl

-- 053
theorem on_generators {s : Set V} : Sends f (Submodule.span ℚ s) B ↔
    ∀ x ∈ s, f x ∈ B := by
  rw [preimage_test,Submodule.span_le]
  exact ⟨fun h a ha => h ha,fun _h _a ha => _h _ ha⟩

-- 054
theorem send_comp (e : Sends f A B) (h : Sends k B C) : Sends (k.comp f) A C :=
  fun _ a => h (e a)

-- 055
theorem send_add (e : Sends f A B) (h : Sends g A B) : Sends (f+g) A B :=
  fun _ a => B.add_mem (e a) (h a)

-- 056
theorem send_sub (e : Sends f A B) (h : Sends g A B) : Sends (f-g) A B :=
  fun _ a => B.sub_mem (e a) (h a)

-- 057
theorem send_smul (e : Sends f A B) (r : ℚ) : Sends (r • f) A B :=
  fun _ a => B.smul_mem r (e a)

-- 058
theorem send_sum : Sends f (A ⊔ H) B ↔ Sends f A B ∧ Sends f H B := by
  simp only [preimage_test,sup_le_iff]

-- 059
theorem send_joint : Sends f A (B ⊓ G) ↔ Sends f A B ∧ Sends f A G := by
  simp only [image_test,le_inf_iff]

-- 060
theorem transfer_image (e : Sends f A B) (h : Covers A H) : Covers B (H.map f) :=
  image_test.mp (fun _ a => e (h a) : Sends f H B)

-- 061
theorem transfer_cover (e : Sends f A B) (h : Covers A H) (u : G ≤ H.map f) : Covers B G :=
  restrict_target (transfer_image e h) u

-- 062
theorem lift_defect (e : Sends f A B) (h : Defect B (H.map f) y) :
    ∃ x, Defect A H x ∧ f x = y := by
  obtain ⟨⟨a,b,rfl⟩,c⟩ := h
  exact ⟨a,⟨b,fun r => c (e r)⟩,rfl⟩

-- 063
theorem reflect_cover (e : Sends f H G) (u : B.comap f ≤ A) (h : Covers B G) :
    Covers A H := fun _ a => u (show f _ ∈ B from h (e a))

-- 064
theorem equivalent_targets (a : Sends f A B) (b : B.comap f ≤ A)
    (e : H.map f = G) : Covers A H ↔ Covers B G :=
  ⟨fun h => transfer_cover a h (le_of_eq e.symm),
    reflect_cover (image_test.mpr (le_of_eq e)) b⟩

-- 065
theorem kernel_correction (e : LinearMap.ker f ≤ A)
    (h : f x ∈ A.map f) : x ∈ A := by
  obtain ⟨v,hv,u⟩ := h
  have g : x-v ∈ LinearMap.ker f := by rw [LinearMap.mem_ker,map_sub,u,sub_self]
  simpa using A.add_mem (e g) hv

-- 066
theorem image_reflects (e : LinearMap.ker f ≤ A) : (A.map f).comap f ≤ A :=
  fun _ h => kernel_correction e h

-- 067
theorem kernel_reduction (e : LinearMap.ker f ≤ A) :
    Covers A H ↔ Covers (A.map f) (H.map f) :=
  equivalent_targets (image_test.mpr le_rfl) (image_reflects e) rfl

-- 068
theorem injective_reduction (e : Function.Injective f) :
    Covers A H ↔ Covers (A.map f) (H.map f) :=
  kernel_reduction ((LinearMap.ker_eq_bot.mpr e).le.trans bot_le)

-- 069
theorem range_transfer (e : Sends f (⊤ : Submodule ℚ V) B) :
    Covers B (LinearMap.range f) := by
  rintro _ ⟨a,rfl⟩
  exact e (Submodule.mem_top : a ∈ (⊤ : Submodule ℚ V))

-- 070
theorem range_generates (e : Sends f A B) (h : Covers A ⊤) (u : G ≤ LinearMap.range f) :
    Covers B G := restrict_target (range_transfer (fun _ a => e (h a))) u

-- 071
theorem quotient_vanish : A.mkQ x = 0 ↔ x ∈ A := Submodule.Quotient.mk_eq_zero A

-- 072
theorem quotient_detect : Defect A H x ↔ x ∈ H ∧ A.mkQ x ≠ 0 := by
  simp only [Defect,ne_eq,quotient_vanish]

-- 073
theorem quotient_cover : Covers A H ↔ ∀ x ∈ H, A.mkQ x = 0 :=
  ⟨fun e _ h => quotient_vanish.mpr (e h),fun e _ h => quotient_vanish.mp (e _ h)⟩

-- 074
theorem quotient_obstruction : ¬ Covers A H ↔ ∃ x ∈ H, A.mkQ x ≠ 0 := by
  rw [missing_iff]
  exact exists_congr fun _ => quotient_detect

-- 075
theorem obstruction_map (e : A ≤ LinearMap.ker f) (u : x ∈ H) (h : f x ≠ 0) :
    Defect A H x := ⟨u,fun g => h (LinearMap.mem_ker.mp (e g))⟩

-- 076
theorem obstruction_complete : ¬ Covers A H ↔
    ∃ f : V →ₗ[ℚ] (V ⧸ A), A ≤ LinearMap.ker f ∧ ∃ x ∈ H, f x ≠ 0 := by
  constructor
  · intro n
    exact ⟨A.mkQ,fun _ a => LinearMap.mem_ker.mpr (quotient_vanish.mpr a),
      quotient_obstruction.mp n⟩
  · rintro ⟨f,h,x,u,g⟩
    exact defect_blocks (obstruction_map h u g)

-- 077
theorem quotient_same {v : V} : A.mkQ x = A.mkQ v ↔ x-v ∈ A := by
  rw [← sub_eq_zero,← map_sub,quotient_vanish]

-- 078
theorem lift_modulo {v : V} (e : A.mkQ x = A.mkQ v) (h : v ∈ A) : x ∈ A :=
  quotient_vanish.mp (e.trans (quotient_vanish.mpr h))

-- 079
theorem test_mod_cycles : H ≤ A ⊔ K ↔ H.map A.mkQ ≤ K.map A.mkQ := by
  constructor
  · rintro e _ ⟨v,h,rfl⟩
    obtain ⟨a,ha,k,hk,rfl⟩ := Submodule.mem_sup.mp (e h)
    exact ⟨k,hk,by rw [map_add,quotient_vanish.mpr ha,zero_add]⟩
  · intro e v hv
    obtain ⟨w,hw,g⟩ := e (show A.mkQ v ∈ H.map A.mkQ from ⟨v,hv,rfl⟩)
    exact Submodule.mem_sup.mpr ⟨v-w,quotient_same.mp g.symm,w,hw,sub_add_cancel _ _⟩

-- 080
theorem modulo_suffices (e : H.map A.mkQ ≤ K.map A.mkQ) (k : Covers A K) :
    Covers A H := cover_finite_split (test_mod_cycles.mpr e) le_rfl k

-- 081
theorem correspondence_descent {l : W →ₗ[ℚ] V} (e : Sends f H G) (a : Sends l B A)
    (s : ℚ) (hs : s ≠ 0) (r : ∀ v ∈ H, l (f v) = s • v) (b : Covers B G) :
    Covers A H := by
  intro v hv
  have h := a (b (e hv))
  rw [r v hv] at h
  simpa [smul_smul,hs] using A.smul_mem s⁻¹ h

-- 082
theorem descent_with_error {l : W →ₗ[ℚ] V} (e : Sends f H G) (a : Sends l B A)
    (s : ℚ) (hs : s ≠ 0) (r : ∀ v ∈ H, l (f v) - s • v ∈ A) (b : Covers B G) :
    Covers A H := by
  intro v hv
  have h := A.sub_mem (a (b (e hv))) (r v hv)
  rw [sub_sub_cancel] at h
  simpa [smul_smul,hs] using A.smul_mem s⁻¹ h

variable {P Q : V →ₗ[ℚ] V}

-- 083
theorem send_remainder (a : Sends P A A) : Sends (LinearMap.id - P) A A :=
  send_sub (fun _ h => h) a

-- 084
theorem projector_kernel (e : P.comp P = P) (v : V) : v - P v ∈ LinearMap.ker P := by
  have h : P (P v) = P v := DFunLike.congr_fun e v
  rw [LinearMap.mem_ker,map_sub,h,sub_self]

-- 085
theorem fixed_of_range (e : P.comp P = P) (h : x ∈ LinearMap.range P) : P x = x := by
  obtain ⟨v,rfl⟩ := h
  exact DFunLike.congr_fun e v

-- 086
theorem range_of_fixed (e : P x = x) : x ∈ LinearMap.range P := ⟨x,e⟩

-- 087
theorem split_projector (e : P.comp P = P) (h : Sends P H H) :
    H = H.map P ⊔ (H ⊓ LinearMap.ker P) := by
  apply le_antisymm
  · intro v a
    exact Submodule.mem_sup.mpr ⟨P v,⟨v,a,rfl⟩,v-P v,⟨H.sub_mem a (h a),
      projector_kernel e v⟩,add_sub_cancel _ _⟩
  · exact sup_le (image_test.mp h) inf_le_left

-- 088
theorem split_cover (e : P.comp P = P) (h : Sends P H H) :
    Covers A H ↔ Covers A (H.map P) ∧ Covers A (H ⊓ LinearMap.ker P) :=
  (congrArg (Covers A) (split_projector e h)).to_iff.trans cover_sum

-- 089
theorem primitive_reduction (e : P.comp P = P) (h : Sends P H H)
    (a : Covers A (H.map P)) : Covers A H ↔ Covers A (H ⊓ LinearMap.ker P) :=
  reduce_known (split_projector e h) a

-- 090
theorem primitive_obstruction (e : P.comp P = P) (h : Sends P H H)
    (a : Covers A (H.map P)) (n : ¬ Covers A H) :
    ∃ x, Defect A H x ∧ P x = 0 := by
  obtain ⟨x,⟨u,w⟩,g⟩ := missing_iff.mp (mt (primitive_reduction e h a).mpr n)
  exact ⟨x,⟨u,g⟩,LinearMap.mem_ker.mp w⟩

-- 091
theorem orthogonal_image (e : P.comp Q = 0) : LinearMap.range Q ≤ LinearMap.ker P := by
  rintro _ ⟨x,rfl⟩
  exact LinearMap.mem_ker.mpr (DFunLike.congr_fun e x)

-- 092
theorem image_disjoint (e : P.comp P = P) (h : P.comp Q = 0) :
    Disjoint (LinearMap.range P) (LinearMap.range Q) := by
  rw [Submodule.disjoint_def]
  intro v a b
  exact (fixed_of_range e a).symm.trans (LinearMap.mem_ker.mp (orthogonal_image h b))

def joinAll : List (Submodule ℚ V) → Submodule ℚ V
  | [] => ⊥
  | h :: t => h ⊔ joinAll t

-- 093
theorem joinAll_append (u v : List (Submodule ℚ V)) :
    joinAll (u++v) = joinAll u ⊔ joinAll v := by
  induction u with
  | nil => simp [joinAll]
  | cons h t ih => simp only [List.cons_append,joinAll,ih,sup_assoc]

-- 094
theorem recursive_cover (l : List (Submodule ℚ V)) : Covers A (joinAll l) ↔
    ∀ h ∈ l, Covers A h := by
  induction l with
  | nil => exact ⟨fun _ _ h => False.elim (List.not_mem_nil h),fun _ => bot_le⟩
  | cons h t ih => simp only [joinAll,cover_sum,ih,List.forall_mem_cons]

-- 095
theorem locate_failure {l : List (Submodule ℚ V)} (h : ¬ Covers A (joinAll l)) :
    ∃ k ∈ l, ∃ x, Defect A k x := by
  rw [recursive_cover] at h
  push Not at h
  obtain ⟨k,g,n⟩ := h
  exact ⟨k,g,missing_iff.mp n⟩

-- 096
theorem joinAll_member {l : List (Submodule ℚ V)} (a : K ∈ l) : K ≤ joinAll l :=
  (recursive_cover l).mp (show Covers (joinAll l) (joinAll l) from le_rfl) K a

-- 097
theorem joinAll_image (f : V →ₗ[ℚ] W) (l : List (Submodule ℚ V)) :
    (joinAll l).map f = joinAll (l.map (fun k => k.map f)) := by
  induction l with
  | nil => simp [joinAll]
  | cons h t ih => simp only [joinAll,List.map_cons,Submodule.map_sup,ih]

-- 098
theorem joinAll_transport {l : List (Submodule ℚ V)} (e : Sends f A B)
    (h : ∀ k ∈ l, Covers A k) : Covers B (joinAll (l.map (fun k => k.map f))) := by
  rw [← joinAll_image]
  exact transfer_image e ((recursive_cover l).mpr h)

-- 099
theorem recursive_modulo {l : List (Submodule ℚ V)} (e : H.map A.mkQ ≤ (joinAll l).map A.mkQ)
    (h : ∀ k ∈ l, Covers A k) : Covers A H :=
  modulo_suffices e ((recursive_cover l).mpr h)

-- 100
theorem reduced_failure {l : List (Submodule ℚ V)} (e : H.map A.mkQ ≤ (joinAll l).map A.mkQ)
    (n : ¬ Covers A H) : ∃ k ∈ l, ∃ x, Defect A k x :=
  locate_failure (fun h => n (modulo_suffices e h))

end Transport

-- C. A rational two-coordinate reconstruction, with signed-area controls.
abbrev Plane := ℚ × ℚ

def area (v w : Plane) : ℚ := v.1*w.2 - v.2*w.1
def qnorm (d : ℚ) (v : Plane) : ℚ := v.1^2 + d*v.2^2
def innerD (d : ℚ) (v w : Plane) : ℚ := v.1*w.1 + d*v.2*w.2
def turn (d : ℚ) (v : Plane) : Plane := (-d*v.2, v.1)
def mirror (v : Plane) : Plane := (v.1,-v.2)
def act (d : ℚ) (u v : Plane) : Plane :=
  (u.1*v.1-d*u.2*v.2, u.1*v.2+u.2*v.1)
def oneP : Plane := (1,0)
def genP : Plane := (0,1)

section Frame
variable {u v w x : Plane} {a b d : ℚ}

-- 101
theorem area_swap (v w : Plane) : area v w = -area w v := by unfold area; ring

-- 102
theorem area_shear (v w : Plane) (a : ℚ) : area v (w + a • v) = area v w := by
  simp [area]; ring

-- 103
theorem mirror_area (v w : Plane) : area (mirror v) (mirror w) = -area v w := by
  simp [area,mirror]; ring

-- 104
theorem mirror_metric (d : ℚ) (v : Plane) : qnorm d (mirror v) = qnorm d v := by
  simp [qnorm,mirror]

-- 105
theorem mirror_dot (d : ℚ) (v w : Plane) : innerD d (mirror v) (mirror w) = innerD d v w := by
  simp [innerD,mirror]

-- 106
theorem area_not_from_gram (d : ℚ) :
    ¬ ∃ f : ℚ → ℚ → ℚ → ℚ, ∀ v w, f (qnorm d v) (qnorm d w) (innerD d v w) = area v w := by
  rintro ⟨f,h⟩
  have e := h (mirror oneP) (mirror genP)
  rw [mirror_metric,mirror_metric,mirror_dot,mirror_area,h] at e
  norm_num [area,oneP,genP] at e

-- 107
theorem weighted_gram (d : ℚ) (v w : Plane) :
    qnorm d v * qnorm d w - (innerD d v w)^2 = d * (area v w)^2 := by
  unfold qnorm innerD area
  ring

-- 108
theorem gram_strict (hd : 0 < d) (h : area v w ≠ 0) :
    (innerD d v w)^2 < qnorm d v * qnorm d w := by
  apply sub_pos.mp
  rw [weighted_gram]
  exact mul_pos hd (sq_pos_of_ne_zero h)

-- 109
theorem energy_nonnegative (hd : 0 ≤ d) (v : Plane) : 0 ≤ qnorm d v := by
  unfold qnorm
  positivity

-- 110
theorem energy_positive (hd : 0 < d) (h : v ≠ 0) : 0 < qnorm d v := by
  by_cases g : v.1 = 0
  · have k : v.2 ≠ 0 := fun t => h (Prod.ext g t)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero k))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero g) (mul_nonneg hd.le (sq_nonneg _))

-- 111
theorem energy_zero (hd : 0 < d) : qnorm d v = 0 ↔ v = 0 := by
  constructor
  · exact fun e => Classical.byContradiction fun h => (energy_positive hd h).ne' e
  · rintro rfl
    simp [qnorm]

-- 112
theorem turn_sq (d : ℚ) (v : Plane) : turn d (turn d v) = (-d) • v := by
  ext <;> simp [turn]

-- 113
theorem turn_cross (d : ℚ) (v : Plane) : area v (turn d v) = qnorm d v := by
  simp [area,turn,qnorm]; ring

-- 114
theorem turn_dot (d : ℚ) (v : Plane) : innerD d v (turn d v) = 0 := by
  simp [innerD,turn]; ring

-- 115
theorem turn_orientation (d : ℚ) (v w : Plane) : area (turn d v) (turn d w) = d * area v w := by
  simp [area,turn]; ring

-- 116
theorem turn_energy (d : ℚ) (v : Plane) : qnorm d (turn d v) = d * qnorm d v := by
  simp [turn,qnorm]; ring

-- 117
theorem turn_nonzero (hd : 0 < d) (e : v ≠ 0) : turn d v ≠ 0 := by
  rw [ne_eq,← energy_zero hd,turn_energy]
  exact (mul_pos hd (energy_positive hd e)).ne'

-- 118
theorem turn_reflection (d : ℚ) (v : Plane) : mirror (turn d v) = -turn d (mirror v) := by
  ext <;> simp [turn,mirror]

-- 119
theorem act_split (d : ℚ) (u v : Plane) : act d u v = u.1 • v + u.2 • turn d v := by
  ext <;> simp [act,turn]
  ring

-- 120
theorem act_assoc (d : ℚ) (u v w : Plane) :
    act d (act d u v) w = act d u (act d v w) := by
  ext <;> simp [act] <;> ring

-- 121
theorem act_comm (d : ℚ) (u v : Plane) : act d u v = act d v u := by
  ext <;> simp [act] <;> ring

-- 122
theorem act_unit (d : ℚ) (v : Plane) : act d oneP v = v := by
  ext <;> simp [act,oneP]

-- 123
theorem act_conjugate (d : ℚ) (v : Plane) : act d (mirror v) v = qnorm d v • oneP := by
  ext <;> simp [act,mirror,qnorm,oneP] <;> ring

-- 124
theorem act_norm (d : ℚ) (u v : Plane) : qnorm d (act d u v) = qnorm d u * qnorm d v := by
  simp [act,qnorm]; ring

-- 125
theorem act_area (d : ℚ) (u v w : Plane) :
    area (act d u v) (act d u w) = qnorm d u * area v w := by
  simp [act,qnorm,area]; ring

-- 126
theorem act_dot (d : ℚ) (u v w : Plane) :
    innerD d (act d u v) (act d u w) = qnorm d u * innerD d v w := by
  simp [act,qnorm,innerD]; ring

-- 127
theorem act_nonzero (hd : 0 < d) (hu : u ≠ 0) (hv : v ≠ 0) : act d u v ≠ 0 := by
  rw [ne_eq,← energy_zero hd,act_norm]
  exact (mul_pos (energy_positive hd hu) (energy_positive hd hv)).ne'

-- 128
theorem act_injective (hd : 0 < d) (hu : u ≠ 0) : Function.Injective (act d u) := by
  intro v w h
  by_contra n
  apply act_nonzero hd hu (sub_ne_zero.mpr n)
  have e : act d u (v-w) = act d u v - act d u w := by
    ext <;> simp [act] <;> ring
  rw [e,h,sub_self]

-- 129
theorem orbit_area (d : ℚ) (u v : Plane) : area v (act d u v) = u.2 * qnorm d v := by
  simp [area,act,qnorm]; ring

-- 130
theorem orbit_frame (hd : 0 < d) (hv : v ≠ 0) :
    area v (act d u v) ≠ 0 ↔ u.2 ≠ 0 := by
  rw [orbit_area,mul_ne_zero_iff]
  exact and_iff_left (energy_positive hd hv).ne'

-- 131
theorem orbit_scalar (h : u.2 = 0) (v : Plane) (d : ℚ) : act d u v = u.1 • v := by
  rw [act_split,h,zero_smul,add_zero]

-- 132
theorem orbit_shear (d : ℚ) (u v : Plane) (a : ℚ) :
    area v (act d (u.1+a,u.2) v) = area v (act d u v) := by rw [orbit_area,orbit_area]

-- 133
theorem cramer_scaled (v w x : Plane) :
    area x w • v + area v x • w = area v w • x := by
  ext <;> simp [area] <;> ring

-- 134
theorem cramer_reconstruct (e : area v w ≠ 0) (x : Plane) :
    (area x w / area v w) • v + (area v x / area v w) • w = x := by
  have h := congrArg (fun z : Plane => (area v w)⁻¹ • z) (cramer_scaled v w x)
  simpa [smul_add,smul_smul,div_eq_mul_inv,mul_comm,e] using h

-- 135
theorem area_coordinates (e : area v w ≠ 0) (h : a • v + b • w = x) :
    a = area x w / area v w ∧ b = area v x / area v w := by
  subst x
  constructor <;> apply (eq_div_iff e).mpr <;> simp [area] <;> ring

-- 136
theorem frame_unique (e : area v w ≠ 0) {c t : ℚ} (h : a • v + b • w = c • v + t • w) :
    a = c ∧ b = t := by
  have i := area_coordinates e h
  have j := area_coordinates e (show c • v + t • w = c • v + t • w from rfl)
  exact ⟨i.1.trans j.1.symm,i.2.trans j.2.symm⟩

-- 137
theorem orbit_decode (hd : 0 < d) (hv : v ≠ 0) (hu : u.2 ≠ 0) (x : Plane) :
    (area x (act d u v) / (u.2*qnorm d v)) • v +
    (area v x / (u.2*qnorm d v)) • act d u v = x := by
  simpa only [orbit_area] using cramer_reconstruct ((orbit_frame hd hv).mpr hu) x

-- 138
theorem turn_decode (hd : 0 < d) (hv : v ≠ 0) (x : Plane) :
    (innerD d v x / qnorm d v) • v + (area v x / qnorm d v) • turn d v = x := by
  have h : area x (turn d v) = innerD d v x := by simp [area,turn,innerD]; ring
  have e : area v (turn d v) ≠ 0 := by rw [turn_cross]; exact (energy_positive hd hv).ne'
  rw [← h,← turn_cross]
  exact cramer_reconstruct e x

variable {S : Submodule ℚ Plane}

-- 139
theorem subspace_frame (hv : v ∈ S) (hw : w ∈ S) (e : area v w ≠ 0) : S = ⊤ := by
  apply top_unique
  intro x _
  have g := S.add_mem (S.smul_mem (area x w / area v w) hv) (S.smul_mem (area v x / area v w) hw)
  rwa [cramer_reconstruct e] at g

-- 140
theorem subspace_orbit (hd : 0 < d) (h : v ≠ 0) (hu : u.2 ≠ 0)
    (a : v ∈ S) (b : act d u v ∈ S) : S = ⊤ :=
  subspace_frame a b ((orbit_frame hd h).mpr hu)

-- 141
theorem stable_all (hd : 0 < d) (hu : u.2 ≠ 0) (g : ∀ x ∈ S, act d u x ∈ S)
    (e : ∃ v ∈ S, v ≠ 0) : S = ⊤ := by
  obtain ⟨v,hv,n⟩ := e
  exact subspace_orbit hd n hu hv (g v hv)

-- 142
theorem stable_dichotomy (hd : 0 < d) (hu : u.2 ≠ 0)
    (g : ∀ x ∈ S, act d u x ∈ S) : S = ⊥ ∨ S = ⊤ := by
  by_cases n : ∃ v ∈ S, v ≠ 0
  · exact Or.inr (stable_all hd hu g n)
  · left
    apply bot_unique
    intro x h
    have g : x = 0 := Classical.byContradiction fun a => n ⟨x,h,a⟩
    rw [g]
    exact Submodule.zero_mem _

-- 143
theorem extract_turn (hu : u.2 ≠ 0) (h : v ∈ S) (g : act d u v ∈ S) : turn d v ∈ S := by
  rw [act_split] at g
  have t := S.sub_mem g (S.smul_mem u.1 h)
  rw [add_sub_cancel_left] at t
  simpa [smul_smul,hu] using S.smul_mem u.2⁻¹ t

-- 144
theorem stable_iff_turn (hu : u.2 ≠ 0) :
    (∀ x ∈ S, act d u x ∈ S) ↔ ∀ x ∈ S, turn d x ∈ S := by
  constructor
  · exact fun g x h => extract_turn hu h (g x h)
  · intro g x h
    rw [act_split]
    exact S.add_mem (S.smul_mem _ h) (S.smul_mem _ (g x h))

-- 145
theorem axis_proper : (ℚ ∙ oneP) ≠ ⊤ := by
  intro h
  have e : genP ∈ (ℚ ∙ oneP) := by rw [h]; exact Submodule.mem_top
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp e
  have t := congrArg Prod.snd hc
  norm_num [oneP,genP] at t

-- 146
theorem scalar_countermodel (h : u.2 = 0) (d : ℚ) :
    ∃ L : Submodule ℚ Plane, L ≠ ⊤ ∧ oneP ∈ L ∧ ∀ x ∈ L, act d u x ∈ L := by
  refine ⟨ℚ ∙ oneP,axis_proper,Submodule.subset_span (Set.mem_singleton _),?_⟩
  intro x hx
  rw [orbit_scalar h]
  exact Submodule.smul_mem _ _ hx

-- 147
theorem turn_criterion (hd : 0 < d) (hv : v ≠ 0) (a : v ∈ S) :
    S = ⊤ ↔ turn d v ∈ S := by
  constructor
  · intro e
    rw [e]
    exact Submodule.mem_top
  · intro b
    apply subspace_frame a b
    rw [turn_cross]
    exact (energy_positive hd hv).ne'

-- 148
theorem negative_parameter : act (-1) (0,1) (1,1) = (1,1) ∧ area (1,1) (act (-1) (0,1) (1,1)) = 0 := by
  norm_num [act,area]

-- 149
theorem isotropic_counterexample : ∃ v : Plane, v ≠ 0 ∧ qnorm (-1) v = 0 ∧ turn (-1) v = v :=
  ⟨(1,1),by norm_num [Prod.ext_iff],by norm_num [qnorm],by norm_num [turn]⟩

-- 150
theorem orbit_exact_test (hd : 0 < d) (hu : u.2 ≠ 0) :
    (∀ v : Plane, v ≠ 0 → area v (act d u v) ≠ 0) ∧
    (∀ S : Submodule ℚ Plane, (∀ x ∈ S, act d u x ∈ S) → S ≠ ⊤ → S = ⊥) :=
  ⟨fun _ h => (orbit_frame hd h).mpr hu,fun _ g n => (stable_dichotomy hd hu g).resolve_right n⟩
end Frame

-- Audit of each named root.
#print axioms net_join
#print axioms same_effect
#print axioms orientation_reversal
#print axioms reverse_only
#print axioms reverse_failure
#print axioms reverse_never
#print axioms clears_iff
#print axioms clear_extend
#print axioms clear_lengths
#print axioms minimum_length
#print axioms shortest_unique
#print axioms fixed_length
#print axioms fixed_unique
#print axioms capacity
#print axioms after_reverses
#print axioms repair_lower
#print axioms repair_exact
#print axioms walk_append
#print axioms walk_count
#print axioms walk_invariant
#print axioms walk_translate
#print axioms walk_deficit
#print axioms walk_size
#print axioms walk_budget
#print axioms only_negative
#print axioms positive_run
#print axioms negative_run
#print axioms count_realized
#print axioms walk_exists
#print axioms trace_guard
#print axioms defect_blocks
#print axioms missing_iff
#print axioms defect_nonzero
#print axioms translate_defect
#print axioms rescale_defect
#print axioms enlarge_cycles
#print axioms restrict_target
#print axioms cover_sum
#print axioms cover_intersection
#print axioms exact_span
#print axioms cover_generators
#print axioms one_generator
#print axioms join_correction
#print axioms failure_in_sum
#print axioms cover_finite_split
#print axioms reduce_known
#print axioms reduce_mod_cycles
#print axioms residual_cover
#print axioms two_vectors
#print axioms cyclic_reduction
#print axioms image_test
#print axioms preimage_test
#print axioms on_generators
#print axioms send_comp
#print axioms send_add
#print axioms send_sub
#print axioms send_smul
#print axioms send_sum
#print axioms send_joint
#print axioms transfer_image
#print axioms transfer_cover
#print axioms lift_defect
#print axioms reflect_cover
#print axioms equivalent_targets
#print axioms kernel_correction
#print axioms image_reflects
#print axioms kernel_reduction
#print axioms injective_reduction
#print axioms range_transfer
#print axioms range_generates
#print axioms quotient_vanish
#print axioms quotient_detect
#print axioms quotient_cover
#print axioms quotient_obstruction
#print axioms obstruction_map
#print axioms obstruction_complete
#print axioms quotient_same
#print axioms lift_modulo
#print axioms test_mod_cycles
#print axioms modulo_suffices
#print axioms correspondence_descent
#print axioms descent_with_error
#print axioms send_remainder
#print axioms projector_kernel
#print axioms fixed_of_range
#print axioms range_of_fixed
#print axioms split_projector
#print axioms split_cover
#print axioms primitive_reduction
#print axioms primitive_obstruction
#print axioms orthogonal_image
#print axioms image_disjoint
#print axioms joinAll_append
#print axioms recursive_cover
#print axioms locate_failure
#print axioms joinAll_member
#print axioms joinAll_image
#print axioms joinAll_transport
#print axioms recursive_modulo
#print axioms reduced_failure
#print axioms area_swap
#print axioms area_shear
#print axioms mirror_area
#print axioms mirror_metric
#print axioms mirror_dot
#print axioms area_not_from_gram
#print axioms weighted_gram
#print axioms gram_strict
#print axioms energy_nonnegative
#print axioms energy_positive
#print axioms energy_zero
#print axioms turn_sq
#print axioms turn_cross
#print axioms turn_dot
#print axioms turn_orientation
#print axioms turn_energy
#print axioms turn_nonzero
#print axioms turn_reflection
#print axioms act_split
#print axioms act_assoc
#print axioms act_comm
#print axioms act_unit
#print axioms act_conjugate
#print axioms act_norm
#print axioms act_area
#print axioms act_dot
#print axioms act_nonzero
#print axioms act_injective
#print axioms orbit_area
#print axioms orbit_frame
#print axioms orbit_scalar
#print axioms orbit_shear
#print axioms cramer_scaled
#print axioms cramer_reconstruct
#print axioms area_coordinates
#print axioms frame_unique
#print axioms orbit_decode
#print axioms turn_decode
#print axioms subspace_frame
#print axioms subspace_orbit
#print axioms stable_all
#print axioms stable_dichotomy
#print axioms extract_turn
#print axioms stable_iff_turn
#print axioms axis_proper
#print axioms scalar_countermodel
#print axioms turn_criterion
#print axioms negative_parameter
#print axioms isotropic_counterexample
#print axioms orbit_exact_test

end Hodge001
