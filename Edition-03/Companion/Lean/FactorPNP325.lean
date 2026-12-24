import Lean

/-!
FACTOR PNP-325 | new-12-030 | Spare capacity and the price of one coordinate
Compare two fixed decision trees on all Boolean inputs. Each correctness proof
uses 25 conditional region proofs. One false leaf needs a logical case split
on bit 9 to demonstrate the contradiction. The plan does not query it there.
Includes a generic selection rule and weighted and amortized read costs.
The 100-case experiment and the exact minimum computation are separate.
Split, depth and volume use earlier decision-tree arguments.
-/
namespace FactorPNP325

abbrev Bits := Nat → Bool

def target (x : Bits) : Bool :=
    ((x 7) || !(x 9)) &&
    (!(x 1) || (x 4) || !(x 9)) &&
    (!(x 3) || !(x 4) || !(x 6)) &&
    ((x 2) || !(x 4) || (x 7)) &&
    ((x 1) || !(x 5) || !(x 6)) &&
    (!(x 2) || !(x 4) || !(x 11)) &&
    (!(x 4) || !(x 6) || (x 7) || (x 9)) &&
    (!(x 4) || !(x 6) || !(x 8) || (x 12)) &&
    (!(x 1) || (x 5)) &&
    ((x 2) || !(x 4) || !(x 9) || (x 12)) &&
    (!(x 5) || (x 6) || !(x 9)) &&
    (!(x 2) || !(x 7) || !(x 10))

inductive Plan where
  | done (answer : Bool)
  | ask (v : Nat) (lo hi : Plan)

def evaluate (x : Bits) : Plan → Bool
  | .done a => a
  | .ask v lo hi => if x v then evaluate x hi else evaluate x lo

theorem split_correct (x : Bits) (v : Nat) {lo hi : Plan}
    (hl : x v = false → evaluate x lo = target x)
    (hh : x v = true → evaluate x hi = target x) :
    evaluate x (.ask v lo hi) = target x := by
  cases h : x v with
  | false => simpa [evaluate, h] using hl h
  | true => simpa [evaluate, h] using hh h

def depth : Plan → Nat
  | .done _ => 0
  | .ask _ a b => 1 + max (depth a) (depth b)

def probes (x : Bits) : Plan → Nat
  | .done _ => 0
  | .ask i a b => 1 + (if x i then probes x b else probes x a)

theorem probes_le_depth (x : Bits) (t : Plan) : probes x t ≤ depth t := by
  induction t with
  | done _ => exact Nat.le_refl 0
  | ask i a b ha hb =>
    have left : 1 + probes x a ≤ 1 + max (depth a) (depth b) := by omega
    have right : 1 + probes x b ≤ 1 + max (depth a) (depth b) := by omega
    cases h : x i with
    | false => simpa [probes, depth, h] using left
    | true => simpa [probes, depth, h] using right

def columns : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

def fresh : Plan → List Nat → Bool
  | .done _, _ => true
  | .ask i a b, seen =>
    decide (i ∈ columns) && decide (i ∉ seen) &&
      fresh a (i :: seen) && fresh b (i :: seen)

/- k is the number of still-free coordinates. One leaf covers 2^k words.
Each internal node charges one read for every word that reaches it. -/
def volume : Plan → Nat → Nat
  | .done _, k => 2^k
  | .ask _ a b, k => volume a (k-1) + volume b (k-1)

def accepted : Plan → Nat → Nat
  | .done y, k => if y then 2^k else 0
  | .ask _ a b, k => accepted a (k-1) + accepted b (k-1)

def charges (counted : Nat → Bool) : Plan → Nat → Nat
  | .done _, _ => 0
  | .ask i a b, k =>
    (if counted i then 2^k else 0) + charges counted a (k-1) + charges counted b (k-1)

theorem volume_at_depth (t : Plan) (k : Nat) (hk : depth t ≤ k) :
    volume t k = 2 ^ k := by
  induction t generalizing k with
  | done _ => rfl
  | ask i a b ha hb =>
    simp only [depth] at hk
    cases k with
    | zero => omega
    | succ n =>
      change volume a n + volume b n = 2 ^ (n + 1)
      rw [ha n (by omega), hb n (by omega), Nat.pow_succ]
      omega

/- Keep a previously completed plan unless a candidate strictly improves its
   score. The cutoff restricts the start of the optional phase. -/
def prefer (score : Plan → Nat) (base alt : Plan) : Plan :=
  if score alt < score base then alt else base

def optional (score : Plan → Nat) (used cap : Nat) (base : Plan) (alt : Option Plan) : Plan :=
  if used < cap then
    match alt with
    | none => base
    | some t => prefer score base t
  else base

def correct (t : Plan) : Prop := ∀ x, evaluate x t = target x

section Guard
variable (s : Plan → Nat) (a b : Plan)

theorem prefer_strict (h : s b < s a) : prefer s a b = b := by
  simp [prefer, h]

theorem prefer_stable (h : s a ≤ s b) : prefer s a b = a := by
  simp [prefer, Nat.not_lt.mpr h]

theorem prefer_score : s (prefer s a b) = min (s a) (s b) := by
  by_cases h : s b < s a
  · rw [prefer_strict s a b h, Nat.min_eq_right (Nat.le_of_lt h)]
  · have k := Nat.le_of_not_lt h
    rw [prefer_stable s a b k, Nat.min_eq_left k]

theorem prefer_correct (ha : correct a) (hb : correct b) : correct (prefer s a b) := by
  unfold prefer
  split
  · exact hb
  · exact ha

theorem prefer_commutes_in_cost : s (prefer s a b) = s (prefer s b a) := by
  rw [prefer_score s a b, prefer_score s b a, Nat.min_comm]

theorem prefer_twice : prefer s (prefer s a b) b = prefer s a b := by
  apply prefer_stable
  rw [prefer_score s a b]
  exact Nat.min_le_right _ _

theorem prefer_sequence (c : Plan) :
    s (prefer s (prefer s a b) c) = s (prefer s a (prefer s b c)) := by
  simp only [prefer_score, Nat.min_assoc]

variable (u cap : Nat)

theorem exhausted (t : Option Plan) (h : cap ≤ u) : optional s u cap a t = a := by
  simp [optional, Nat.not_lt.mpr h]

theorem incomplete : optional s u cap a none = a := by
  simp [optional]

theorem room (h : u < cap) : optional s u cap a (some b) = prefer s a b := by
  simp [optional, h]

theorem protects_cost (t : Option Plan) : s (optional s u cap a t) ≤ s a := by
  by_cases h : u < cap
  · cases t with
    | none => simp [optional]
    | some q =>
      rw [room s a q u cap h, prefer_score s a q]
      exact Nat.min_le_left _ _
  · simp [optional, h]

theorem protects_answer (t : Option Plan) (ha : correct a)
    (ht : ∀ q, t = some q → correct q) : correct (optional s u cap a t) := by
  by_cases h : u < cap
  · cases t with
    | none => simpa only [incomplete] using ha
    | some q =>
      rw [room s a q u cap h]
      exact prefer_correct s a q ha (ht q rfl)
  · rw [exhausted s a u cap t (Nat.le_of_not_lt h)]
    exact ha

theorem savings_iff : s (optional s u cap a (some b)) < s a ↔ u < cap ∧ s b < s a := by
  by_cases h : u < cap
  · rw [room s a b u cap h, prefer_score s a b]
    omega
  · rw [exhausted s a u cap (some b) (Nat.le_of_not_lt h)]
    omega

theorem cap_monotone (larger : Nat) (hle : cap ≤ larger) (t : Option Plan) :
    s (optional s u larger a t) ≤ s (optional s u cap a t) := by
  by_cases h : u < cap
  · have h' : u < larger := Nat.lt_of_lt_of_le h hle
    simp [optional, h, h']
  · rw [exhausted s a u cap t (Nat.le_of_not_lt h)]
    exact protects_cost s a u larger t

/- "used" counts distinct residual formulas. Rescoring can exceed this count. -/
theorem fits_remaining (spent : Nat) (h : u ≤ cap) :
    u + spent ≤ cap ↔ spent ≤ cap - u := by omega

theorem reserve_one (spent : Nat) (h : 0 < spent) (hf : u + spent ≤ cap) :
    u < cap := by omega

end Guard

def initialPart01 : Plan :=
  (.ask 5 (.done true) (.ask 6 (.done true) (.done false)))

theorem initial_region_01 (x : Bits) :
    x 7 = false → x 9 = false → x 4 = false → x 1 = false →
    evaluate x initialPart01 = target x := by
  intro h7 h9 h4 h1
  unfold initialPart01
  refine split_correct x 5 ?_ ?_
  · intro h5
    change true = target x
    simp_all [target]
  · intro h5
    refine split_correct x 6 ?_ ?_
    · intro h6
      change true = target x
      simp_all [target]
    · intro h6
      change false = target x
      simp_all [target]

def initialPart02 : Plan :=
  (.ask 5 (.done false) (.done true))

theorem initial_region_02 (x : Bits) :
    x 7 = false → x 9 = false → x 4 = false → x 1 = true →
    evaluate x initialPart02 = target x := by
  intro h7 h9 h4 h1
  unfold initialPart02
  refine split_correct x 5 ?_ ?_
  · intro h5
    change false = target x
    simp_all [target]
  · intro h5
    change true = target x
    simp_all [target]

def initialPart03 : Plan :=
  (.done false)

theorem initial_region_03 (x : Bits) :
    x 7 = false → x 9 = false → x 4 = true → x 2 = false →
    evaluate x initialPart03 = target x := by
  intro h7 h9 h4 h2
  unfold initialPart03
  change false = target x
  simp_all [target]

def initialPart04 : Plan :=
  (.ask 11 (.ask 1 (.done true) (.ask 5 (.done false) (.done true))) (.done false))

theorem initial_region_04 (x : Bits) :
    x 7 = false → x 9 = false → x 4 = true → x 2 = true → x 6 = false →
    evaluate x initialPart04 = target x := by
  intro h7 h9 h4 h2 h6
  unfold initialPart04
  refine split_correct x 11 ?_ ?_
  · intro h11
    refine split_correct x 1 ?_ ?_
    · intro h1
      change true = target x
      simp_all [target]
    · intro h1
      refine split_correct x 5 ?_ ?_
      · intro h5
        change false = target x
        simp_all [target]
      · intro h5
        change true = target x
        simp_all [target]
  · intro h11
    change false = target x
    simp_all [target]

def initialPart05 : Plan :=
  (.done false)

theorem initial_region_05 (x : Bits) :
    x 7 = false → x 9 = false → x 4 = true → x 2 = true → x 6 = true →
    evaluate x initialPart05 = target x := by
  intro h7 h9 h4 h2 h6
  unfold initialPart05
  change false = target x
  simp_all [target]

def initialPart06 : Plan :=
  (.done false)

theorem initial_region_06 (x : Bits) :
    x 7 = false → x 9 = true →
    evaluate x initialPart06 = target x := by
  intro h7 h9
  unfold initialPart06
  change false = target x
  simp_all [target]

def initialPart07 : Plan :=
  (.done true)

theorem initial_region_07 (x : Bits) :
    x 7 = true → x 5 = false → x 1 = false → x 2 = false → x 4 = false →
    evaluate x initialPart07 = target x := by
  intro h7 h5 h1 h2 h4
  unfold initialPart07
  change true = target x
  simp_all [target]

def initialPart08 : Plan :=
  (.ask 9 (.done true) (.ask 12 (.done false) (.done true)))

theorem initial_region_08 (x : Bits) :
    x 7 = true → x 5 = false → x 1 = false → x 2 = false → x 4 = true → x 6 = false →
    evaluate x initialPart08 = target x := by
  intro h7 h5 h1 h2 h4 h6
  unfold initialPart08
  refine split_correct x 9 ?_ ?_
  · intro h9
    change true = target x
    simp_all [target]
  · intro h9
    refine split_correct x 12 ?_ ?_
    · intro h12
      change false = target x
      simp_all [target]
    · intro h12
      change true = target x
      simp_all [target]

def initialPart09 : Plan :=
  (.ask 12 (.ask 8 (.ask 9 (.done true) (.done false)) (.done false)) (.done true))

theorem initial_region_09 (x : Bits) :
    x 7 = true → x 5 = false → x 1 = false → x 2 = false → x 4 = true → x 6 = true → x 3 = false →
    evaluate x initialPart09 = target x := by
  intro h7 h5 h1 h2 h4 h6 h3
  unfold initialPart09
  refine split_correct x 12 ?_ ?_
  · intro h12
    refine split_correct x 8 ?_ ?_
    · intro h8
      refine split_correct x 9 ?_ ?_
      · intro h9
        change true = target x
        simp_all [target]
      · intro h9
        change false = target x
        simp_all [target]
    · intro h8
      change false = target x
      simp_all [target]
  · intro h12
    change true = target x
    simp_all [target]

def initialPart10 : Plan :=
  (.done false)

theorem initial_region_10 (x : Bits) :
    x 7 = true → x 5 = false → x 1 = false → x 2 = false → x 4 = true → x 6 = true → x 3 = true →
    evaluate x initialPart10 = target x := by
  intro h7 h5 h1 h2 h4 h6 h3
  unfold initialPart10
  change false = target x
  simp_all [target]

def initialPart11 : Plan :=
  (.done true)

theorem initial_region_11 (x : Bits) :
    x 7 = true → x 5 = false → x 1 = false → x 2 = true → x 10 = false → x 4 = false →
    evaluate x initialPart11 = target x := by
  intro h7 h5 h1 h2 h10 h4
  unfold initialPart11
  change true = target x
  simp_all [target]

def initialPart12 : Plan :=
  (.done true)

theorem initial_region_12 (x : Bits) :
    x 7 = true → x 5 = false → x 1 = false → x 2 = true → x 10 = false → x 4 = true → x 11 = false → x 6 = false →
    evaluate x initialPart12 = target x := by
  intro h7 h5 h1 h2 h10 h4 h11 h6
  unfold initialPart12
  change true = target x
  simp_all [target]

def initialPart13 : Plan :=
  (.ask 3 (.ask 8 (.done true) (.ask 12 (.done false) (.done true))) (.done false))

theorem initial_region_13 (x : Bits) :
    x 7 = true → x 5 = false → x 1 = false → x 2 = true → x 10 = false → x 4 = true → x 11 = false → x 6 = true →
    evaluate x initialPart13 = target x := by
  intro h7 h5 h1 h2 h10 h4 h11 h6
  unfold initialPart13
  refine split_correct x 3 ?_ ?_
  · intro h3
    refine split_correct x 8 ?_ ?_
    · intro h8
      change true = target x
      simp_all [target]
    · intro h8
      refine split_correct x 12 ?_ ?_
      · intro h12
        change false = target x
        simp_all [target]
      · intro h12
        change true = target x
        simp_all [target]
  · intro h3
    change false = target x
    simp_all [target]

def initialPart14 : Plan :=
  (.done false)

theorem initial_region_14 (x : Bits) :
    x 7 = true → x 5 = false → x 1 = false → x 2 = true → x 10 = false → x 4 = true → x 11 = true →
    evaluate x initialPart14 = target x := by
  intro h7 h5 h1 h2 h10 h4 h11
  unfold initialPart14
  change false = target x
  simp_all [target]

def initialPart15 : Plan :=
  (.done false)

theorem initial_region_15 (x : Bits) :
    x 7 = true → x 5 = false → x 1 = false → x 2 = true → x 10 = true →
    evaluate x initialPart15 = target x := by
  intro h7 h5 h1 h2 h10
  unfold initialPart15
  change false = target x
  simp_all [target]

def initialPart16 : Plan :=
  (.done false)

theorem initial_region_16 (x : Bits) :
    x 7 = true → x 5 = false → x 1 = true →
    evaluate x initialPart16 = target x := by
  intro h7 h5 h1
  unfold initialPart16
  change false = target x
  simp_all [target]

def initialPart17 : Plan :=
  (.done true)

theorem initial_region_17 (x : Bits) :
    x 7 = true → x 5 = true → x 6 = false → x 9 = false → x 2 = false →
    evaluate x initialPart17 = target x := by
  intro h7 h5 h6 h9 h2
  unfold initialPart17
  change true = target x
  simp_all [target]

def initialPart18 : Plan :=
  (.ask 10 (.ask 4 (.done true) (.ask 11 (.done true) (.done false))) (.done false))

theorem initial_region_18 (x : Bits) :
    x 7 = true → x 5 = true → x 6 = false → x 9 = false → x 2 = true →
    evaluate x initialPart18 = target x := by
  intro h7 h5 h6 h9 h2
  unfold initialPart18
  refine split_correct x 10 ?_ ?_
  · intro h10
    refine split_correct x 4 ?_ ?_
    · intro h4
      change true = target x
      simp_all [target]
    · intro h4
      refine split_correct x 11 ?_ ?_
      · intro h11
        change true = target x
        simp_all [target]
      · intro h11
        change false = target x
        simp_all [target]
  · intro h10
    change false = target x
    simp_all [target]

def initialPart19 : Plan :=
  (.done false)

theorem initial_region_19 (x : Bits) :
    x 7 = true → x 5 = true → x 6 = false → x 9 = true →
    evaluate x initialPart19 = target x := by
  intro h7 h5 h6 h9
  unfold initialPart19
  change false = target x
  simp_all [target]

def initialPart20 : Plan :=
  (.done false)

theorem initial_region_20 (x : Bits) :
    x 7 = true → x 5 = true → x 6 = true → x 1 = false →
    evaluate x initialPart20 = target x := by
  intro h7 h5 h6 h1
  unfold initialPart20
  change false = target x
  simp_all [target]

def initialPart21 : Plan :=
  (.ask 9 (.ask 2 (.done true) (.ask 10 (.done true) (.done false))) (.done false))

theorem initial_region_21 (x : Bits) :
    x 7 = true → x 5 = true → x 6 = true → x 1 = true → x 4 = false →
    evaluate x initialPart21 = target x := by
  intro h7 h5 h6 h1 h4
  unfold initialPart21
  refine split_correct x 9 ?_ ?_
  · intro h9
    refine split_correct x 2 ?_ ?_
    · intro h2
      change true = target x
      simp_all [target]
    · intro h2
      refine split_correct x 10 ?_ ?_
      · intro h10
        change true = target x
        simp_all [target]
      · intro h10
        change false = target x
        simp_all [target]
  · intro h9
    change false = target x
    simp_all [target]

def initialPart22 : Plan :=
  (.ask 12 (.ask 8 (.ask 9 (.done true) (.done false)) (.done false)) (.done true))

theorem initial_region_22 (x : Bits) :
    x 7 = true → x 5 = true → x 6 = true → x 1 = true → x 4 = true → x 3 = false → x 2 = false →
    evaluate x initialPart22 = target x := by
  intro h7 h5 h6 h1 h4 h3 h2
  unfold initialPart22
  refine split_correct x 12 ?_ ?_
  · intro h12
    refine split_correct x 8 ?_ ?_
    · intro h8
      refine split_correct x 9 ?_ ?_
      · intro h9
        change true = target x
        simp_all [target]
      · intro h9
        change false = target x
        simp_all [target]
    · intro h8
      change false = target x
      simp_all [target]
  · intro h12
    change true = target x
    simp_all [target]

def initialPart23 : Plan :=
  (.ask 11 (.ask 8 (.done true) (.ask 12 (.done false) (.done true))) (.done false))

theorem initial_region_23 (x : Bits) :
    x 7 = true → x 5 = true → x 6 = true → x 1 = true → x 4 = true → x 3 = false → x 2 = true → x 10 = false →
    evaluate x initialPart23 = target x := by
  intro h7 h5 h6 h1 h4 h3 h2 h10
  unfold initialPart23
  refine split_correct x 11 ?_ ?_
  · intro h11
    refine split_correct x 8 ?_ ?_
    · intro h8
      change true = target x
      simp_all [target]
    · intro h8
      refine split_correct x 12 ?_ ?_
      · intro h12
        change false = target x
        simp_all [target]
      · intro h12
        change true = target x
        simp_all [target]
  · intro h11
    change false = target x
    simp_all [target]

def initialPart24 : Plan :=
  (.done false)

theorem initial_region_24 (x : Bits) :
    x 7 = true → x 5 = true → x 6 = true → x 1 = true → x 4 = true → x 3 = false → x 2 = true → x 10 = true →
    evaluate x initialPart24 = target x := by
  intro h7 h5 h6 h1 h4 h3 h2 h10
  unfold initialPart24
  change false = target x
  simp_all [target]

def initialPart25 : Plan :=
  (.done false)

theorem initial_region_25 (x : Bits) :
    x 7 = true → x 5 = true → x 6 = true → x 1 = true → x 4 = true → x 3 = true →
    evaluate x initialPart25 = target x := by
  intro h7 h5 h6 h1 h4 h3
  unfold initialPart25
  change false = target x
  simp_all [target]

def initial : Plan :=
  (.ask 7 (.ask 9 (.ask 4 (.ask 1 initialPart01 initialPart02) (.ask 2 initialPart03 (.ask 6 initialPart04 initialPart05))) initialPart06) (.ask 5 (.ask 1 (.ask 2 (.ask 4 initialPart07 (.ask 6 initialPart08 (.ask 3 initialPart09 initialPart10))) (.ask 10 (.ask 4 initialPart11 (.ask 11 (.ask 6 initialPart12 initialPart13) initialPart14)) initialPart15)) initialPart16) (.ask 6 (.ask 9 (.ask 2 initialPart17 initialPart18) initialPart19) (.ask 1 initialPart20 (.ask 4 initialPart21 (.ask 3 (.ask 2 initialPart22 (.ask 10 initialPart23 initialPart24)) initialPart25))))))

theorem initial_correct (x : Bits) : evaluate x initial = target x := by
  unfold initial
  refine split_correct x 7 ?_ ?_
  · intro h7
    refine split_correct x 9 ?_ ?_
    · intro h9
      refine split_correct x 4 ?_ ?_
      · intro h4
        refine split_correct x 1 ?_ ?_
        · intro h1
          exact initial_region_01 x h7 h9 h4 h1
        · intro h1
          exact initial_region_02 x h7 h9 h4 h1
      · intro h4
        refine split_correct x 2 ?_ ?_
        · intro h2
          exact initial_region_03 x h7 h9 h4 h2
        · intro h2
          refine split_correct x 6 ?_ ?_
          · intro h6
            exact initial_region_04 x h7 h9 h4 h2 h6
          · intro h6
            exact initial_region_05 x h7 h9 h4 h2 h6
    · intro h9
      exact initial_region_06 x h7 h9
  · intro h7
    refine split_correct x 5 ?_ ?_
    · intro h5
      refine split_correct x 1 ?_ ?_
      · intro h1
        refine split_correct x 2 ?_ ?_
        · intro h2
          refine split_correct x 4 ?_ ?_
          · intro h4
            exact initial_region_07 x h7 h5 h1 h2 h4
          · intro h4
            refine split_correct x 6 ?_ ?_
            · intro h6
              exact initial_region_08 x h7 h5 h1 h2 h4 h6
            · intro h6
              refine split_correct x 3 ?_ ?_
              · intro h3
                exact initial_region_09 x h7 h5 h1 h2 h4 h6 h3
              · intro h3
                exact initial_region_10 x h7 h5 h1 h2 h4 h6 h3
        · intro h2
          refine split_correct x 10 ?_ ?_
          · intro h10
            refine split_correct x 4 ?_ ?_
            · intro h4
              exact initial_region_11 x h7 h5 h1 h2 h10 h4
            · intro h4
              refine split_correct x 11 ?_ ?_
              · intro h11
                refine split_correct x 6 ?_ ?_
                · intro h6
                  exact initial_region_12 x h7 h5 h1 h2 h10 h4 h11 h6
                · intro h6
                  exact initial_region_13 x h7 h5 h1 h2 h10 h4 h11 h6
              · intro h11
                exact initial_region_14 x h7 h5 h1 h2 h10 h4 h11
          · intro h10
            exact initial_region_15 x h7 h5 h1 h2 h10
      · intro h1
        exact initial_region_16 x h7 h5 h1
    · intro h5
      refine split_correct x 6 ?_ ?_
      · intro h6
        refine split_correct x 9 ?_ ?_
        · intro h9
          refine split_correct x 2 ?_ ?_
          · intro h2
            exact initial_region_17 x h7 h5 h6 h9 h2
          · intro h2
            exact initial_region_18 x h7 h5 h6 h9 h2
        · intro h9
          exact initial_region_19 x h7 h5 h6 h9
      · intro h6
        refine split_correct x 1 ?_ ?_
        · intro h1
          exact initial_region_20 x h7 h5 h6 h1
        · intro h1
          refine split_correct x 4 ?_ ?_
          · intro h4
            exact initial_region_21 x h7 h5 h6 h1 h4
          · intro h4
            refine split_correct x 3 ?_ ?_
            · intro h3
              refine split_correct x 2 ?_ ?_
              · intro h2
                exact initial_region_22 x h7 h5 h6 h1 h4 h3 h2
              · intro h2
                refine split_correct x 10 ?_ ?_
                · intro h10
                  exact initial_region_23 x h7 h5 h6 h1 h4 h3 h2 h10
                · intro h10
                  exact initial_region_24 x h7 h5 h6 h1 h4 h3 h2 h10
            · intro h3
              exact initial_region_25 x h7 h5 h6 h1 h4 h3

def revisedPart01 : Plan :=
  (.done true)

theorem revised_region_01 (x : Bits) :
    x 5 = false → x 1 = false → x 7 = false → x 9 = false → x 4 = false →
    evaluate x revisedPart01 = target x := by
  intro h5 h1 h7 h9 h4
  unfold revisedPart01
  change true = target x
  simp_all [target]

def revisedPart02 : Plan :=
  (.ask 2 (.done false) (.ask 6 (.ask 11 (.done true) (.done false)) (.done false)))

theorem revised_region_02 (x : Bits) :
    x 5 = false → x 1 = false → x 7 = false → x 9 = false → x 4 = true →
    evaluate x revisedPart02 = target x := by
  intro h5 h1 h7 h9 h4
  unfold revisedPart02
  refine split_correct x 2 ?_ ?_
  · intro h2
    change false = target x
    simp_all [target]
  · intro h2
    refine split_correct x 6 ?_ ?_
    · intro h6
      refine split_correct x 11 ?_ ?_
      · intro h11
        change true = target x
        simp_all [target]
      · intro h11
        change false = target x
        simp_all [target]
    · intro h6
      change false = target x
      simp_all [target]

def revisedPart03 : Plan :=
  (.done false)

theorem revised_region_03 (x : Bits) :
    x 5 = false → x 1 = false → x 7 = false → x 9 = true →
    evaluate x revisedPart03 = target x := by
  intro h5 h1 h7 h9
  unfold revisedPart03
  change false = target x
  simp_all [target]

def revisedPart04 : Plan :=
  (.done true)

theorem revised_region_04 (x : Bits) :
    x 5 = false → x 1 = false → x 7 = true → x 2 = false → x 4 = false →
    evaluate x revisedPart04 = target x := by
  intro h5 h1 h7 h2 h4
  unfold revisedPart04
  change true = target x
  simp_all [target]

def revisedPart05 : Plan :=
  (.ask 9 (.done true) (.ask 12 (.done false) (.done true)))

theorem revised_region_05 (x : Bits) :
    x 5 = false → x 1 = false → x 7 = true → x 2 = false → x 4 = true → x 6 = false →
    evaluate x revisedPart05 = target x := by
  intro h5 h1 h7 h2 h4 h6
  unfold revisedPart05
  refine split_correct x 9 ?_ ?_
  · intro h9
    change true = target x
    simp_all [target]
  · intro h9
    refine split_correct x 12 ?_ ?_
    · intro h12
      change false = target x
      simp_all [target]
    · intro h12
      change true = target x
      simp_all [target]

def revisedPart06 : Plan :=
  (.ask 12 (.ask 8 (.ask 9 (.done true) (.done false)) (.done false)) (.done true))

theorem revised_region_06 (x : Bits) :
    x 5 = false → x 1 = false → x 7 = true → x 2 = false → x 4 = true → x 6 = true → x 3 = false →
    evaluate x revisedPart06 = target x := by
  intro h5 h1 h7 h2 h4 h6 h3
  unfold revisedPart06
  refine split_correct x 12 ?_ ?_
  · intro h12
    refine split_correct x 8 ?_ ?_
    · intro h8
      refine split_correct x 9 ?_ ?_
      · intro h9
        change true = target x
        simp_all [target]
      · intro h9
        change false = target x
        simp_all [target]
    · intro h8
      change false = target x
      simp_all [target]
  · intro h12
    change true = target x
    simp_all [target]

def revisedPart07 : Plan :=
  (.done false)

theorem revised_region_07 (x : Bits) :
    x 5 = false → x 1 = false → x 7 = true → x 2 = false → x 4 = true → x 6 = true → x 3 = true →
    evaluate x revisedPart07 = target x := by
  intro h5 h1 h7 h2 h4 h6 h3
  unfold revisedPart07
  change false = target x
  simp_all [target]

def revisedPart08 : Plan :=
  (.done true)

theorem revised_region_08 (x : Bits) :
    x 5 = false → x 1 = false → x 7 = true → x 2 = true → x 10 = false → x 4 = false →
    evaluate x revisedPart08 = target x := by
  intro h5 h1 h7 h2 h10 h4
  unfold revisedPart08
  change true = target x
  simp_all [target]

def revisedPart09 : Plan :=
  (.done true)

theorem revised_region_09 (x : Bits) :
    x 5 = false → x 1 = false → x 7 = true → x 2 = true → x 10 = false → x 4 = true → x 11 = false → x 6 = false →
    evaluate x revisedPart09 = target x := by
  intro h5 h1 h7 h2 h10 h4 h11 h6
  unfold revisedPart09
  change true = target x
  simp_all [target]

def revisedPart10 : Plan :=
  (.ask 3 (.ask 8 (.done true) (.ask 12 (.done false) (.done true))) (.done false))

theorem revised_region_10 (x : Bits) :
    x 5 = false → x 1 = false → x 7 = true → x 2 = true → x 10 = false → x 4 = true → x 11 = false → x 6 = true →
    evaluate x revisedPart10 = target x := by
  intro h5 h1 h7 h2 h10 h4 h11 h6
  unfold revisedPart10
  refine split_correct x 3 ?_ ?_
  · intro h3
    refine split_correct x 8 ?_ ?_
    · intro h8
      change true = target x
      simp_all [target]
    · intro h8
      refine split_correct x 12 ?_ ?_
      · intro h12
        change false = target x
        simp_all [target]
      · intro h12
        change true = target x
        simp_all [target]
  · intro h3
    change false = target x
    simp_all [target]

def revisedPart11 : Plan :=
  (.done false)

theorem revised_region_11 (x : Bits) :
    x 5 = false → x 1 = false → x 7 = true → x 2 = true → x 10 = false → x 4 = true → x 11 = true →
    evaluate x revisedPart11 = target x := by
  intro h5 h1 h7 h2 h10 h4 h11
  unfold revisedPart11
  change false = target x
  simp_all [target]

def revisedPart12 : Plan :=
  (.done false)

theorem revised_region_12 (x : Bits) :
    x 5 = false → x 1 = false → x 7 = true → x 2 = true → x 10 = true →
    evaluate x revisedPart12 = target x := by
  intro h5 h1 h7 h2 h10
  unfold revisedPart12
  change false = target x
  simp_all [target]

def revisedPart13 : Plan :=
  (.done false)

theorem revised_region_13 (x : Bits) :
    x 5 = false → x 1 = true →
    evaluate x revisedPart13 = target x := by
  intro h5 h1
  unfold revisedPart13
  change false = target x
  simp_all [target]

def revisedPart14 : Plan :=
  (.ask 4 (.done true) (.ask 2 (.done false) (.ask 11 (.done true) (.done false))))

theorem revised_region_14 (x : Bits) :
    x 5 = true → x 6 = false → x 9 = false → x 7 = false →
    evaluate x revisedPart14 = target x := by
  intro h5 h6 h9 h7
  unfold revisedPart14
  refine split_correct x 4 ?_ ?_
  · intro h4
    change true = target x
    simp_all [target]
  · intro h4
    refine split_correct x 2 ?_ ?_
    · intro h2
      change false = target x
      simp_all [target]
    · intro h2
      refine split_correct x 11 ?_ ?_
      · intro h11
        change true = target x
        simp_all [target]
      · intro h11
        change false = target x
        simp_all [target]

def revisedPart15 : Plan :=
  (.done true)

theorem revised_region_15 (x : Bits) :
    x 5 = true → x 6 = false → x 9 = false → x 7 = true → x 2 = false →
    evaluate x revisedPart15 = target x := by
  intro h5 h6 h9 h7 h2
  unfold revisedPart15
  change true = target x
  simp_all [target]

def revisedPart16 : Plan :=
  (.ask 10 (.ask 4 (.done true) (.ask 11 (.done true) (.done false))) (.done false))

theorem revised_region_16 (x : Bits) :
    x 5 = true → x 6 = false → x 9 = false → x 7 = true → x 2 = true →
    evaluate x revisedPart16 = target x := by
  intro h5 h6 h9 h7 h2
  unfold revisedPart16
  refine split_correct x 10 ?_ ?_
  · intro h10
    refine split_correct x 4 ?_ ?_
    · intro h4
      change true = target x
      simp_all [target]
    · intro h4
      refine split_correct x 11 ?_ ?_
      · intro h11
        change true = target x
        simp_all [target]
      · intro h11
        change false = target x
        simp_all [target]
  · intro h10
    change false = target x
    simp_all [target]

def revisedPart17 : Plan :=
  (.done false)

theorem revised_region_17 (x : Bits) :
    x 5 = true → x 6 = false → x 9 = true →
    evaluate x revisedPart17 = target x := by
  intro h5 h6 h9
  unfold revisedPart17
  change false = target x
  simp_all [target]

def revisedPart18 : Plan :=
  (.done false)

theorem revised_region_18 (x : Bits) :
    x 5 = true → x 6 = true → x 1 = false →
    evaluate x revisedPart18 = target x := by
  intro h5 h6 h1
  unfold revisedPart18
  change false = target x
  simp_all [target]

def revisedPart19 : Plan :=
  (.ask 2 (.done true) (.ask 7 (.done true) (.ask 10 (.done true) (.done false))))

theorem revised_region_19 (x : Bits) :
    x 5 = true → x 6 = true → x 1 = true → x 4 = false → x 9 = false →
    evaluate x revisedPart19 = target x := by
  intro h5 h6 h1 h4 h9
  unfold revisedPart19
  refine split_correct x 2 ?_ ?_
  · intro h2
    change true = target x
    simp_all [target]
  · intro h2
    refine split_correct x 7 ?_ ?_
    · intro h7
      change true = target x
      simp_all [target]
    · intro h7
      refine split_correct x 10 ?_ ?_
      · intro h10
        change true = target x
        simp_all [target]
      · intro h10
        change false = target x
        simp_all [target]

def revisedPart20 : Plan :=
  (.done false)

theorem revised_region_20 (x : Bits) :
    x 5 = true → x 6 = true → x 1 = true → x 4 = false → x 9 = true →
    evaluate x revisedPart20 = target x := by
  intro h5 h6 h1 h4 h9
  unfold revisedPart20
  change false = target x
  simp_all [target]

def revisedPart21 : Plan :=
  (.done false)

theorem revised_region_21 (x : Bits) :
    x 5 = true → x 6 = true → x 1 = true → x 4 = true → x 7 = false →
    evaluate x revisedPart21 = target x := by
  intro h5 h6 h1 h4 h7
  unfold revisedPart21
  change false = target x
  cases h9 : x 9 <;> simp_all [target]

def revisedPart22 : Plan :=
  (.ask 12 (.ask 8 (.ask 9 (.done true) (.done false)) (.done false)) (.done true))

theorem revised_region_22 (x : Bits) :
    x 5 = true → x 6 = true → x 1 = true → x 4 = true → x 7 = true → x 3 = false → x 2 = false →
    evaluate x revisedPart22 = target x := by
  intro h5 h6 h1 h4 h7 h3 h2
  unfold revisedPart22
  refine split_correct x 12 ?_ ?_
  · intro h12
    refine split_correct x 8 ?_ ?_
    · intro h8
      refine split_correct x 9 ?_ ?_
      · intro h9
        change true = target x
        simp_all [target]
      · intro h9
        change false = target x
        simp_all [target]
    · intro h8
      change false = target x
      simp_all [target]
  · intro h12
    change true = target x
    simp_all [target]

def revisedPart23 : Plan :=
  (.ask 11 (.ask 8 (.done true) (.ask 12 (.done false) (.done true))) (.done false))

theorem revised_region_23 (x : Bits) :
    x 5 = true → x 6 = true → x 1 = true → x 4 = true → x 7 = true → x 3 = false → x 2 = true → x 10 = false →
    evaluate x revisedPart23 = target x := by
  intro h5 h6 h1 h4 h7 h3 h2 h10
  unfold revisedPart23
  refine split_correct x 11 ?_ ?_
  · intro h11
    refine split_correct x 8 ?_ ?_
    · intro h8
      change true = target x
      simp_all [target]
    · intro h8
      refine split_correct x 12 ?_ ?_
      · intro h12
        change false = target x
        simp_all [target]
      · intro h12
        change true = target x
        simp_all [target]
  · intro h11
    change false = target x
    simp_all [target]

def revisedPart24 : Plan :=
  (.done false)

theorem revised_region_24 (x : Bits) :
    x 5 = true → x 6 = true → x 1 = true → x 4 = true → x 7 = true → x 3 = false → x 2 = true → x 10 = true →
    evaluate x revisedPart24 = target x := by
  intro h5 h6 h1 h4 h7 h3 h2 h10
  unfold revisedPart24
  change false = target x
  simp_all [target]

def revisedPart25 : Plan :=
  (.done false)

theorem revised_region_25 (x : Bits) :
    x 5 = true → x 6 = true → x 1 = true → x 4 = true → x 7 = true → x 3 = true →
    evaluate x revisedPart25 = target x := by
  intro h5 h6 h1 h4 h7 h3
  unfold revisedPart25
  change false = target x
  simp_all [target]

def revised : Plan :=
  (.ask 5 (.ask 1 (.ask 7 (.ask 9 (.ask 4 revisedPart01 revisedPart02) revisedPart03) (.ask 2 (.ask 4 revisedPart04 (.ask 6 revisedPart05 (.ask 3 revisedPart06 revisedPart07))) (.ask 10 (.ask 4 revisedPart08 (.ask 11 (.ask 6 revisedPart09 revisedPart10) revisedPart11)) revisedPart12))) revisedPart13) (.ask 6 (.ask 9 (.ask 7 revisedPart14 (.ask 2 revisedPart15 revisedPart16)) revisedPart17) (.ask 1 revisedPart18 (.ask 4 (.ask 9 revisedPart19 revisedPart20) (.ask 7 revisedPart21 (.ask 3 (.ask 2 revisedPart22 (.ask 10 revisedPart23 revisedPart24)) revisedPart25))))))

theorem revised_correct (x : Bits) : evaluate x revised = target x := by
  unfold revised
  refine split_correct x 5 ?_ ?_
  · intro h5
    refine split_correct x 1 ?_ ?_
    · intro h1
      refine split_correct x 7 ?_ ?_
      · intro h7
        refine split_correct x 9 ?_ ?_
        · intro h9
          refine split_correct x 4 ?_ ?_
          · intro h4
            exact revised_region_01 x h5 h1 h7 h9 h4
          · intro h4
            exact revised_region_02 x h5 h1 h7 h9 h4
        · intro h9
          exact revised_region_03 x h5 h1 h7 h9
      · intro h7
        refine split_correct x 2 ?_ ?_
        · intro h2
          refine split_correct x 4 ?_ ?_
          · intro h4
            exact revised_region_04 x h5 h1 h7 h2 h4
          · intro h4
            refine split_correct x 6 ?_ ?_
            · intro h6
              exact revised_region_05 x h5 h1 h7 h2 h4 h6
            · intro h6
              refine split_correct x 3 ?_ ?_
              · intro h3
                exact revised_region_06 x h5 h1 h7 h2 h4 h6 h3
              · intro h3
                exact revised_region_07 x h5 h1 h7 h2 h4 h6 h3
        · intro h2
          refine split_correct x 10 ?_ ?_
          · intro h10
            refine split_correct x 4 ?_ ?_
            · intro h4
              exact revised_region_08 x h5 h1 h7 h2 h10 h4
            · intro h4
              refine split_correct x 11 ?_ ?_
              · intro h11
                refine split_correct x 6 ?_ ?_
                · intro h6
                  exact revised_region_09 x h5 h1 h7 h2 h10 h4 h11 h6
                · intro h6
                  exact revised_region_10 x h5 h1 h7 h2 h10 h4 h11 h6
              · intro h11
                exact revised_region_11 x h5 h1 h7 h2 h10 h4 h11
          · intro h10
            exact revised_region_12 x h5 h1 h7 h2 h10
    · intro h1
      exact revised_region_13 x h5 h1
  · intro h5
    refine split_correct x 6 ?_ ?_
    · intro h6
      refine split_correct x 9 ?_ ?_
      · intro h9
        refine split_correct x 7 ?_ ?_
        · intro h7
          exact revised_region_14 x h5 h6 h9 h7
        · intro h7
          refine split_correct x 2 ?_ ?_
          · intro h2
            exact revised_region_15 x h5 h6 h9 h7 h2
          · intro h2
            exact revised_region_16 x h5 h6 h9 h7 h2
      · intro h9
        exact revised_region_17 x h5 h6 h9
    · intro h6
      refine split_correct x 1 ?_ ?_
      · intro h1
        exact revised_region_18 x h5 h6 h1
      · intro h1
        refine split_correct x 4 ?_ ?_
        · intro h4
          refine split_correct x 9 ?_ ?_
          · intro h9
            exact revised_region_19 x h5 h6 h1 h4 h9
          · intro h9
            exact revised_region_20 x h5 h6 h1 h4 h9
        · intro h4
          refine split_correct x 7 ?_ ?_
          · intro h7
            exact revised_region_21 x h5 h6 h1 h4 h7
          · intro h7
            refine split_correct x 3 ?_ ?_
            · intro h3
              refine split_correct x 2 ?_ ?_
              · intro h2
                exact revised_region_22 x h5 h6 h1 h4 h7 h3 h2
              · intro h2
                refine split_correct x 10 ?_ ?_
                · intro h10
                  exact revised_region_23 x h5 h6 h1 h4 h7 h3 h2 h10
                · intro h10
                  exact revised_region_24 x h5 h6 h1 h4 h7 h3 h2 h10
            · intro h3
              exact revised_region_25 x h5 h6 h1 h4 h7 h3

theorem same_answers (x : Bits) : evaluate x initial = evaluate x revised :=
  (initial_correct x).trans (revised_correct x).symm

def word (onBits : List Nat) : Bits := fun i => decide (i ∈ onBits)
def gain : Bits := word [1,2,4]
def loss : Bits := word [1,5,6,9]
def longPath : Bits := word [2,4,6,7,8]
def total (p : Plan) := charges (fun _ => true) p 12
def reads (i : Nat) (p : Plan) := charges (fun j => decide (j = i)) p 12

theorem initial_fresh : fresh initial [] = true := by decide
theorem revised_fresh : fresh revised [] = true := by decide

theorem initial_peak : depth initial = 11 ∧ probes longPath initial = 11 := by decide
theorem revised_peak : depth revised = 11 ∧ probes longPath revised = 11 := by decide

theorem global_bound (x : Bits) : probes x initial ≤ 11 ∧ probes x revised ≤ 11 := by
  exact ⟨Nat.le_trans (probes_le_depth x initial) (Nat.le_of_eq initial_peak.1),
    Nat.le_trans (probes_le_depth x revised) (Nat.le_of_eq revised_peak.1)⟩

theorem complete_cubes : volume initial 12 = 4096 ∧ volume revised 12 = 4096 := by
  exact ⟨volume_at_depth initial 12 (by decide), volume_at_depth revised 12 (by decide)⟩

theorem acceptance : accepted initial 12 = 900 ∧ accepted revised 12 = 900 := by decide

theorem initial_total : total initial = 17320 := by decide
theorem revised_total : total revised = 16872 := by decide

theorem saved : total revised + 448 = total initial := by
  rw [initial_total, revised_total]

theorem selected : optional total 3856 4096 initial (some revised) = revised := by
  rw [room total initial revised 3856 4096 (by decide)]
  apply prefer_strict
  rw [initial_total, revised_total]
  decide

theorem no_room : optional total 4096 4096 initial (some revised) = initial :=
  exhausted total initial 4096 4096 (some revised) (Nat.le_refl _)

theorem guaranteed (used limit : Nat) :
    correct (optional total used limit initial (some revised)) := by
  apply protects_answer
  · exact initial_correct
  · intro q h
    cases h
    exact revised_correct

theorem cheaper_word : probes gain initial = 8 ∧ probes gain revised = 2 := by decide
theorem dearer_word : probes loss initial = 2 ∧ probes loss revised = 5 := by decide

theorem no_pointwise_order :
    (¬ ∀ x, probes x initial ≤ probes x revised) ∧
    (¬ ∀ x, probes x revised ≤ probes x initial) := by
  constructor
  · intro h
    have k := h gain
    rw [cheaper_word.1, cheaper_word.2] at k
    omega
  · intro h
    have k := h loss
    rw [dearer_word.1, dearer_word.2] at k
    omega

theorem initial_fifth : reads 5 initial = 2592 := by decide
theorem revised_fifth : reads 5 revised = 4096 := by decide
theorem seventh_trade : reads 7 initial = 4096 ∧ reads 7 revised = 1856 := by decide

/- A read costs u units, with p additional units for each read of bit 5.
   The uniform-input advantage reverses precisely above p/u = 14/47
   for u positive. Statements below avoid dividing by zero. -/
def bill (unitCost premium : Nat) (t : Plan) :=
  unitCost * total t + premium * reads 5 t

theorem premium_gain (rate p : Nat) :
    bill rate p revised < bill rate p initial ↔ 47 * p < 14 * rate := by
  unfold bill
  rw [initial_total, revised_total, initial_fifth, revised_fifth]
  omega

theorem premium_tie (rate p : Nat) :
    bill rate p revised = bill rate p initial ↔ 47 * p = 14 * rate := by
  unfold bill
  rw [initial_total, revised_total, initial_fifth, revised_fifth]
  omega

theorem premium_loss (rate p : Nat) :
    bill rate p initial < bill rate p revised ↔ 14 * rate < 47 * p := by
  unfold bill
  rw [initial_total, revised_total, initial_fifth, revised_fifth]
  omega

theorem boundary_retains : prefer (bill 47 14) initial revised = initial := by
  exact prefer_stable _ _ _ (Nat.le_of_eq ((premium_tie 47 14).mpr (by decide)).symm)

theorem cheap_coordinate : prefer (bill 4 1) initial revised = revised :=
  prefer_strict _ _ _ ((premium_gain 4 1).mpr (by decide))

theorem expensive_coordinate : prefer (bill 3 1) initial revised = initial :=
  prefer_stable _ _ _ (Nat.le_of_lt ((premium_loss 3 1).mpr (by decide)))

/- A model in which setup and reads have a common unit. One replay
   covers the full cube once. No conversion to wall time is assumed. -/
def pay (setup repeats : Nat) (t : Plan) := setup + repeats * total t

theorem amortization (fee n : Nat) :
    pay fee n revised < pay 0 n initial ↔ fee < 448 * n := by
  unfold pay
  rw [initial_total, revised_total]
  omega

theorem setup_boundary (n : Nat) : pay (448 * n) n revised = pay 0 n initial := by
  unfold pay
  rw [initial_total, revised_total]
  omega

theorem illustrative_charge (n : Nat) :
    pay (27944 - 13462) n revised < pay 0 n initial ↔ 33 ≤ n := by
  rw [amortization]
  omega

end FactorPNP325

#print axioms FactorPNP325.split_correct
#print axioms FactorPNP325.probes_le_depth
#print axioms FactorPNP325.volume_at_depth
#print axioms FactorPNP325.prefer_strict
#print axioms FactorPNP325.prefer_stable
#print axioms FactorPNP325.prefer_score
#print axioms FactorPNP325.prefer_correct
#print axioms FactorPNP325.prefer_commutes_in_cost
#print axioms FactorPNP325.prefer_twice
#print axioms FactorPNP325.prefer_sequence
#print axioms FactorPNP325.exhausted
#print axioms FactorPNP325.incomplete
#print axioms FactorPNP325.room
#print axioms FactorPNP325.protects_cost
#print axioms FactorPNP325.protects_answer
#print axioms FactorPNP325.savings_iff
#print axioms FactorPNP325.cap_monotone
#print axioms FactorPNP325.fits_remaining
#print axioms FactorPNP325.reserve_one
#print axioms FactorPNP325.initial_region_01
#print axioms FactorPNP325.initial_region_02
#print axioms FactorPNP325.initial_region_03
#print axioms FactorPNP325.initial_region_04
#print axioms FactorPNP325.initial_region_05
#print axioms FactorPNP325.initial_region_06
#print axioms FactorPNP325.initial_region_07
#print axioms FactorPNP325.initial_region_08
#print axioms FactorPNP325.initial_region_09
#print axioms FactorPNP325.initial_region_10
#print axioms FactorPNP325.initial_region_11
#print axioms FactorPNP325.initial_region_12
#print axioms FactorPNP325.initial_region_13
#print axioms FactorPNP325.initial_region_14
#print axioms FactorPNP325.initial_region_15
#print axioms FactorPNP325.initial_region_16
#print axioms FactorPNP325.initial_region_17
#print axioms FactorPNP325.initial_region_18
#print axioms FactorPNP325.initial_region_19
#print axioms FactorPNP325.initial_region_20
#print axioms FactorPNP325.initial_region_21
#print axioms FactorPNP325.initial_region_22
#print axioms FactorPNP325.initial_region_23
#print axioms FactorPNP325.initial_region_24
#print axioms FactorPNP325.initial_region_25
#print axioms FactorPNP325.initial_correct
#print axioms FactorPNP325.revised_region_01
#print axioms FactorPNP325.revised_region_02
#print axioms FactorPNP325.revised_region_03
#print axioms FactorPNP325.revised_region_04
#print axioms FactorPNP325.revised_region_05
#print axioms FactorPNP325.revised_region_06
#print axioms FactorPNP325.revised_region_07
#print axioms FactorPNP325.revised_region_08
#print axioms FactorPNP325.revised_region_09
#print axioms FactorPNP325.revised_region_10
#print axioms FactorPNP325.revised_region_11
#print axioms FactorPNP325.revised_region_12
#print axioms FactorPNP325.revised_region_13
#print axioms FactorPNP325.revised_region_14
#print axioms FactorPNP325.revised_region_15
#print axioms FactorPNP325.revised_region_16
#print axioms FactorPNP325.revised_region_17
#print axioms FactorPNP325.revised_region_18
#print axioms FactorPNP325.revised_region_19
#print axioms FactorPNP325.revised_region_20
#print axioms FactorPNP325.revised_region_21
#print axioms FactorPNP325.revised_region_22
#print axioms FactorPNP325.revised_region_23
#print axioms FactorPNP325.revised_region_24
#print axioms FactorPNP325.revised_region_25
#print axioms FactorPNP325.revised_correct
#print axioms FactorPNP325.same_answers
#print axioms FactorPNP325.initial_fresh
#print axioms FactorPNP325.revised_fresh
#print axioms FactorPNP325.initial_peak
#print axioms FactorPNP325.revised_peak
#print axioms FactorPNP325.global_bound
#print axioms FactorPNP325.complete_cubes
#print axioms FactorPNP325.acceptance
#print axioms FactorPNP325.initial_total
#print axioms FactorPNP325.revised_total
#print axioms FactorPNP325.saved
#print axioms FactorPNP325.selected
#print axioms FactorPNP325.no_room
#print axioms FactorPNP325.guaranteed
#print axioms FactorPNP325.cheaper_word
#print axioms FactorPNP325.dearer_word
#print axioms FactorPNP325.no_pointwise_order
#print axioms FactorPNP325.initial_fifth
#print axioms FactorPNP325.revised_fifth
#print axioms FactorPNP325.seventh_trade
#print axioms FactorPNP325.premium_gain
#print axioms FactorPNP325.premium_tie
#print axioms FactorPNP325.premium_loss
#print axioms FactorPNP325.boundary_retains
#print axioms FactorPNP325.cheap_coordinate
#print axioms FactorPNP325.expensive_coordinate
#print axioms FactorPNP325.amortization
#print axioms FactorPNP325.setup_boundary
#print axioms FactorPNP325.illustrative_charge
