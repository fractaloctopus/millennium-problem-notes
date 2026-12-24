import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Max
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
mathematical specification for review. No axiom is added.
The universal inequality and the analytic implication remain proof obligations.
The conditional lemma below only converts the sign to a sum bound.
The appended proofs derive an identity and an equivalence, not the sign.
-/

noncomputable section
open Finset

namespace PrimeReserve

def primeOnly (i : ℕ) : ℝ :=
  if i.Prime then Real.log (i : ℝ) else 0

def reading (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Ioc 0 N, (a i - 1) / (2 * (i : ℝ))

def history (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ j ∈ range N, reading a j) / (N : ℝ)

def change (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  2 * (history a (2 * N) - history a N)

def total (a : ℕ → ℝ) (M : ℕ) : ℝ :=
  ∑ m ∈ Ioc 0 M, (m : ℝ) * change a (m ^ 4)

-- First formalization task. This identity needs no assumptions on a.
def finiteBridge : Prop :=
  ∀ (a : ℕ → ℝ) (N : ℕ), 0 < N →
    change a N =
      ∑ n ∈ Ico N (2 * N),
        (∑ i ∈ Ioc 0 n, (a i - 1)) / ((n : ℝ) * ((n : ℝ) + 1))

-- Main independent target. This definition is not a theorem.
def primeDoubling : Prop :=
  ∀ N : ℕ, 0 < N → history primeOnly (2 * N) < history primeOnly N

-- Alternative target. The signed total can have either sign along the way.
def boundedAbove (a : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ M : ℕ, total a M ≤ C

-- This conditional step assumes the main target explicitly.
theorem sign_suffices_for_boundedAbove (h : primeDoubling) :
    boundedAbove primeOnly := by
  refine ⟨0, ?_⟩
  intro M
  unfold primeDoubling at h
  unfold total
  refine Finset.sum_nonpos ?_
  intro m hm
  have hmpos : 0 < m := (Finset.mem_Ioc.mp hm).1
  have hp : 0 < m ^ 4 := pow_pos hmpos _
  have hneg : history primeOnly (2 * m ^ 4) - history primeOnly (m ^ 4) ≤ 0 :=
    sub_nonpos.mpr (h (m ^ 4) hp).le
  unfold change
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m)
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hneg)

end PrimeReserve

namespace PrimeReserve

theorem nextIndex (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Ioc 0 (n + 1), f i) = f (n + 1) + ∑ i ∈ Ioc 0 n, f i := by
  have h : Ioc 0 (n + 1) = insert (n + 1) (Ioc 0 n) := by
    ext i
    simp only [mem_insert, mem_Ioc]
    omega
  rw [h, sum_insert (by simp)]

theorem netWeight (a : ℕ → ℝ) (n : ℕ) :
    2 * ((n : ℝ) * reading a n - ∑ j ∈ range n, reading a j) =
      ∑ i ∈ Ioc 0 n, (a i - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have step : reading a (n + 1) =
        (a (n + 1) - 1) / (2 * ((n : ℝ) + 1)) + reading a n := by
      unfold reading
      rw [nextIndex, Nat.cast_add, Nat.cast_one]
    have cancel : 2 * ((n : ℝ) + 1) *
        ((a (n + 1) - 1) / (2 * ((n : ℝ) + 1))) = a (n + 1) - 1 :=
      mul_div_cancel₀ _ (by positivity)
    rw [step, sum_range_succ, nextIndex, Nat.cast_succ]
    calc
      _ = 2 * ((n : ℝ) * reading a n - ∑ j ∈ range n, reading a j) +
          2 * ((n : ℝ) + 1) *
            ((a (n + 1) - 1) / (2 * ((n : ℝ) + 1))) := by ring
      _ = _ := by rw [ih, cancel, add_comm]

theorem historyStep (a : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    2 * (history a (n + 1) - history a n) =
      (∑ i ∈ Ioc 0 n, (a i - 1)) / ((n : ℝ) * ((n : ℝ) + 1)) := by
  rw [← netWeight a n]
  unfold history
  rw [sum_range_succ, Nat.cast_add, Nat.cast_one]
  have h0 : (n : ℝ) ≠ 0 := by positivity
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

-- This statement has no prime-specific or zero-location hypothesis.
theorem finiteBridge_proof : finiteBridge := by
  unfold finiteBridge
  intro a N hN
  unfold change
  have hle : N ≤ 2 * N := by omega
  calc
    _ = 2 * (∑ n ∈ Ico N (2 * N), (history a (n + 1) - history a n)) := by
          rw [Finset.sum_Ico_sub (history a) hle]
    _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro n hn
          exact historyStep a (lt_of_lt_of_le hN (Finset.mem_Ico.mp hn).1)

-- Translate exactly from the weighted prime sum. Its sign is still a hypothesis.
theorem primeDoubling_iff_interval :
    primeDoubling ↔ ∀ N : ℕ, 0 < N →
      (∑ n ∈ Ico N (2 * N),
        (∑ i ∈ Ioc 0 n, (primeOnly i - 1)) / ((n : ℝ) * ((n : ℝ) + 1))) < 0 := by
  have hb := finiteBridge_proof
  unfold finiteBridge at hb
  unfold primeDoubling
  constructor
  · intro h N hN
    rw [← hb primeOnly N hN]
    unfold change
    exact mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr (h N hN))
  · intro h N hN
    have hneg := h N hN
    rw [← hb primeOnly N hN] at hneg
    unfold change at hneg
    linarith only [hneg]

end PrimeReserve

/-!
Prime endpoint criterion. All results here are about the prime-only weights of
the preceding bridge. The premise at every prime is left explicit.
-/
namespace PrimeReserve.Endpoint

def residual (n : ℕ) : ℝ := ∑ i ∈ Ioc 0 n, (primeOnly i - 1)
def score (c : ℝ) (n : ℕ) : ℝ := change primeOnly n + c / (n : ℝ)^2
def slope (c : ℝ) (n : ℕ) : ℝ :=
  2 * (n : ℝ) * ((n : ℝ)+1) * (score c (n+1) - score c n)
def riseAtComposites (c : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ n.Prime → slope c (n-1) ≤ slope c n

theorem residual_succ (n : ℕ) :
    residual (n+1) = primeOnly (n+1) - 1 + residual n := by
  exact nextIndex (fun i => primeOnly i - 1) n

theorem weight_nonneg (n : ℕ) : 0 ≤ primeOnly n := by
  unfold primeOnly
  split
  · next hp => exact Real.log_nonneg (by exact_mod_cast hp.one_le)
  · exact le_rfl

theorem shift {n : ℕ} (hn : 0 < n) :
    change primeOnly (n+1) - change primeOnly n =
      residual (2*n) / ((↑(2*n : ℕ) : ℝ) * (↑(2*n : ℕ) + 1)) +
      residual (2*n+1) / ((↑(2*n+1 : ℕ) : ℝ) * (↑(2*n+1 : ℕ) + 1)) -
      residual n / ((n : ℝ) * ((n : ℝ)+1)) := by
  unfold change residual
  rw [show 2*(n+1) = 2*n+1+1 by omega]
  rw [← historyStep primeOnly (show 0 < 2*n by omega),
      ← historyStep primeOnly (show 0 < 2*n+1 by omega), ← historyStep primeOnly hn]
  ring

theorem slope_algebra (c x y z w : ℝ) (hx : 0 < x) :
    2*x*(x+1)*(y/(2*x*(2*x+1)) + (w-1+y)/((2*x+1)*(2*x+1+1)) -
      z/(x*(x+1)) + c/(x+1)^2 - c/x^2) =
      y-2*z + x/(2*x+1)*(w-1) - 2*c*(1/x+1/(x+1)) := by
  field_simp
  ring

theorem slope_formula (c : ℝ) {n : ℕ} (hn : 0 < n) :
    slope c n = residual (2*n) - 2 * residual n +
      (n : ℝ) / (2*n+1) * (primeOnly (2*n+1) - 1) -
      2*c*(1/(n : ℝ) + 1/((n : ℝ)+1)) := by
  unfold slope score
  rw [show change primeOnly (n+1) + c/(↑(n+1 : ℕ) : ℝ)^2 -
        (change primeOnly n + c/(n : ℝ)^2) =
        change primeOnly (n+1) - change primeOnly n +
        c/(↑(n+1 : ℕ) : ℝ)^2 - c/(n : ℝ)^2 by ring]
  rw [shift hn, residual_succ (2*n)]
  push_cast
  exact slope_algebra c n _ _ _ (by positivity)

theorem jump_weights (x a b : ℝ) (hx : 1 < x) :
    a + x/(2*x+1)*(b-1) - (x-1)/(2*(x-1)+1)*(a-1) =
      x/(2*x-1)*a + x/(2*x+1)*b - 1/(4*x^2-1) := by
  have hx0 : 0 < x := by linarith
  have h1 : 0 < 2*x-1 := by linarith
  rw [show 2*(x-1)+1 = 2*x-1 by ring, show 4*x^2-1 = (2*x-1)*(2*x+1) by ring]
  have h2 : 0 < 2*x+1 := by linarith
  generalize hu : 2*x-1 = u at h1 ⊢
  generalize hv : 2*x+1 = v at h2 ⊢
  field_simp
  rw [← hu, ← hv]
  ring

theorem jump_correction (x c : ℝ) (hx : 1 < x) :
    2*c*(1/(x-1)+1/(x-1+1))-2*c*(1/x+1/(x+1)) = 4*c/(x^2-1) := by
  have hx0 : 0 < x := by linarith
  have h1 : 0 < x-1 := by linarith
  rw [sub_add_cancel, show x^2-1 = (x-1)*(x+1) by ring]
  field_simp
  ring

theorem jump (c : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    slope c n - slope c (n-1) =
      (n : ℝ)/(2*n-1)*primeOnly (2*n-1) + (n : ℝ)/(2*n+1)*primeOnly (2*n+1) -
        2*primeOnly n + 4*c/((n : ℝ)^2-1) - 1/(4*(n : ℝ)^2-1) := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have ev : primeOnly (2*n) = 0 :=
    ite_eq_right (Nat.not_prime_mul (by decide) (show n ≠ 1 by omega))
  have r1 : residual n = primeOnly n - 1 + residual (n-1) := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using residual_succ (n-1)
  have r2 : residual (2*n) =
      0 - 1 + (primeOnly (2*n-1) - 1 + residual (2*(n-1))) := by
    have b := residual_succ (2*(n-1))
    rw [show 2*(n-1)+1 = 2*n-1 by omega] at b
    have a := residual_succ (2*n-1)
    rw [show 2*n-1+1 = 2*n by omega, ev, b] at a
    exact a
  rw [slope_formula c (show 0 < n by omega), slope_formula c (show 0 < n-1 by omega),
      r2, r1, show 2*(n-1)+1 = 2*n-1 by omega, Nat.cast_sub (show 1 ≤ n by omega),
      Nat.cast_one]
  linarith only [jump_weights n (primeOnly (2*n-1)) (primeOnly (2*n+1)) hn',
    jump_correction n c hn']

theorem strict_rise (n : ℕ) (hn : 2 ≤ n) (hc : ¬ n.Prime) :
    slope (1/16) (n-1) < slope (1/16) n := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have a : 0 < (n:ℝ)^2-1 := by nlinarith
  have b : 0 < 4*(n:ℝ)^2-1 := by nlinarith
  have u := mul_nonneg (div_nonneg (Nat.cast_nonneg n)
    (show (0:ℝ) ≤ 2*n-1 by linarith)) (weight_nonneg (2*n-1))
  have v := mul_nonneg (div_nonneg (Nat.cast_nonneg n)
    (show (0:ℝ) ≤ 2*n+1 by positivity)) (weight_nonneg (2*n+1))
  have gap : (1:ℝ)/(4*(n:ℝ)^2-1) < 4*(1/16)/((n:ℝ)^2-1) := by
    rw [div_lt_div_iff₀ b a]
    linarith
  apply sub_pos.mp
  rw [jump _ n hn, show primeOnly n = 0 from ite_eq_right hc]
  linarith only [gap,u,v]

theorem no_local_max (n : ℕ) (hn : 2 ≤ n) (hc : ¬ n.Prime)
    (left : score (1/16) (n-1) ≤ score (1/16) n)
    (right : score (1/16) (n+1) ≤ score (1/16) n) : False := by
  have low : 0 ≤ slope (1/16) (n-1) := by
    unfold slope
    rw [Nat.sub_add_cancel (show 1 ≤ n by omega)]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr left)
  have high : slope (1/16) n ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr right)
  exact (not_lt_of_ge (le_trans high low)) (strict_rise n hn hc)

-- For any finite interval it is enough to bound both endpoints and all
-- interior primes. This also handles intervals with no interior primes.
theorem interval_bound {a b : ℕ} (ha : 0 < a) (K : ℝ)
    (left : score (1/16) a ≤ K) (right : score (1/16) b ≤ K)
    (primes : ∀ p : ℕ, a < p → p < b → p.Prime → score (1/16) p ≤ K)
    (n : ℕ) (lo : a ≤ n) (hi : n ≤ b) : score (1/16) n ≤ K := by
  obtain ⟨m, hm, top⟩ := Finset.exists_max_image (Icc a b) (score (1/16))
    ⟨n, mem_Icc.mpr ⟨lo,hi⟩⟩
  have bd := mem_Icc.mp hm
  apply le_trans (top n (mem_Icc.mpr ⟨lo,hi⟩))
  by_cases l : m = a
  · exact l.symm ▸ left
  by_cases r : m = b
  · exact r.symm ▸ right
  by_cases p : m.Prime
  · exact primes m (by omega) (by omega) p
  exact (no_local_max m (by omega) p
    (top (m-1) (mem_Icc.mpr (by omega)))
    (top (m+1) (mem_Icc.mpr (by omega)))).elim

theorem between_primes {a b : ℕ} (ha : 0 < a)
    (gap : ∀ p : ℕ, a < p → p < b → ¬p.Prime)
    (n : ℕ) (lo : a ≤ n) (hi : n ≤ b) :
    score (1/16) n ≤ max (score (1/16) a) (score (1/16) b) := by
  exact interval_bound ha _ (le_max_left _ _) (le_max_right _ _)
    (fun p hp hp' prime => (gap p hp hp' prime).elim) n lo hi

theorem negative_from_anchor {a : ℕ} (ha : 0 < a) (start : score (1/16) a < 0)
    (primes : ∀ p : ℕ, a < p → p.Prime → score (1/16) p < 0)
    (n : ℕ) (lo : a ≤ n) : score (1/16) n < 0 := by
  obtain ⟨b, hb, pb⟩ := Nat.exists_infinite_primes (n+1)
  obtain ⟨m, hm, top⟩ := Finset.exists_max_image (Icc a b) (score (1/16))
    ⟨n, mem_Icc.mpr ⟨lo, by omega⟩⟩
  have bd := mem_Icc.mp hm
  apply lt_of_le_of_lt (top n (mem_Icc.mpr ⟨lo, by omega⟩))
  by_cases l : m = a
  · rw [l]
    exact start
  by_cases p : m.Prime
  · exact primes m (by omega) p
  have r : m ≠ b := fun e => p (e.symm ▸ pb)
  exact (no_local_max m (by omega) p
    (top (m-1) (mem_Icc.mpr (by omega)))
    (top (m+1) (mem_Icc.mpr (by omega)))).elim

theorem anchor_one : score (1/16) 1 = -(7/16) := by
  have h := historyStep primeOnly (show 0 < 1 by decide)
  have hsum : residual 1 = -1 := by
    rw [show (1:ℕ) = 0+1 by rfl, residual_succ]
    simp [primeOnly, residual]
  change 2 * (history primeOnly (1+1) - history primeOnly 1) =
    residual 1 / ((↑(1:ℕ) : ℝ) * ((↑(1:ℕ) : ℝ)+1)) at h
  rw [hsum] at h
  unfold score change
  rw [show (2:ℕ)*1 = 1+1 by rfl, h]
  norm_num

-- The new premise is deliberately stronger than checking just the sign at p.
def primeMargin : Prop :=
  ∀ p : ℕ, p.Prime → change primeOnly p < -(1 / (16 * (p:ℝ)^2))

theorem endpoint_criterion : primeMargin → primeDoubling := by
  intro condition n hn
  have start : score (1/16) 1 < 0 := by rw [anchor_one]; norm_num
  have primes : ∀ p : ℕ, 1 < p → p.Prime → score (1/16) p < 0 := by
    intro p _ hp
    have h := condition p hp
    unfold score
    rw [div_div]
    linarith only [h]
  have h := negative_from_anchor (by decide : 0 < 1) start primes n (show 1 ≤ n by omega)
  have correction : 0 ≤ ((1:ℝ)/16) / (n:ℝ)^2 := by positivity
  unfold score change at h
  linarith only [h, correction]

-- The k-th witness has n = 30k+2, with no prime at n, 2n-1, or 2n+1.
theorem witnesses (k : ℕ) (hk : 0 < k) :
    ¬ (30*k+2).Prime ∧ ¬ (2*(30*k+2)-1).Prime ∧ ¬ (2*(30*k+2)+1).Prime := by
  refine ⟨?_,?_,?_⟩
  · exact Nat.not_prime_of_mul_eq (a:=2) (b:=15*k+1) (by omega) (by decide) (by omega)
  · exact Nat.not_prime_of_mul_eq (a:=3) (b:=20*k+1) (by omega) (by decide) (by omega)
  · exact Nat.not_prime_of_mul_eq (a:=5) (b:=12*k+1) (by omega) (by decide) (by omega)

theorem smaller_fails (c : ℝ) (hc : c < 1/16) :
    ∃ n : ℕ, 2 ≤ n ∧ ¬ n.Prime ∧ slope c n < slope c (n-1) := by
  have pos : 0 < 1-16*c := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (3/(1-16*c))
  have kp : 0 < k := by
    have hr : (0:ℝ) < k := lt_trans (by positivity) hk
    exact_mod_cast hr
  let n := 30*k+2
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hnk : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by dsimp [n]; omega)
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have big : (3:ℝ) < (4*(n:ℝ)^2-1) * (1-16*c) := by
    apply lt_of_lt_of_le ((div_lt_iff₀ pos).mp hk)
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((n:ℝ)-1)]) pos.le
  obtain ⟨p,pl,pr⟩ := witnesses k kp
  refine ⟨n, hn, p, ?_⟩
  have a : 0 < (n:ℝ)^2-1 := by nlinarith
  have b : 0 < 4*(n:ℝ)^2-1 := by nlinarith
  have gap : 4*c/((n:ℝ)^2-1) < 1/(4*(n:ℝ)^2-1) := by
    rw [div_lt_div_iff₀ a b]
    linarith only [big]
  apply sub_neg.mp
  rw [jump _ n hn, show primeOnly (2*n-1) = 0 from ite_eq_right pl,
    show primeOnly (2*n+1) = 0 from ite_eq_right pr, show primeOnly n = 0 from ite_eq_right p]
  simpa only [mul_zero, add_zero, sub_zero, zero_add] using (sub_neg.mpr gap)

theorem sharp_coefficient : IsLeast {c : ℝ | riseAtComposites c} (1/16) := by
  constructor
  · exact fun n hn hc => (strict_rise n hn hc).le
  · intro c ok
    by_contra! small
    obtain ⟨n, hn, np, bad⟩ := smaller_fails c small
    exact (not_lt_of_ge (ok n hn np)) bad

end PrimeReserve.Endpoint

/-!
Packet 007. The limit uses Mathlib's proved prime number theorem.
The condition about a later, strictly higher reading remains explicit.
-/

namespace PrimeReserve.Endpoint
open Filter
open scoped Topology

def voltage (n : ℕ) : ℝ := score (1/16) n
def localPeak (v : ℕ → ℝ) (p : ℕ) : Prop :=
  2 ≤ p ∧ v (p-1) ≤ v p ∧ v (p+1) ≤ v p

def laterRise (v : ℕ → ℝ) : Prop :=
  ∀ p, localPeak v p → ∃ q, p < q ∧ v p < v q

theorem residual_theta (j : ℕ) :
    residual j = Chebyshev.theta j - (j : ℝ) := by
  simp [residual, sum_sub_distrib, Chebyshev.theta, sum_filter, primeOnly]

theorem term_control {j n : ℕ} {e : ℝ} (hn : 0 < n) (hj : n ≤ j) (he : 0 < e)
    (small : |Chebyshev.theta j / (j : ℝ) - 1| < e) :
    |residual j / ((j:ℝ)*((j:ℝ)+1))| ≤ e / (n:ℝ) := by
  have nj : (n:ℝ) ≤ j := by exact_mod_cast hj
  have npos : (0:ℝ) < n := by positivity
  have jpos := lt_of_lt_of_le npos nj
  have key : residual j / (j:ℝ) = Chebyshev.theta j / (j:ℝ) - 1 := by
    rw [residual_theta, sub_div, div_self jpos.ne']
  rw [← div_div, key, abs_div, abs_of_pos (show (0:ℝ) < j+1 by positivity)]
  exact (div_le_div_of_nonneg_right small.le (by positivity)).trans
    (div_le_div_of_nonneg_left he.le npos (by linarith))

theorem change_limit : Tendsto (change primeOnly) atTop (𝓝 0) := by
  have pnt : Tendsto (fun j : ℕ => Chebyshev.theta j / (j:ℝ)) atTop (𝓝 1) :=
    Chebyshev.tendsto_theta_div_atTop.comp tendsto_natCast_atTop_atTop
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨K,hK⟩ := Metric.tendsto_atTop.mp pnt (ε/2) (half_pos hε)
  refine ⟨K+1, fun n hn => ?_⟩
  have npos : 0 < n := by omega
  have f : change primeOnly n = ∑ j ∈ Ico n (2*n),
      residual j / ((j:ℝ)*((j:ℝ)+1)) := finiteBridge_proof primeOnly n npos
  rw [Real.dist_eq, sub_zero, f]
  calc
    _ ≤ ∑ j ∈ Ico n (2*n), |residual j / ((j:ℝ)*((j:ℝ)+1))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Ico n (2*n), (ε/2)/(n:ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      have nj := (mem_Ico.mp hj).1
      have h := hK j (by omega)
      rw [Real.dist_eq] at h
      exact term_control npos nj (half_pos hε) h
    _ = ε/2 := by
      rw [sum_const, Nat.card_Ico, show 2*n-n = n by omega, nsmul_eq_mul]
      exact mul_div_cancel₀ _ (show (n:ℝ) ≠ 0 by positivity)
    _ < ε := half_lt_self hε

theorem voltage_limit : Tendsto voltage atTop (𝓝 0) := by
  have sq : Tendsto (fun n : ℕ => (n : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have err : Tendsto (fun n : ℕ => ((1:ℝ)/16)/(n:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop sq
  change Tendsto (fun n : ℕ => change primeOnly n + ((1:ℝ)/16)/(n:ℝ)^2) atTop (𝓝 0)
  simpa only [zero_add] using change_limit.add err

-- A nonnegative value forces a global maximum at a positive integer.
theorem nonnegative_max {v : ℕ → ℝ} (limit : Tendsto v atTop (𝓝 0))
    {n : ℕ} (hn : 0 < n) (bad : 0 ≤ v n) :
    ∃ p, 0 < p ∧ 0 ≤ v p ∧ ∀ i, 0 < i → v i ≤ v p := by
  by_cases pos : ∃ j, 0 < j ∧ 0 < v j
  · obtain ⟨j,hj,hv⟩ := pos
    obtain ⟨K,hK⟩ := eventually_atTop.1 ((tendsto_order.1 limit).2 _ hv)
    have mem : j ∈ Icc 1 (K+j) := mem_Icc.mpr (by omega)
    obtain ⟨p,hp,top⟩ := Finset.exists_max_image _ v ⟨j,mem⟩
    have jp := top j mem
    refine ⟨p,(mem_Icc.mp hp).1,hv.le.trans jp,?_⟩
    intro i hi
    by_cases small : i ≤ K+j
    · exact top i (mem_Icc.mpr ⟨hi,small⟩)
    · exact (hK i (by omega)).le.trans jp
  · refine ⟨n,hn,bad,fun i hi => ?_⟩
    exact (le_of_not_gt fun h => pos ⟨i,hi,h⟩).trans bad

theorem laterRise_iff {v : ℕ → ℝ} (limit : Tendsto v atTop (𝓝 0))
    (start : v 1 < 0) :
    laterRise v ↔ ∀ n, 0 < n → v n < 0 := by
  constructor
  · intro rise n hn
    by_contra! bad
    obtain ⟨p,hp,ge,top⟩ := nonnegative_max limit hn bad
    have ne : p ≠ 1 := by
      intro eq
      rw [eq] at ge
      exact (not_lt_of_ge ge) start
    have pk : localPeak v p :=
      ⟨by omega, top _ (by omega : 0 < p-1), top _ (by omega : 0 < p+1)⟩
    obtain ⟨q,hq,hv⟩ := rise p pk
    exact (not_lt_of_ge (top q (by omega))) hv
  · intro negative p peak
    have hp : 0 < p := lt_of_lt_of_le (by decide : 0 < 2) peak.1
    obtain ⟨K,hK⟩ := eventually_atTop.1 ((tendsto_order.1 limit).1 _ (negative p hp))
    exact ⟨K+p+1,by omega,hK _ (by omega)⟩

theorem peak_prime {p : ℕ} (hp : localPeak voltage p) : p.Prime := by
  by_contra hc
  exact no_local_max p hp.1 hc hp.2.1 hp.2.2

theorem voltage_start : voltage 1 < 0 := by
  unfold voltage
  rw [anchor_one]
  norm_num

theorem margin_iff_laterRise : primeMargin ↔ laterRise voltage := by
  rw [laterRise_iff voltage_limit voltage_start]
  constructor
  · intro h n hn
    have allp : ∀ p : ℕ, 1 < p → p.Prime → score (1/16) p < 0 := by
      intro p _ hp
      unfold score
      rw [div_div]
      linarith only [h p hp]
    exact negative_from_anchor (by decide : 0 < 1) voltage_start allp n hn
  · intro h p hp
    have s := h p hp.pos
    unfold voltage score at s
    rw [div_div] at s
    linarith only [s]

-- This version only needs a rise after peaks, with no prescribed scale.
theorem peak_criterion : laterRise voltage → primeDoubling :=
  fun h => endpoint_criterion (margin_iff_laterRise.mpr h)

def sevenFourths (p : ℕ) : ℕ := (7*p+3)/4

def eitherScale : Prop :=
  ∀ p : ℕ, p.Prime → localPeak voltage p →
    voltage p < voltage (sevenFourths p) ∨ voltage p < voltage (2*p)

theorem either_to_rise (steps : eitherScale) : laterRise voltage := by
  intro p hp
  have h := hp.1
  rcases steps p (peak_prime hp) hp with h7 | h2
  · exact ⟨sevenFourths p, by unfold sevenFourths; omega, h7⟩
  · exact ⟨2*p, by omega, h2⟩

theorem either_criterion : eitherScale → primeDoubling :=
  fun h => peak_criterion (either_to_rise h)

theorem double_criterion
    (h : ∀ p : ℕ, p.Prime → localPeak voltage p → voltage p < voltage (2*p)) :
    primeDoubling :=
  either_criterion (fun p h₁ h₂ => Or.inr (h p h₁ h₂))

theorem seven_fourths_criterion
    (h : ∀ p : ℕ, p.Prime → localPeak voltage p → voltage p < voltage (sevenFourths p)) :
    primeDoubling :=
  either_criterion (fun p h₁ h₂ => Or.inl (h p h₁ h₂))

-- A finite sum of signed edge drops, equivalent to the later comparison.
def dropAt (k : ℕ) : ℝ := voltage k - voltage (k+1)

theorem drop_sum {p q : ℕ} (h : p ≤ q) :
    ∑ k ∈ Ico p q, dropAt k = voltage p - voltage q := by
  have t := Finset.sum_Ico_sub (fun k => -voltage k) h
  simpa only [dropAt, neg_sub_neg] using t

theorem signed_criterion (h : ∀ p : ℕ, p.Prime → localPeak voltage p →
    ∃ q, p < q ∧ (∑ k ∈ Ico p q, dropAt k) < 0) : primeDoubling := by
  apply peak_criterion
  intro p hp
  obtain ⟨q,hq,neg⟩ := h p (peak_prime hp) hp
  rw [drop_sum hq.le] at neg
  exact ⟨q,hq,sub_neg.mp neg⟩

end PrimeReserve.Endpoint
