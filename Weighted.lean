import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Weighted block incidence test for Erdős problem 734.

Theorems `weighted`, `dual_exact` and `incidence_test` prove the finite
second moment and its scalar characterization, including existence of
a stationary threshold. The asymptotic analysis is in the accompanying note.
-/
open Finset
open scoped BigOperators
noncomputable section
namespace Weighted

variable {X I : Type*} [Fintype I]

def quad (k w : I → ℝ) : ℝ :=
  (∑ i, w i)^2 + ∑ i, (k i - 1) * (w i)^2

def score (k w : I → ℝ) : ℝ := ∑ i, k i * w i

def wt (k : I → ℝ) (H : ℝ) (i : I) := max (k i - H) 0 / (k i - 1)

def cost (k : I → ℝ) (H : ℝ) : ℝ :=
  H^2 + ∑ i, (max (k i - H) 0)^2 / (k i - 1)

section Incidence

variable [Fintype X] [DecidableEq X] (B : I → Finset X) (w : I → ℝ)

def deg (x : X) := ∑ i, if x ∈ B i then w i else 0

def size (i : I) := ((B i).card : ℝ)

theorem deg_sum : ∑ x, deg B w x = score (size B) w := by
  unfold deg score size
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp

theorem deg_sq :
    ∑ x, deg B w x ^ 2 = ∑ i, ∑ j, ((B i ∩ B j).card : ℝ) * (w i * w j) := by
  simp only [deg, pow_two, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  calc
    _ = ∑ x, if x ∈ B i ∩ B j then w i * w j else 0 := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hi : x ∈ B i <;> by_cases hj : x ∈ B j <;> simp [hi,hj]
    _ = _ := by rw [sum_ite_mem]; simp

theorem sq_bound (pairs : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (nw : ∀ i, 0 ≤ w i) : ∑ x, deg B w x ^ 2 ≤ quad (size B) w := by
  classical
  rw [deg_sq]
  unfold quad
  rw [pow_two, sum_mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have eq : (size B i - 1) * w i ^ 2 =
      ∑ j : I, if i = j then (size B i - 1) * w i ^ 2 else 0 := by simp
  rw [eq, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases ij : i = j
  · subst j
    simp [size]
    exact le_of_eq (by ring)
  · rw [ite_eq_right ij, add_zero]
    have h : ((B i ∩ B j).card : ℝ) ≤ 1 := by exact_mod_cast pairs i j ij
    exact mul_le_of_le_one_left (mul_nonneg (nw i) (nw j)) h

theorem weighted (pairs : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1)
    (nw : ∀ i, 0 ≤ w i) :
    score (size B) w ^ 2 ≤ (Fintype.card X : ℝ) * quad (size B) w := by
  rw [← deg_sum]
  have c := sum_mul_sq_le_sq_mul_sq (univ : Finset X) (fun _ => (1 : ℝ)) (deg B w)
  have m : (∑ x, deg B w x)^2 ≤ (Fintype.card X : ℝ) * ∑ x, deg B w x ^ 2 := by
    simpa using c
  exact m.trans (mul_le_mul_of_nonneg_left (sq_bound B w pairs nw) (by positivity))

end Incidence

def threshold (k : I → ℝ) (s : Finset I) : ℝ :=
  (∑ i ∈ s, k i / (k i - 1)) / (1 + ∑ i ∈ s, 1 / (k i - 1))

omit [Fintype I] in
theorem wt_nonneg {k : I → ℝ} (hk : ∀ i, 1 < k i) (H : ℝ) (i : I) :
    0 ≤ wt k H i := div_nonneg (le_max_right _ _) (sub_nonneg.mpr (hk i).le)

theorem root {k : I → ℝ} (hk : ∀ i, 1 < k i) :
    ∃ H, 0 ≤ H ∧ H = ∑ i, wt k H i := by
  classical
  have pos (s : Finset I) : 0 < 1 + ∑ i ∈ s, 1 / (k i - 1) :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (sum_nonneg fun i _ => div_nonneg zero_le_one (sub_nonneg.mpr (hk i).le))
  have ne : ((univ : Finset I).powerset).Nonempty :=
    ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  obtain ⟨s, _, hs⟩ := exists_max_image _ (threshold k) ne
  let H := threshold k s
  have alg (a : Finset I) :
      ∑ i ∈ a, (k i - H) / (k i - 1) =
      (∑ i ∈ a, k i / (k i - 1)) - H * ∑ i ∈ a, 1 / (k i - 1) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sub_div, ← mul_div_assoc, mul_one]
  have sub (a : Finset I) : ∑ i ∈ a, (k i - H) / (k i - 1) ≤ H := by
    have h : threshold k a ≤ H := hs a (mem_powerset.mpr (subset_univ _))
    unfold threshold at h
    have m := (div_le_iff₀ (pos a)).mp h
    rw [alg]
    linarith
  have eq : ∑ i ∈ s, (k i - H) / (k i - 1) = H := by
    have h : H * (1 + ∑ i ∈ s, 1 / (k i - 1)) = ∑ i ∈ s, k i / (k i - 1) :=
      div_mul_cancel₀ _ (pos s).ne'
    rw [alg]
    linarith
  have low : H ≤ ∑ i, wt k H i := by
    calc
      H = ∑ i ∈ s, (k i - H) / (k i - 1) := eq.symm
      _ ≤ ∑ i ∈ s, wt k H i :=
        sum_le_sum fun i _ => div_le_div_of_nonneg_right (le_max_left _ _)
          (sub_nonneg.mpr (hk i).le)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => wt_nonneg hk H i
  have high : ∑ i, wt k H i ≤ H := by
    refine le_trans (le_of_eq ?_) (sub (univ.filter fun i => H ≤ k i))
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : H ≤ k i
    · simp [wt, h]
    · simp [wt, h, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
  exact ⟨H, le_trans (sum_nonneg fun i _ => wt_nonneg hk H i) high, le_antisymm low high⟩

theorem stationary {k : I → ℝ} (hk : ∀ i, 1 < k i)
    {H : ℝ} (h : H = ∑ i, wt k H i) :
    score k (wt k H) = cost k H ∧ quad k (wt k H) = cost k H := by
  constructor
  · have hh : H^2 = ∑ i, H * wt k H i := by
      rw [← mul_sum, ← h, pow_two]
    unfold score cost
    rw [hh, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hp : 0 < k i - 1 := sub_pos.mpr (hk i)
    unfold wt
    rcases le_total H (k i) with le | le
    · rw [max_eq_left (sub_nonneg.mpr le)]
      field_simp
      ring
    · simp [max_eq_right (sub_nonpos.mpr le)]
  · unfold quad cost
    rw [← h]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have hp : 0 < k i - 1 := sub_pos.mpr (hk i)
    unfold wt
    field_simp

theorem dual_exact {k : I → ℝ} (hk : ∀ i, 1 < k i)
    {N : ℝ} (hN : 0 < N) :
    (∀ w : I → ℝ, (∀ i, 0 ≤ w i) → score k w ^ 2 ≤ N * quad k w) ↔
      ∃ H, 0 ≤ H ∧ cost k H ≤ N := by
  constructor
  · intro test
    obtain ⟨H, H0, h⟩ := root hk
    have bound := test _ (wt_nonneg hk H)
    obtain ⟨s, c⟩ := stationary hk h
    rw [s, c] at bound
    refine ⟨H,H0,?_⟩
    by_contra! hbig
    nlinarith
  · rintro ⟨H, _, hF⟩ w nw
    let T := score k w / N
    have T0 : 0 ≤ T := div_nonneg
      (sum_nonneg fun i _ => mul_nonneg (zero_le_one.trans (hk i).le) (nw i)) hN.le
    have one (i : I) :
        2 * T * (k i * w i) ≤ 2*T*H*w i + (k i - 1) * w i ^ 2 +
            T^2 * (max (k i - H) 0)^2 / (k i - 1) := by
      have hp := sub_pos.mpr (hk i)
      have t := mul_nonneg (mul_nonneg T0 (nw i))
        (sub_nonneg.mpr (le_max_left (k i - H) 0))
      have a := sq_nonneg ((k i - 1)*w i - T * max (k i - H) 0)
      rw [add_comm _ (T^2 * _ / _), ← sub_le_iff_le_add, le_div_iff₀ hp]
      linarith only [a, mul_nonneg hp.le t]
    have s := sum_le_sum (s := (univ : Finset I)) (fun i _ => one i)
    simp only [sum_add_distrib, mul_div_assoc, ← mul_sum] at s
    have m : 2*T*score k w ≤ quad k w + T^2 * cost k H := by
      unfold score quad cost
      nlinarith only [s, sq_nonneg ((∑ i, w i) - T*H)]
    have r : 2*T*score k w ≤ quad k w + T^2 * N := by
      refine m.trans ?_
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hF (sq_nonneg T))
    change 2 * (score k w / N) * score k w ≤ quad k w + (score k w / N)^2 * N at r
    field_simp at r
    nlinarith

theorem incidence_test [Fintype X] [DecidableEq X] (B : I → Finset X)
    (card : 0 < (Fintype.card X : ℝ))
    (hk : ∀ i, 1 < size B i)
    (pairs : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ 1) :
    ∃ H, 0 ≤ H ∧ cost (size B) H ≤ (Fintype.card X : ℝ) :=
  (dual_exact hk card).mp fun w nw => weighted B w pairs nw

#print axioms Weighted.weighted
#print axioms Weighted.dual_exact
#print axioms Weighted.incidence_test

end Weighted
