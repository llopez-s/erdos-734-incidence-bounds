import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Finset
open scoped BigOperators
noncomputable section
namespace WeightedMoments734

variable {K I : Type*} [Field K]

/-!
Finite algebra in dense-restrictions.tex, starting at ordinary
power moments after the triangular change of polynomial basis.
The coefficient calculation, group action and geometric steps are on paper.
-/

/-- Ordinary power moments on a finite set of distinct nodes. -/
theorem moment_unique (s : Finset ℕ) (x g : ℕ → K)
    (hinj : ∀ a ∈ s, ∀ b ∈ s, x a = x b → a = b)
    (h : ∀ n < s.card, ∑ a ∈ s, x a ^ n * g a = 0) :
    ∀ a ∈ s, g a = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing g with
  | _ s ih =>
    intro a ha
    by_cases hother : ∃ b ∈ s, b ≠ a
    · obtain ⟨b,hb,hba⟩ := hother
      let g' := fun i => (x i - x b) * g i
      have hh : ∀ n < (s.erase b).card, ∑ i ∈ s.erase b, x i ^ n * g' i = 0 := by
        intro n hn
        have hn' : n + 1 < s.card := by
          rw [card_erase_of_mem hb] at hn
          omega
        calc
          _ = ∑ i ∈ s, x i ^ n * g' i := by
            refine sum_subset (erase_subset _ _) ?_
            intro i hi he
            have : i = b := by
              by_contra hne
              exact he (mem_erase.mpr ⟨hne,hi⟩)
            simp [g', this]
          _ = (∑ i ∈ s, x i ^ (n+1) * g i) -
                (∑ i ∈ s, x i ^ n * g i) * x b := by
            rw [sum_mul, ← sum_sub_distrib]
            refine sum_congr rfl ?_
            intro i _
            dsimp [g']
            ring
          _ = 0 := by rw [h _ hn', h n (by omega)]; ring
      have hz := ih (s.erase b) (erase_ssubset hb) g'
        (fun i hi j hj => hinj i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)) hh
        a (mem_erase.mpr ⟨Ne.symm hba,ha⟩)
      exact (mul_eq_zero.mp hz).resolve_left
        (sub_ne_zero.mpr (fun he => hba (hinj a ha b hb he).symm))
    · have h0 := h 0 (card_pos.mpr ⟨a,ha⟩)
      rw [sum_eq_single a (fun b hb hne => (hother ⟨b,hb,hne⟩).elim)
        (fun hna => (hna ha).elim)] at h0
      simpa using h0

/-- A triangular pairing with nonzero diagonal has at most as many
active indices as there are coordinates. Use elimination on columns. -/
theorem triangular_card (s : Finset ℕ) (T : Finset I) (x y : ℕ → I → K)
    (diag : ∀ a ∈ s, ∑ i ∈ T, x a i * y a i ≠ 0)
    (off : ∀ a ∈ s, ∀ b ∈ s, a < b → ∑ i ∈ T, x a i * y b i = 0) :
    s.card ≤ T.card := by
  classical
  induction s using Finset.strongInductionOn generalizing T y with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · let b := s.max' hs
      have hb : b ∈ s := max'_mem s hs
      obtain ⟨j,hj,hj'⟩ := exists_ne_zero_of_sum_ne_zero (diag b hb)
      have hy : y b j ≠ 0 := right_ne_zero_of_mul hj'
      let z := fun a i => y a i - y b i * (y a j / y b j)
      have eq : ∀ a ∈ s.erase b, ∀ c,
          (∑ i ∈ T.erase j, x a i * z c i) = ∑ i ∈ T, x a i * y c i := by
        intro a ha c
        obtain ⟨hne,ham⟩ := mem_erase.mp ha
        have hab : a < b := lt_of_le_of_ne (le_max' s a ham) hne
        calc
          _ = ∑ i ∈ T, x a i * z c i := by
            refine sum_subset (erase_subset _ _) ?_
            intro i hi he
            have : i = j := by
              by_contra hij
              exact he (mem_erase.mpr ⟨hij,hi⟩)
            subst i
            dsimp [z]
            field_simp
            ring
          _ = (∑ i ∈ T, x a i * y c i) -
                (∑ i ∈ T, x a i * y b i) * (y c j / y b j) := by
            rw [sum_mul, ← sum_sub_distrib]
            refine sum_congr rfl ?_
            intro i _
            dsimp [z]
            ring
          _ = _ := by rw [off a ham b hb hab]; ring
      have h := ih (s.erase b) (erase_ssubset hb) (T.erase j) z
        (fun a ha => (eq a ha a).symm ▸ diag a (mem_of_mem_erase ha))
        (fun a ha c hc hac => (eq a ha c).trans
           (off a (mem_of_mem_erase ha) c (mem_of_mem_erase hc) hac))
      rw [card_erase_of_mem hb, card_erase_of_mem hj] at h
      have ht := card_pos.mpr (show T.Nonempty from ⟨j,hj⟩)
      omega
    · simp [not_nonempty_iff_eq_empty.mp hs]

/-- At every total degree, orthogonality follows from the first
power moments of the weighted products along its antidiagonal. -/
theorem anti_diagonal (T : Finset I) (v u : ℕ → I → K)
    (N : ℕ) (x : ℕ → K) (w : ℕ → ℕ → K)
    (hinj : ∀ a ≤ N, ∀ b ≤ N, x a = x b → a = b)
    (hw : ∀ d ≤ N, ∀ a ≤ d, w d a ≠ 0)
    (mom : ∀ d ≤ N, ∀ k < min T.card (d+1),
      ∑ a ∈ range (d+1), x a ^ k * (w d a * ∑ i ∈ T, v a i * u (d-a) i) = 0) :
    ∀ d ≤ N, ∀ a ≤ d, ∑ i ∈ T, v a i * u (d-a) i = 0 := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd
    let f := fun a => ∑ i ∈ T, v a i * u (d-a) i
    let s := (range (d+1)).filter (fun a => f a ≠ 0)
    have hsub : s ⊆ range (d+1) := filter_subset _ _
    have small : ∀ a ∈ s, a ≤ d := fun a ha =>
      Nat.le_of_lt_succ (mem_range.mp (hsub ha))
    have scard : s.card ≤ T.card := by
      refine triangular_card s T v (fun a => u (d-a)) (fun a ha => (mem_filter.mp ha).2) ?_
      intro a ha b hb hab
      have hbd := small b hb
      have hlt : a + (d-b) < d := by omega
      have hz := ih (a+(d-b)) hlt (by omega) a (by omega)
      rwa [show a+(d-b)-a=d-b by omega] at hz
    have sc : s.card ≤ d+1 := by simpa using card_le_card hsub
    have vanish : ∀ k < s.card, ∑ a ∈ s, x a ^ k * (w d a * f a) = 0 := by
      intro k hk
      refine Eq.trans (sum_subset hsub ?_) (mom d hd k (lt_min (hk.trans_le scard) (hk.trans_le sc)))
      intro a ha hn
      have z : f a = 0 := by
        by_contra he
        exact hn (mem_filter.mpr ⟨ha,he⟩)
      simp [z]
    intro a ha
    by_contra bad
    have ham : a ∈ s := mem_filter.mpr ⟨mem_range.mpr (by omega),bad⟩
    have hz := moment_unique s x (fun b => w d b * f b)
      (fun i hi j hj => hinj i ((small i hi).trans hd) j ((small j hj).trans hd)) vanish a ham
    exact (mul_ne_zero (hw d hd a ha) bad) hz

#print axioms moment_unique
#print axioms triangular_card
#print axioms anti_diagonal
end WeightedMoments734
