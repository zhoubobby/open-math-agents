import OMAStatements.S_mo_440333
import Mathlib

open OMA.S_mo_440333 in
theorem OMA.solution : type_of% @OMA.S_mo_440333.main := by
  let δ : ℕ → ℝ := fun n => if n = 0 then 1 else 0
  have hfin : (Function.support δ).Finite := by
    apply (Set.finite_singleton 0).subset
    intro n hn
    simp only [Function.mem_support, δ] at hn
    split_ifs at hn with h
    · exact h
    · exact absurd rfl hn
  have hH : H δ = δ := by
    funext s
    unfold H
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp only [δ]
      rw [if_neg (by omega)]
  have hit : ∀ k, H^[k] δ = δ := fun k => Function.iterate_fixed hH k
  refine ⟨?_, ?_⟩
  · intro h
    have := h δ hfin 3 (by norm_num) 0
    rw [hit 3, tsum_eq_single 0] at this
    · simp [δ] at this
    · intro n hn; simp [δ, hn]
  · intro h
    have := h δ hfin
    rw [hit 3, hit 2, hH, tsum_eq_single 0] at this
    · simp [δ] at this
    · intro n hn; simp [δ, hn]
