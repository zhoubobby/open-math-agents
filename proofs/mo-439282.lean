import OMAStatements.S_mo_439282
import Mathlib

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_439282.main := by
  intro A _ δ hδ N a b
  let f : ℕ → ℕ → A := fun i j => (⇑δ)^[i] a * (⇑δ)^[j] b
  have hδf : ∀ i j, δ (f i j) = f (i + 1) j + f i (j + 1) := by
    intro i j
    simp only [f]
    rw [hδ, Function.iterate_succ_apply', Function.iterate_succ_apply']
  have key : ∀ N : ℕ, (⇑δ)^[N] (a * b) =
      ∑ ij ∈ antidiagonal N, N.choose ij.1 • f ij.1 ij.2 := by
    intro N
    induction N with
    | zero => simp [f]
    | succ N ih =>
      rw [Function.iterate_succ_apply', ih, map_sum, sum_antidiagonal_choose_succ_nsmul f N]
      simp_rw [map_nsmul, hδf, smul_add, sum_add_distrib]
      rw [add_comm]
      refine congrArg₂ (· + ·) rfl ?_
      apply sum_congr rfl
      intro ij hij
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      rw [Nat.choose_symm_of_eq_add hij.symm]
  rw [key, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => N.choose i • f i j)]
