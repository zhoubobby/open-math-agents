import OMAStatements.S_mo_226852
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_226852.main := by
  intro n x hx k
  classical
  set s := Finset.univ.erase k with hs
  have hP : ∏ j, (X - C (x j)) = (X - C (x k)) * ∏ j ∈ s, (X - C (x j)) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
  have h1 : ∀ Q : ℂ[X], (derivative ((X - C (x k)) * Q)).eval (x k) = Q.eval (x k) := by
    intro Q
    simp [derivative_mul]
  have h2 : ∀ Q : ℂ[X], (derivative (derivative ((X - C (x k)) * Q))).eval (x k) =
      2 * (derivative Q).eval (x k) := by
    intro Q
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      derivative_add, derivative_one, zero_mul, zero_add, eval_add, eval_mul, eval_sub, eval_X,
      eval_C, sub_self]
    ring
  rw [hP, h1, h2, mul_assoc]
  congr 1
  rw [derivative_prod_finset, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≠ k := Finset.ne_of_mem_erase hi
  have hne : x k - x i ≠ 0 := sub_ne_zero.mpr fun h => hik (hx h).symm
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, eval_prod, eval_sub,
    eval_X, eval_C]
  rw [← Finset.mul_prod_erase s (fun b => x k - x b) hi]
  field_simp
