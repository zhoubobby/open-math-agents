import OMAStatements.S_mo_377575
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_377575.main := by
  rintro ⟨Q, U, hQ, hU, hA⟩
  have hQ' : Q.transpose * Q = 1 := mul_eq_one_comm.mp hQ
  have hAQ : !![2 * Complex.I, 1; 1, 0] * Q = Q * U := by
    rw [hA, Matrix.mul_assoc, Matrix.mul_assoc, hQ', Matrix.mul_one]
  have hU10 : U 1 0 = 0 := hU 1 0 (by decide)
  have e1 := congrFun (congrFun hAQ 0) 0
  have e2 := congrFun (congrFun hAQ 1) 0
  have e3 := congrFun (congrFun hQ' 0) 0
  simp only [mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one, head_cons, transpose_apply, one_apply_eq, hU10, mul_zero,
    add_zero, one_mul, zero_mul, Matrix.cons_val] at e1 e2 e3
  set q0 := Q 0 0
  set q1 := Q 1 0
  set l := U 0 0
  have hkey : q1 * (l - Complex.I) ^ 2 = 0 := by
    linear_combination (-1 : ℂ) * e1 + (2 * Complex.I - l) * e2 + q1 * Complex.I_sq
  rcases mul_eq_zero.mp hkey with h | h
  · have h0 : q0 = 0 := by rw [e2, h, zero_mul]
    rw [h0, h] at e3
    norm_num at e3
  · have hl : l = Complex.I := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
      linear_combination this
    have h0 : q0 = Complex.I * q1 := by rw [e2, hl, mul_comm]
    rw [h0] at e3
    have : (1 : ℂ) = 0 := by
      linear_combination -e3 + q1 ^ 2 * Complex.I_sq
    exact one_ne_zero this
