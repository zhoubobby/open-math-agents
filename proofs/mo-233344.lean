import OMAStatements.S_mo_233344
import Mathlib

open Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_233344.main := by
  intro n M d _ hA
  set A := M + diagonal d with hAdef
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hAinv : A * A⁻¹ = 1 := mul_nonsing_inv A hu
  have key : A.map C + (X : ℝ[X]) • M.map C = A.map C * (1 + (X : ℝ[X]) • (A⁻¹ * M).map C) := by
    rw [mul_add, mul_one, mul_smul_comm, ← Matrix.map_mul, ← mul_assoc, hAinv, one_mul]
  rw [key, det_mul, show (A.map C).det = C A.det from (RingHom.map_det C A).symm,
    coeff_C_mul, coeff_det_one_add_X_smul_one,
    trace_mul_comm A⁻¹ M]
  field_simp
