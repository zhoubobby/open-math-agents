import OMAStatements.S_mo_130128
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_130128.main := by
  let B : Matrix (Fin 3) (Fin 3) ℝ := !![1, 3/5, 1/3; 0, 4/5, -2/3; 0, 0, 2/3]
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![1, 3/5, 1/3; 3/5, 1, -1/3; 1/3, -1/3, 1]
  have hAB : A = Bᴴ * B := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
  have hBu : IsUnit B := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_three]
    simp [B]
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [hAB]
    exact Matrix.PosDef.conjTranspose_mul_self B (Matrix.mulVec_injective_iff_isUnit.mpr hBu)
  · intro i; fin_cases i <;> simp [A]
  · rintro ⟨r, hr, M, d, hA⟩
    have e01 := congrFun (congrFun hA 0) 1
    have e02 := congrFun (congrFun hA 0) 2
    have e12 := congrFun (congrFun hA 1) 2
    interval_cases r
    · simp [A, Matrix.mul_apply] at e01
    · simp [A, Matrix.mul_apply, Matrix.diagonal] at e01 e02 e12
      have h : (3 / 5 : ℝ) * 3⁻¹ * (-1 / 3) = (M 0 0 * M 1 0 * M 2 0) ^ 2 := by
        rw [e01, e02, e12]; ring
      have := sq_nonneg (M 0 0 * M 1 0 * M 2 0)
      have h2 : (3 / 5 : ℝ) * 3⁻¹ * (-1 / 3) < 0 := by norm_num
      linarith
