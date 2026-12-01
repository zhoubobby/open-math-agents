import OMAStatements.S_mo_162432
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_162432.main := by
  let A : Matrix (Fin 2) (Fin 2) ℤ_[2] := !![1, 0; 0, -1]
  let B : Matrix (Fin 2) (Fin 2) ℤ_[2] := !![0, 1; 1, 0]
  let P : Matrix (Fin 2) (Fin 2) ℚ_[2] := !![1, 1; 1, -1]
  have hAm : A.map PadicInt.toZMod = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A] <;> rfl
  have hBm : B.map PadicInt.toZMod = !![0, 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  refine ⟨A, B, P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two, isUnit_iff_ne_zero]
    simp [P]
    norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, P, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨!![1, 0; 0, 0], ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
    · rw [hAm, Matrix.mul_one, Matrix.one_mul]
  · rw [hBm]
    decide
