import OMAStatements.S_mo_330294
import Mathlib

open OMA.S_mo_330294 in
theorem OMA.solution : type_of% @OMA.S_mo_330294.main := by
  constructor
  · intro ε hε
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![((ε / 2 : ℝ) : ℂ), 0; 0, 1]
    let C : Matrix (Fin 2) (Fin 2) ℂ := !![1, ((ε / 2 : ℝ) : ℂ); 0, 1]
    have hne : ((ε / 2 : ℝ) : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero]; linarith
    have hdet : IsUnit A.det := by
      rw [isUnit_iff_ne_zero, Matrix.det_fin_two_of]; simpa using hne
    have hCA : A * B = C * A := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, C, Matrix.mul_apply, Fin.sum_univ_two]
    have hABA : A * B * A⁻¹ = C := by
      rw [hCA, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    refine ⟨A, hdet, ?_⟩
    rw [hABA]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [C, abs_of_pos hε] <;> linarith
  · rintro ⟨A, hdet, h⟩
    have hB : B = 1 := by
      have : A⁻¹ * (A * B * A⁻¹) * A = B := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one,
          ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      rw [← this, h, Matrix.mul_one, Matrix.nonsing_inv_mul _ hdet]
    have := congrFun (congrFun hB 0) 1
    simp [B] at this
