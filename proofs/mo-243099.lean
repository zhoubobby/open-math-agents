import OMAStatements.S_mo_243099
import Mathlib

open OMA.S_mo_243099 in
theorem OMA.solution : type_of% @OMA.S_mo_243099.main := by
  let X : Mat := !![0, -1; 1, 0]
  have hdet : X.det = 1 := by simp [X, Matrix.det_fin_two]
  have hXX : X * X = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two]
  have hinv : X⁻¹ = -X := by
    rw [Matrix.inv_eq_right_inv]
    rw [Matrix.mul_neg, hXX, neg_neg]
  refine ⟨-1, 1, X, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    simp [Matrix.one_apply_ne hij]
  · exact Matrix.isSymm_one
  · rw [hdet]; exact isUnit_one
  · rw [hinv]; simp
  · rintro ⟨H, hH⟩
    simp only [inv_one, Matrix.mul_one, Matrix.one_mul, neg_mul] at hH
    have := congrFun (congrFun hH 0) 0
    simp at this
    norm_num at this
