import OMAStatements.S_mo_320744
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_320744.main := by
  rintro ⟨g, hg⟩
  let D : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
    ⟨!![2, 0; 0, 1/2], by rw [Matrix.det_fin_two]; norm_num⟩
  have hD : D ∈ {M : Matrix.SpecialLinearGroup (Fin 2) ℝ | (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 ∧
      (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0} := by
    show (D : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 ∧ (D : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0
    simp [D]
  have hmem := hg ▸ Set.mem_image_of_mem (fun M => g * M * g⁻¹) hD
  simp only [Set.mem_ofPred_eq] at hmem
  obtain ⟨had, hbc⟩ := hmem
  set N := g * D * g⁻¹ with hN
  have htr : Matrix.trace (N : Matrix (Fin 2) (Fin 2) ℝ) = 5 / 2 := by
    rw [hN, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
    simp [D, Matrix.trace_fin_two]
    norm_num
  have hdet := N.2
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.trace_fin_two] at htr
  rw [had] at htr hdet
  rw [hbc] at hdet
  nlinarith [sq_nonneg ((N : Matrix (Fin 2) (Fin 2) ℝ) 1 0), sq_nonneg ((N : Matrix (Fin 2) (Fin 2) ℝ) 1 1)]
