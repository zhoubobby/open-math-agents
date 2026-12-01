import OMAStatements.S_mo_462702
import Mathlib

open Matrix MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_462702.main := by
  let d : (Fin 2 → Fin 2 ⊕ Fin 2) → MvPolynomial ((Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2)) ℚ := fun e =>
    X (e 0, e 0) * X (e 1, e 1) - X (e 0, e 1) * X (e 1, e 0)
  have hd : ∀ e, IsHomogeneous (d e) 2 := by
    intro e
    exact ((isHomogeneous_X ℚ _).mul (isHomogeneous_X ℚ _)).sub
      ((isHomogeneous_X ℚ _).mul (isHomogeneous_X ℚ _))
  refine ⟨!![d (fun i => Sum.inl i), 0; 0, d (fun i => Sum.inr i)], ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, of_apply, cons_val',
      cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, head_cons] <;>
      first | exact hd _ | exact isHomogeneous_zero _ _ _
  · intro A B D M
    rw [det_fin_two, Matrix.det_fromBlocks_zero₂₁, det_fin_two, det_fin_two]
    simp [d, M]
