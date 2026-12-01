import OMAStatements.S_mo_500098
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_500098.main := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := !![4, 15; -15, -56]
  let N : Matrix (Fin 2) (Fin 2) ℤ := !![-56, -15; 15, 4]
  have hMN : M * N = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, N, Matrix.mul_apply, Fin.sum_univ_two]
  have hNM : N * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, N, Matrix.mul_apply, Fin.sum_univ_two]
  let A : GL (Fin 2) ℤ := ⟨M, N, hMN, hNM⟩
  have hAv : (A : Matrix (Fin 2) (Fin 2) ℤ) = M := rfl
  have hAinv : ((A⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = N := rfl
  refine ⟨A, ?_, ?_⟩
  · intro X
    rw [hAv, hAinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, N, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> push_cast <;>
      ring_nf <;> reduce_mod_char <;> try (ring_nf; reduce_mod_char)
  · intro B hB
    constructor
    · rintro rfl
      have := congrFun (congrFun hB 0) 0
      rw [hAv] at this
      simp [M] at this
      revert this; decide
    · intro hBA
      have := congrFun (congrFun hB 0) 0
      rw [hBA, Units.val_neg, hAv] at this
      simp [M] at this
      revert this; decide
