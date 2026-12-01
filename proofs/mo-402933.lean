import OMAStatements.S_mo_402933
import Mathlib

open Matrix

def OMA.A1_402933 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, 0; 0, 0, 1]
def OMA.A2_402933 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, 0]
def OMA.A3_402933 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 0; 0, 0, 0]

/-- `A₁ = diag(0, 0, 1)`, `A₂ = diag(1, -1, 0)`, `A₃ = E₁₂ + E₂₁`. The constraints `u₁² = u₂²`, `u₁ u₂ = 0` force
`u = ± e₃`, so the QCQP minimum is `1`. In the SDP the first two diagonal entries are `t₁ - λ` and `-t₁ - λ`, so
`λ ≤ 0`, and `λ = 0` is feasible: the SDP maximum is `0`. -/
theorem OMA.solution : type_of% @OMA.S_mo_402933.main := by
  refine ⟨3, le_refl _, OMA.A1_402933, OMA.A2_402933, OMA.A3_402933, ?_, ?_, ?_, 1, 0, ?_, ?_, one_ne_zero⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · constructor
    · refine ⟨![0, 0, 1], ?_, ?_, ?_, ?_⟩ <;>
        simp [OMA.A1_402933, OMA.A2_402933, OMA.A3_402933, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    · rintro x ⟨u, h1, h2, h3, rfl⟩
      have e1 : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 := by
        have h := h1
        simp [dotProduct, Fin.sum_univ_three] at h
        linarith
      have e2 : u 0 * u 0 - u 1 * u 1 = 0 := by
        have h := h2
        simp [OMA.A2_402933, dotProduct, Matrix.mulVec, Fin.sum_univ_three] at h
        linarith
      have e3 : u 0 * u 1 = 0 := by
        have h := h3
        simp [OMA.A3_402933, dotProduct, Matrix.mulVec, Fin.sum_univ_three] at h
        linarith
      have e0 : u ⬝ᵥ (OMA.A1_402933 *ᵥ u) = u 2 * u 2 := by
        simp [OMA.A1_402933, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      rw [e0]
      rcases mul_eq_zero.mp e3 with h | h <;> rw [h] at e1 e2 <;> linarith
  · constructor
    · refine ⟨0, 0, ?_⟩
      have e : (OMA.A1_402933 + (0 : ℝ) • OMA.A2_402933 + (0 : ℝ) • OMA.A3_402933 -
          (0 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = Matrix.diagonal ![0, 0, 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [OMA.A1_402933, Matrix.diagonal]
      rw [e, Matrix.posSemidef_diagonal_iff]
      intro i
      fin_cases i <;> simp
    · rintro l ⟨t1, t2, hM⟩
      have h00 := hM.diag_nonneg (i := 0)
      have h11 := hM.diag_nonneg (i := 1)
      simp [OMA.A1_402933, OMA.A2_402933, OMA.A3_402933] at h00 h11
      linarith
