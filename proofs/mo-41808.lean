import OMAStatements.S_mo_41808
import Mathlib

open Matrix Unitary in
theorem OMA.solution : type_of% @OMA.S_mo_41808.main := by
  intro n M hM h U D X S
  have hev : ∀ i, 0 ≤ h.eigenvalues i := fun i => hM.eigenvalues_nonneg i
  have hspec : M = (U : Matrix (Fin n) (Fin n) ℝ) * diagonal h.eigenvalues *
      (star U : Matrix (Fin n) (Fin n) ℝ) := by
    have := h.spectral_theorem
    have e : (RCLike.ofReal ∘ h.eigenvalues : Fin n → ℝ) = h.eigenvalues := by
      funext i; simp
    rw [e, conjStarAlgAut_apply] at this
    exact this
  have hUU : (star U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.star_mul_self_of_mem U.prop
  have hDD : D * D = diagonal h.eigenvalues := by
    simp only [D, diagonal_mul_diagonal, Function.comp]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hev i)
  have hstarT : (star U : Matrix (Fin n) (Fin n) ℝ) = (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hDT : Dᵀ = D := diagonal_transpose _
  refine ⟨?_, ?_, ?_⟩
  · simp only [X]
    rw [transpose_mul, hDT, ← hstarT, Matrix.mul_assoc, ← Matrix.mul_assoc D, hDD,
      ← Matrix.mul_assoc]
    exact hspec.symm
  · have hDpsd : D.PosSemidef := by
      simp only [D]
      apply PosSemidef.diagonal
      intro i
      exact Real.sqrt_nonneg _
    have := hDpsd.mul_mul_conjTranspose_same (U : Matrix (Fin n) (Fin n) ℝ)
    simp only [S, X]
    rw [star_eq_conjTranspose]
    exact this
  · simp only [S, X]
    calc (U : Matrix (Fin n) (Fin n) ℝ) * D * (star U : Matrix (Fin n) (Fin n) ℝ) *
          ((U : Matrix (Fin n) (Fin n) ℝ) * D * (star U : Matrix (Fin n) (Fin n) ℝ))
        = (U : Matrix (Fin n) (Fin n) ℝ) * D * ((star U : Matrix (Fin n) (Fin n) ℝ) *
          (U : Matrix (Fin n) (Fin n) ℝ)) * D * (star U : Matrix (Fin n) (Fin n) ℝ) := by
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix (Fin n) (Fin n) ℝ) * (D * D) * (star U : Matrix (Fin n) (Fin n) ℝ) := by
          rw [hUU, Matrix.mul_one, Matrix.mul_assoc _ D D]
      _ = M := by rw [hDD]; exact hspec.symm
