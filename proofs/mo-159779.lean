import OMAStatements.S_mo_159779
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_159779.main := by
  intro n A B
  let P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := fromBlocks 1 1 1 (-1)
  let Q : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := (2⁻¹ : ℂ) • P
  have hPQ : P * Q = 1 := by
    simp only [P, Q, Matrix.mul_smul, fromBlocks_multiply, fromBlocks_smul, ← fromBlocks_one]
    congr 1 <;> (ext i j; simp [Matrix.one_apply]; try split_ifs <;> norm_num)
  have hM : fromBlocks A B B A = Q * (fromBlocks (A + B) 0 0 (A - B) * P) := by
    simp only [P, Q, Matrix.smul_mul, fromBlocks_multiply, fromBlocks_smul]
    congr 1 <;> (ext i j; simp; ring)
  have hc : (fromBlocks A B B A).charpoly = (A + B).charpoly * (A - B).charpoly := by
    rw [hM, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hPQ, Matrix.mul_one,
      charpoly_fromBlocks_zero₁₂]
  refine ⟨hc, fun μ => ?_⟩
  rw [hc, Polynomial.root_mul]
