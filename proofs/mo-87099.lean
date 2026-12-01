import OMAStatements.S_mo_87099
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_87099.main := by
  intro d n A B
  have h1 : (A * Bᵀ) * (A * Bᵀ)ᵀ = A * Bᵀ * B * Aᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  have h2 : Polynomial.X ^ n * ((A * Bᵀ) * (A * Bᵀ)ᵀ).charpoly =
      Polynomial.X ^ d * (Aᵀ * A * (Bᵀ * B)).charpoly := by
    have h := Matrix.charpoly_mul_comm' A (Bᵀ * B * Aᵀ)
    simp only [Fintype.card_fin] at h
    rw [h1, show A * Bᵀ * B * Aᵀ = A * (Bᵀ * B * Aᵀ) by simp only [Matrix.mul_assoc], h,
      show Bᵀ * B * Aᵀ * A = (Bᵀ * B) * (Aᵀ * A) by simp only [Matrix.mul_assoc],
      Matrix.charpoly_mul_comm]
  refine ⟨h1, h2, fun μ hμ => ?_⟩
  have he := congrArg (Polynomial.eval μ) h2
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at he
  have hn : μ ^ n ≠ 0 := pow_ne_zero _ hμ
  have hd : μ ^ d ≠ 0 := pow_ne_zero _ hμ
  simp only [Polynomial.IsRoot.def]
  constructor
  · intro hp
    rw [hp, mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hd
  · intro hq
    rw [hq, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hn
