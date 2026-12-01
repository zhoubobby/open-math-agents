import OMAStatements.S_mo_250310
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_250310.main := by
  intro n r hrn H α
  dsimp only
  have hW : ∑ i : Fin r, α i • Matrix.vecMulVec (fun j => H j i) (fun j => star (H j i)) =
      H * Matrix.diagonal α * H.conjTranspose := by
    ext j k
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.conjTranspose_apply, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  have hX : ∀ k : ℕ, (Polynomial.X : Polynomial ℂ) ^ k ≠ 0 := fun k => pow_ne_zero _ Polynomial.X_ne_zero
  have key : ∀ D : Matrix (Fin r) (Fin r) ℂ,
      (H * D * H.conjTranspose).charpoly = Polynomial.X ^ (n - r) * (D * (H.conjTranspose * H)).charpoly := by
    intro D
    have h := Matrix.charpoly_mul_comm' H (D * H.conjTranspose)
    simp only [Fintype.card_fin] at h
    rw [← Matrix.mul_assoc, Matrix.mul_assoc D] at h
    apply mul_left_cancel₀ (hX r)
    rw [h, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hrn]
  refine ⟨hW, ?_, ?_⟩
  · rw [hW, key]
  · have := key 1
    simpa using this
