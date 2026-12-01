import OMAStatements.S_mo_83982
import Mathlib

open OMA.S_mo_83982 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_83982.main := by
  have hform : ∀ (g : Matrix (Fin 9) (Fin 9) ℤ) (a b : Fin 9 → ℤ),
      (g *ᵥ a) ⬝ᵥ (Q *ᵥ (g *ᵥ b)) = a ⬝ᵥ ((gᵀ * Q * g) *ᵥ b) := by
    intro g a b
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec a gᵀ,
      Matrix.vecMul_transpose]
  have L : ∀ g : Matrix (Fin 9) (Fin 9) ℤ, gᵀ * Q * g = Q → g *ᵥ u = v → False := by
    intro g hg hgu
    let e : Fin 9 → ℤ := Pi.single 0 1
    set w := g *ᵥ e with hw
    have hn : w ⬝ᵥ (Q *ᵥ w) = 1 := by
      rw [hw, hform, hg]
      simp [e, Q, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.diagonal]
    have ho : w ⬝ᵥ (Q *ᵥ v) = 0 := by
      rw [← hgu, hw, hform, hg]
      simp [e, Q, u, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.diagonal]
    simp [Q, v, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.diagonal] at hn ho
    obtain ⟨k0, h0⟩ := Int.even_mul_pred_self (w 0)
    obtain ⟨k1, h1⟩ := Int.even_mul_pred_self (w 1)
    obtain ⟨k2, h2⟩ := Int.even_mul_pred_self (w 2)
    obtain ⟨k3, h3⟩ := Int.even_mul_pred_self (w 3)
    obtain ⟨k4, h4⟩ := Int.even_mul_pred_self (w 4)
    obtain ⟨k5, h5⟩ := Int.even_mul_pred_self (w 5)
    obtain ⟨k6, h6⟩ := Int.even_mul_pred_self (w 6)
    obtain ⟨k7, h7⟩ := Int.even_mul_pred_self (w 7)
    obtain ⟨k8, h8⟩ := Int.even_mul_pred_self (w 8)
    have : (1 : ℤ) = 2 * (k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 - k8 + w 8) := by
      first
        | linear_combination (-1 : ℤ) * hn + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 - h8 + ho
        | linear_combination hn - h0 - h1 - h2 - h3 - h4 - h5 - h6 - h7 + h8 - ho
        | linear_combination (-1 : ℤ) * hn + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 - h8 - ho
        | linear_combination hn - h0 - h1 - h2 - h3 - h4 - h5 - h6 - h7 + h8 + ho
    omega
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨g, hg, hgu | hgv⟩
  · exact L g hg hgu
  · -- the inverse h = Q gᵀ Q maps u to v and preserves Q
    have hQQ : Q * Q = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Q, Matrix.diagonal, Matrix.mul_apply, Fin.sum_univ_succ]
    have hleft : (Q * gᵀ * Q) * g = 1 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc gᵀ, hg, hQQ]
    have hright : g * (Q * gᵀ * Q) = 1 := mul_eq_one_comm.mp hleft
    refine L (Q * gᵀ * Q) ?_ ?_
    · have : (Q * gᵀ * Q)ᵀ * Q * (Q * gᵀ * Q) = (Q * gᵀ * Q)ᵀ * (gᵀ * Q * g) * (Q * gᵀ * Q) := by
        rw [hg]
      rw [this]
      have ht : (Q * gᵀ * Q)ᵀ * gᵀ = 1 := by
        rw [← Matrix.transpose_mul, hright, Matrix.transpose_one]
      calc (Q * gᵀ * Q)ᵀ * (gᵀ * Q * g) * (Q * gᵀ * Q)
          = ((Q * gᵀ * Q)ᵀ * gᵀ) * Q * (g * (Q * gᵀ * Q)) := by
            simp only [Matrix.mul_assoc]
        _ = Q := by rw [ht, hright, Matrix.one_mul, Matrix.mul_one]
    · rw [← hgv, Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec]
