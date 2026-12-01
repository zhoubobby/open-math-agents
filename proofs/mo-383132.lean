import OMAStatements.S_mo_383132
import Mathlib

open Matrix Unitary in
theorem OMA.solution : type_of% @OMA.S_mo_383132.main := by
  intro n A hA s hs h U d B
  have hev : ∀ i, 0 < h.eigenvalues i := fun i => hA.eigenvalues_pos i
  have hdpos : ∀ i, 0 < d i := by
    intro i
    simp only [d, OMA.S_mo_383132.pooled]
    split_ifs
    · apply div_pos (Finset.sum_pos (fun j _ => hev j) hs)
      exact_mod_cast hs.card_pos
    · exact hev i
  have hspec : A = conjStarAlgAut ℝ _ U (diagonal h.eigenvalues) := by
    have := h.spectral_theorem
    have e : (RCLike.ofReal ∘ h.eigenvalues : Fin n → ℝ) = h.eigenvalues := by
      funext i; simp
    rw [e] at this
    exact this
  refine ⟨?_, ?_, ?_⟩
  · have hD : (diagonal d).PosDef := posDef_diagonal_iff.mpr hdpos
    have hinj : Function.Injective (U : Matrix (Fin n) (Fin n) ℝ).vecMul := by
      intro x y hxy
      have := congrArg (fun v => v ᵥ* (star U : Matrix (Fin n) (Fin n) ℝ)) hxy
      have hU : (U : Matrix (Fin n) (Fin n) ℝ) * star (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
        Unitary.mul_star_self_of_mem U.prop
      simp only [vecMul_vecMul, hU, vecMul_one] at this
      exact this
    have := hD.mul_mul_conjTranspose_same hinj
    simp only [B, conjStarAlgAut_apply]
    exact this
  · intro i hi j hj
    simp [d, OMA.S_mo_383132.pooled, hi, hj]
  · have hBA : B - A = conjStarAlgAut ℝ _ U (diagonal (d - h.eigenvalues)) := by
      have e2 : B - A = conjStarAlgAut ℝ _ U (diagonal d)
          - conjStarAlgAut ℝ _ U (diagonal h.eigenvalues) := by
        exact congrArg (B - ·) hspec
      rw [e2, ← map_sub]
      congr 1
      ext i j
      by_cases hij : i = j <;> simp [diagonal, hij]
    rw [hBA, ← map_mul, diagonal_mul_diagonal, conjStarAlgAut_apply, trace_mul_cycle,
      Unitary.star_mul_self_of_mem U.prop, Matrix.one_mul, trace_diagonal]
    simp [sq]
