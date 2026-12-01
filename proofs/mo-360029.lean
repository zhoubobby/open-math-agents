import OMAStatements.S_mo_360029
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_360029.main := by
  intro p F _ _ hp hcard χ hχ
  dsimp only
  change jacobiSum χ χ = _
  split_ifs with h
  · have hinv : χ⁻¹ = χ := inv_eq_of_mul_eq_one_right h
    have hJ := jacobiSum_nontrivial_inv hχ
    rw [hinv] at hJ
    rw [hJ]
    have hmod : Fintype.card F % 4 ≠ 3 := by
      rw [hcard]
      rcases Nat.even_or_odd p with ⟨k, hk⟩ | ⟨k, hk⟩ <;> subst hk <;> ring_nf <;> omega
    obtain ⟨s, hs⟩ := FiniteField.isSquare_neg_one_iff.mpr hmod
    have hs0 : IsUnit s := by
      apply Ne.isUnit
      rintro rfl
      simp at hs
    have hm1 : χ (-1) = 1 := by
      have := congrArg (fun φ : MulChar F ℂ => φ s) h
      simp only [MulChar.coeToFun_mul, Pi.mul_apply, MulChar.one_apply hs0] at this
      rw [hs, map_mul, this]
    rw [hm1]
  · rw [sq]
    apply jacobiSum_eq_gaussSum_mul_gaussSum_div_gaussSum _ h
      (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F)
    rw [hcard]
    exact_mod_cast pow_ne_zero 2 hp.ne_zero
