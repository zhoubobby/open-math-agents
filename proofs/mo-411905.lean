import OMAStatements.S_mo_411905
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_411905.main := by
  refine ⟨?_, ?_⟩
  · intro n A _ ⟨w, hwpos, hdom⟩ μ hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hAv : ∀ i, ∑ j, (A i j : ℂ) * v j = μ * v i := by
      intro i
      have := congrFun hv.apply_eq_smul i
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using this
    have hv0 : v ≠ 0 := hv.2
    obtain ⟨j0, hj0⟩ : ∃ j, v j ≠ 0 := by
      by_contra h; push Not at h; exact hv0 (funext h)
    haveI : Nonempty (Fin n) := ⟨j0⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖ / w j)
      Finset.univ_nonempty
    have hri : 0 < ‖v i‖ / w i := by
      have : 0 < ‖v j0‖ / w j0 := div_pos (norm_pos_iff.mpr hj0) (hwpos j0)
      exact lt_of_lt_of_le this (hi j0 (Finset.mem_univ _))
    have hvi : 0 < ‖v i‖ := by
      have := hri; rw [div_pos_iff] at this
      rcases this with h | h
      · exact h.1
      · exact absurd h.2 (not_lt.mpr (hwpos i).le)
    have hsplit := hAv i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsplit
    have heq : (μ - A i i) * v i = ∑ j ∈ Finset.univ.erase i, (A i j : ℂ) * v j := by
      linear_combination -hsplit
    have hbound : ‖μ - A i i‖ * ‖v i‖ ≤ (‖v i‖ / w i) * ∑ j ∈ Finset.univ.erase i, |A i j| * w j := by
      rw [← norm_mul, heq]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hj := hi j (Finset.mem_univ _)
      have hwj := hwpos j
      have : ‖v j‖ ≤ ‖v i‖ / w i * w j := by
        rw [div_le_iff₀ hwj] at hj; exact hj
      nlinarith [abs_nonneg (A i j)]
    have hlt : ‖μ - A i i‖ * ‖v i‖ < A i i * ‖v i‖ := by
      calc ‖μ - A i i‖ * ‖v i‖ ≤ _ := hbound
        _ < (‖v i‖ / w i) * (A i i * w i) := mul_lt_mul_of_pos_left (hdom i) hri
        _ = A i i * ‖v i‖ := by field_simp [(hwpos i).ne']
    have h2 : ‖μ - A i i‖ < A i i := lt_of_mul_lt_mul_right hlt hvi.le
    have h3 : |(μ - A i i).re| ≤ ‖μ - A i i‖ := Complex.abs_re_le_norm _
    simp only [Complex.sub_re, Complex.ofReal_re] at h3
    have := neg_abs_le (μ.re - A i i)
    linarith
  · refine ⟨!![1, 2; 2, 10], ?_, ?_, ⟨0, ?_⟩, ![1, 3 / 10], ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> rfl
    · intro i; fin_cases i <;> norm_num
    · simp [OMA.S_mo_411905.rowRadius]
      try norm_num
    · intro i; fin_cases i <;> norm_num
    · intro i
      fin_cases i <;> simp [Finset.sum_erase_eq_sub, Fin.sum_univ_two] <;> norm_num
