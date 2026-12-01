import OMAStatements.S_mo_94078
import Mathlib

open scoped Matrix.Norms.Operator NNReal ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_94078.main := by
  intro n _ A D B C
  have hB : ∀ i j, ‖B i j‖₊ = ‖A i j‖₊ ^ 2 := by
    intro i j
    show ‖(((‖A i j‖₊ ^ 2 : ℝ≥0) : ℝ) : ℂ)‖₊ = _
    ext
    simp
  have hC : ∀ i j, ‖C i j‖₊ = ‖D i j‖₊ ^ 2 := by
    intro i j
    show ‖(((‖D i j‖₊ ^ 2 : ℝ≥0) : ℝ) : ℂ)‖₊ = _
    ext
    simp
  refine ⟨?_, fun j => Finset.sum_congr rfl fun i _ => hB i j, ?_⟩
  · refine (spectrum.spectralRadius_le_nnnorm B).trans ?_
    rw [Matrix.linfty_opNNNorm_def]
    simp_rw [hB]
    exact le_rfl
  · intro j
    have hBC : ∀ i, ‖(B * C) i j‖₊ = ∑ k, ‖A i k‖₊ ^ 2 * ‖D k j‖₊ ^ 2 := by
      intro i
      rw [Matrix.mul_apply]
      have : ∑ k, B i k * C k j = (((∑ k, ‖A i k‖₊ ^ 2 * ‖D k j‖₊ ^ 2 : ℝ≥0) : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [B, C, OMA.S_mo_94078.squaredMagnitudes]
      rw [this]
      ext
      rw [coe_nnnorm, Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    simp_rw [hBC]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
