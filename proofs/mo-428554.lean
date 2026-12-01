import OMAStatements.S_mo_428554
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_428554.main := by
  intro n
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.uIoc (0 : ℝ) 1 →
      (1 - x ^ n) / (1 - x) = ∑ k ∈ Finset.range n, x ^ k := by
    have h1 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by
      rw [ae_iff]; simp
    filter_upwards [h1] with x hx _
    rw [div_eq_iff (sub_ne_zero.mpr (Ne.symm hx)), mul_comm, mul_neg_geom_sum]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_finsetSum]
  · simp only [integral_pow, one_pow, ne_eq, add_eq_zero, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, sub_zero]
    rw [show Finset.Icc 1 n = Finset.Ico (0 + 1) (n + 1) by
      ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
      ← Finset.sum_Ico_add' (fun k : ℕ => (1 : ℝ) / (k : ℝ)) 0 n 1, Finset.range_eq_Ico]
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    ring
  · intro k _
    exact (continuous_pow k).intervalIntegrable 0 1
