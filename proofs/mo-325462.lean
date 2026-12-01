import OMAStatements.S_mo_325462
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_325462.main := by
  rintro f hf ⟨C, hC⟩ n μ hμ ε hε
  set ν : Measure (Set.Icc (0 : ℝ) 1) := ∑ i, μ i with hν
  have hνfin : IsFiniteMeasure ν := by
    constructor
    rw [hν, Measure.coe_finsetSum, Finset.sum_apply]
    exact ENNReal.sum_lt_top.mpr fun i _ => measure_lt_top _ _
  have hle : ∀ i, μ i ≤ ν := by
    intro i
    rw [Measure.le_iff']
    intro s
    rw [hν, Measure.coe_finsetSum, Finset.sum_apply]
    exact Finset.single_le_sum (f := fun j => μ j s) (fun j _ => zero_le) (Finset.mem_univ i)
  have hbound : ∀ x, ‖f x‖ ≤ C := fun x => by rw [Real.norm_eq_abs]; exact hC x
  have hfi : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hbound)
  obtain ⟨g, hg, hgi⟩ := hfi.exists_boundedContinuous_integral_sub_le (half_pos hε)
  refine ⟨g.toContinuousMap, fun i => ?_⟩
  have hfin_i := hμ i
  have hfi_i : Integrable f (μ i) := Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hbound)
  have hgi_i : Integrable (fun x => g x) (μ i) := g.integrable (μ i)
  have hdiff : Integrable (fun x => |g x - f x|) ν := (hgi.sub hfi).abs
  calc |∫ x, g.toContinuousMap x ∂(μ i) - ∫ x, f x ∂(μ i)|
      = |∫ x, (g x - f x) ∂(μ i)| := by
        rw [integral_sub hgi_i hfi_i]; rfl
    _ ≤ ∫ x, |g x - f x| ∂(μ i) := abs_integral_le_integral_abs
    _ ≤ ∫ x, |g x - f x| ∂ν :=
        integral_mono_measure (hle i) (ae_of_all _ fun x => abs_nonneg _) hdiff
    _ = ∫ x, ‖f x - g x‖ ∂ν := by
        congr 1; funext x; rw [Real.norm_eq_abs, abs_sub_comm]
    _ ≤ ε / 2 := hg
    _ < ε := half_lt_self hε
