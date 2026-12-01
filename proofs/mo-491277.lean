import OMAStatements.S_mo_491277
import Mathlib

open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_491277.main := by
  intro n A _ hfr B _
  apply BoxIntegral.integrable_of_bounded_and_ae_continuous
  · refine ⟨1, fun x _ => ?_⟩
    by_cases hx : x ∈ A <;> simp [Set.indicator, hx]
  · have hae : ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), x ∉ frontier A :=
      measure_eq_zero_iff_ae_notMem.mp hfr
    filter_upwards [hae] with x hx
    rw [frontier, Set.mem_diff, not_and_or, not_not] at hx
    by_cases hint : x ∈ interior A
    · have h1 : A.indicator (fun _ => (1 : ℝ)) =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [mem_interior_iff_mem_nhds.mp hint] with y hy
        simp [Set.indicator, hy]
      exact (continuousAt_const).congr h1.symm
    · have hcl : x ∉ closure A := by
        rcases hx with h | h
        · exact h
        · exact absurd h hint
      have h2 : (closure A)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hcl
      have h1 : A.indicator (fun _ => (1 : ℝ)) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [h2] with y hy
        have : y ∉ A := fun h => hy (subset_closure h)
        simp [Set.indicator, this]
      exact (continuousAt_const).congr h1.symm
