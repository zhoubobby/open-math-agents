import OMAStatements.S_mo_52952
import Mathlib

open MeasureTheory Filter Set Metric in
open scoped ENNReal Topology in
theorem OMA.solution : type_of% @OMA.S_mo_52952.main := by
  intro d Ω hΩ
  have hfb : Bornology.IsBounded (frontier Ω) := hΩ.closure.subset frontier_subset_closure
  have hfin : ∃ R > 0, volume (thickening R (frontier Ω)) ≠ ∞ :=
    ⟨1, one_pos, (hfb.thickening.measure_lt_top).ne⟩
  have ht := tendsto_measure_thickening_of_isClosed hfin isClosed_frontier
  constructor
  · intro h0; rwa [h0] at ht
  · intro h
    exact tendsto_nhds_unique ht h
