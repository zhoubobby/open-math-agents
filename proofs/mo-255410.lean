import OMAStatements.S_mo_255410
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_255410.main := by
  intro n b s hc hs hv
  haveI : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  have fund := ZSpan.isAddFundamentalDomain' b MeasureTheory.volume
  have h2 : MeasureTheory.volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin n → ℝ)
      < MeasureTheory.volume s := by
    rw [ZSpan.volume_fundamentalDomain, Module.finrank_fin_fun]; exact hv
  obtain ⟨x, hx0, hxs⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund hs hc h2
  refine ⟨x, x.2, ?_, hxs⟩
  intro h
  exact hx0 (Subtype.ext h)
