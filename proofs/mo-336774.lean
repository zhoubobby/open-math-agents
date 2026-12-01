import OMAStatements.S_mo_336774
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_336774.main := by
  intro E _ _ U hU h0 hconv hb
  have hnhds : U ∈ nhds (0 : E) := hU.mem_nhds h0
  have habs : Absorbent ℝ U := absorbent_nhds_zero hnhds
  have hvn : Bornology.IsVonNBounded ℝ U := NormedSpace.isVonNBounded_of_isBounded ℝ hb
  refine ⟨continuous_gauge hconv hnhds, fun x => ⟨gauge_nonneg x, gauge_eq_zero habs hvn⟩,
    fun r x hr => ?_, fun x y => gauge_add_le hconv habs x y, ?_⟩
  · rw [gauge_smul_of_nonneg hr, smul_eq_mul]
  · rw [setOfPred_gauge_lt_one_eq_interior hconv hnhds, hU.interior_eq]
