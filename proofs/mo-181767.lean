import OMAStatements.S_mo_181767
import Mathlib

open OMA.S_mo_181767 in
theorem OMA.solution : type_of% @OMA.S_mo_181767.main := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    revert v
    decide +kernel
  · intro v w h
    rw [← Set.toFinset_card]
    revert v w
    decide +kernel
  · intro v w hne h
    rw [← Set.toFinset_card]
    revert v w
    decide +kernel
