import OMAStatements.S_mo_363036
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_363036.main := by
  have hc : IsCompact ({0, 1} : Set ℝ) := (Set.toFinite _).isCompact
  have : CompactSpace ↥({0, 1} : Set ℝ) := isCompact_iff_compactSpace.mp hc
  refine ⟨↥({0, 1} : Set ℝ), inferInstance, ⟨⟨0, by simp⟩⟩, isCompact_univ,
    fun x => ⟨1 - x.1, ?_⟩, ?_, ?_⟩
  · rcases x.2 with h | h <;> simp_all
  · exact Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
  · intro x h
    have := congrArg Subtype.val h
    have hx := x.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h' | h' <;> linarith
