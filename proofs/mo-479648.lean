import OMAStatements.S_mo_479648
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_479648.main := by
  refine ⟨fun W _ V hmono => ⟨fun h w => ?_, fun h u v huv => ?_⟩, ?_⟩
  · by_cases hw : V w
    · exact Or.inl hw
    · exact Or.inr fun v hv hV => hw ((h w v hv).mpr hV)
  · refine ⟨hmono u v huv, fun hv => ?_⟩
    rcases h u with hu | hu
    · exact hu
    · exact absurd hv (hu v huv)
  · refine ⟨Bool, inferInstance, fun b => b = true, fun u v huv hu => ?_, false, ?_⟩
    · subst hu; exact le_antisymm (le_top) huv |>.symm ▸ rfl
    · rintro (h | h)
      · exact Bool.false_ne_true h
      · exact h true (by decide) rfl
