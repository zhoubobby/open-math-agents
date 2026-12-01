import OMAStatements.S_mo_243842
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_243842.main := by
  intro R M _ _ _
  refine ⟨⟨M, Finsupp.linearCombination R id, fun m => ⟨Finsupp.single m 1, by simp⟩⟩, ?_⟩
  obtain ⟨P⟩ := EnoughInjectives.presentation (ModuleCat.of R M)
  haveI := P.injective
  haveI := P.mono
  refine ⟨P.J, inferInstance, inferInstance, ?_, P.f.hom, ?_⟩
  · exact Module.injective_module_of_injective_object R P.J
  · exact (ModuleCat.mono_iff_injective P.f).mp P.mono
