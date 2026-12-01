import OMAStatements.S_mo_286138
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_286138.main := by
  intro G _
  have hsurj : Function.Surjective (FreeGroup.lift (id : G → G)) := fun g =>
    ⟨FreeGroup.of g, by simp⟩
  exact ⟨FreeGroup G, inferInstance, inferInstance, (FreeGroup.lift (id : G → G)).ker,
    inferInstance, inferInstance, ⟨QuotientGroup.quotientKerEquivOfSurjective _ hsurj⟩⟩
