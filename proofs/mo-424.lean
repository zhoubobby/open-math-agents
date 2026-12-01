import OMAStatements.S_mo_424
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_424.main := by
  intro G _ _ _ _ _ _ X _ _ _ _ _
  have hfin : Finite X := by
    rcases isEmpty_or_nonempty X with h | ⟨⟨a⟩⟩
    · infer_instance
    · have hsurj : Function.Surjective (fun g : G => g • a) := fun b =>
        MulAction.exists_smul_eq G a b
      have hK : IsCompact (Set.univ : Set X) := by
        rw [← Set.range_eq_univ.mpr hsurj, ← Set.image_univ]
        exact isCompact_univ.image (continuous_id.smul continuous_const)
      exact Set.finite_univ_iff.mp hK.finite_of_discrete
  exact ⟨hfin, fun g a => Set.toFinite _⟩
