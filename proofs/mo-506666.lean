import OMAStatements.S_mo_506666
import Mathlib

open CategoryTheory MonoidalCategory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506666.main) := by
  intro h
  letI : CartesianMonoidalCategory Prop := CartesianMonoidalCategory.ofHasFiniteProducts
  letI : BraidedCategory Prop := .ofCartesianMonoidalCategory
  obtain ⟨T⟩ := h Prop
  let f : (True ⊗ False : Prop) ⟶ (False ⊗ False : Prop) :=
    CartesianMonoidalCategory.snd True False ≫ homOfLE (fun hf => hf.elim)
  exact (leOfHom (T.tr f)) trivial
