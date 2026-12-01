import OMAStatements.S_mo_243022
import Mathlib

/-- The two-element null semigroup: every product is `false`. -/
def OMA.nullSemigroup : Semigroup Bool where
  mul := fun _ _ => false
  mul_assoc := fun _ _ _ => rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243022.main) := by
  intro h
  have h1 := @h Bool OMA.nullSemigroup (fun _ _ => true) (fun _ _ _ => rfl) (fun _ _ => rfl)
    true true true
  have h2 : true = false := h1
  exact Bool.noConfusion h2
