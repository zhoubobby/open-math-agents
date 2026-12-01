import OMAStatements.S_mo_406909
import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406909.main) := by
  intro h
  let _ : Category.{0} (ULift.{u_1} Prop) := uliftCategory Prop
  let D := ULiftHom.{u_2} (ULift.{u_1} Prop)
  let E : Prop ≌ D := ULiftHomULiftCategory.equiv Prop
  let G : Propᵒᵖ ⥤ Prop :=
    { obj := fun p => ¬ p.unop
      map := fun {p q} f => homOfLE (fun hp hq => hp (leOfHom f.unop hq)) }
  let F : Dᵒᵖ ⥤ D ⥤ D := E.inverse.op ⋙ G ⋙ E.functor ⋙ Functor.const D
  have _ : HasEnd F := Adjunction.hasLimit_of_comp_equivalence _ E.inverse
  obtain ⟨e⟩ := h D F
  have h1 : E.inverse.obj (end_ F) ≤ ¬ True :=
    leOfHom (E.inverse.map (end_.π F (E.functor.obj True)))
  have h2 : (¬ E.inverse.obj (end_ F)) ≤ E.inverse.obj (end_ F) := leOfHom (E.inverse.map e.hom)
  have h3 : ¬ E.inverse.obj (end_ F) := fun x => h1 x trivial
  exact h3 (h2 h3)
