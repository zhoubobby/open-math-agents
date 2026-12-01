import OMAStatements.S_mo_426901
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_426901.main := by
  intro C _ _ A B X i j _ _ _ _ hinit
  apply Preadditive.mono_of_cancel_zero
  intro T g hg
  let p1 : A ⨿ B ⟶ A := coprod.desc (𝟙 A) 0
  let p2 : A ⨿ B ⟶ B := coprod.desc 0 (𝟙 B)
  have hid : p1 ≫ coprod.inl + p2 ≫ coprod.inr = 𝟙 _ := by
    apply coprod.hom_ext <;>
      simp only [p1, p2, Preadditive.comp_add, ← Category.assoc, coprod.inl_desc, coprod.inr_desc,
        Limits.zero_comp, Category.id_comp, Category.comp_id, add_zero, zero_add]
  have hdec : g = (g ≫ p1) ≫ coprod.inl + (g ≫ p2) ≫ coprod.inr := by
    rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, hid, Category.comp_id]
  have h1 : (g ≫ p1) ≫ i = (-(g ≫ p2)) ≫ j := by
    have := hg
    rw [hdec] at this
    simp only [Preadditive.add_comp, Category.assoc, coprod.inl_desc, coprod.inr_desc] at this
    rw [Preadditive.neg_comp, Category.assoc, Category.assoc]
    exact eq_neg_of_add_eq_zero_left this
  have hf : pullback.fst i j = 0 := hinit.hom_ext _ _
  have hs : pullback.snd i j = 0 := hinit.hom_ext _ _
  have ha : g ≫ p1 = 0 := by
    rw [← pullback.lift_fst _ _ h1, hf, Limits.comp_zero]
  have hb : g ≫ p2 = 0 := by
    have := pullback.lift_snd _ _ h1
    rw [hs, Limits.comp_zero] at this
    exact neg_eq_zero.mp this.symm
  rw [hdec, ha, hb]
  simp
