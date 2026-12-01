import OMAStatements.S_mo_476950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_476950.main := by
  intro X _ f g hf hg hfg p
  have hff : ∀ x, f (f x) = f x := fun x => DFunLike.congr_fun hf x
  have hgg : ∀ x, g (g x) = g x := fun x => DFunLike.congr_fun hg x
  have hc : ∀ x, f (g x) = g (f x) := fun x => DFunLike.congr_fun hfg x
  have hp : ∀ x, p x = f (g x) := fun x => rfl
  have hpf : p.comp f = p := by
    ext x; simp only [sSupHom.comp_apply, hp]; rw [← hc x, hff]
  have hpg : p.comp g = p := by
    ext x; simp only [sSupHom.comp_apply, hp, hgg]
  refine ⟨?_, ?_, hpf, hpg, ?_⟩
  · ext x; simp only [sSupHom.comp_apply, hp]; rw [← hc (g x), hff, hgg]
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      rw [hp]
      refine ⟨hff _, ?_⟩
      rw [← hc, hgg]
    · rintro ⟨h1, h2⟩
      exact ⟨x, by rw [hp, h2, h1]⟩
  · intro Y _ q
    constructor
    · rintro ⟨h1, h2⟩
      ext x
      have e1 := DFunLike.congr_fun h1 (g x)
      have e2 := DFunLike.congr_fun h2 x
      simp only [sSupHom.comp_apply] at e1 e2 ⊢
      rw [hp, e1, e2]
    · intro h
      refine ⟨?_, ?_⟩
      · rw [← h, sSupHom.comp_assoc, hpf]
      · rw [← h, sSupHom.comp_assoc, hpg]
