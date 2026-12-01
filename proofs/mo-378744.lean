import OMAStatements.S_mo_378744
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378744.main) := by
  rintro ⟨f, hf⟩
  have key : ∀ s : {s : Finset (Option (Fin 4)) // Even s.card},
      ∃ σ : Equiv.Perm (Fin 4), (σ 0 ≠ 0 ∨ σ 1 ≠ 1) ∧ s.1.image (Option.map σ) = s.1 := by
    decide +kernel
  obtain ⟨σ, hσ, hs⟩ := key (f (0, 1))
  have h1 := hf σ (0, 1)
  rw [hs] at h1
  have h2 := f.injective (Subtype.ext h1)
  simp only [Prod.mk.injEq] at h2
  rcases hσ with h | h
  · exact h h2.1
  · exact h h2.2
