import OMAStatements.S_arxiv_2003_12123
import Mathlib

open OMA.S_arxiv_2003_12123 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_12123.main := by
  intro n lt ⟨hS, hmono, hcond⟩
  have htr : ∀ x y z, lt x y → lt y z → lt x z := fun x y z => @IsTrans.trans _ lt hS.toIsTrans x y z
  have hsymm : ∀ x y, Inc lt x y → Inc lt y x := fun x y ⟨h1, h2, h3⟩ => ⟨Ne.symm h1, h3, h2⟩
  have hcases : ∀ x y, x = y ∨ lt x y ∨ lt y x ∨ Inc lt x y := by
    intro x y
    by_cases h1 : x = y
    · exact Or.inl h1
    by_cases h2 : lt x y
    · exact Or.inr (Or.inl h2)
    by_cases h3 : lt y x
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))
  constructor
  · rintro ⟨a, b, c, d, hba, hcb, had, hdc⟩
    have hca := htr _ _ _ hcb hba
    have hdb : Inc lt d b := by
      rcases hcases d b with h | h | h | h
      · subst h; exact absurd hba had.2.2
      · exact absurd (htr _ _ _ h hba) had.2.2
      · exact absurd (htr _ _ _ hcb h) hdc.2.2
      · exact h
    have h1 := hcond d c b hcb hdc hdb
    have h2 := hcond d b a hba hdb (hsymm _ _ had)
    have := h1.2
    have := h2.1
    exact absurd (lt_trans h1.2 h2.1) (lt_irrefl _)
  · rintro ⟨a, b, c, d, hba, hdc, hcb, had⟩
    rcases hcases c a with h | h | h | h
    · subst h; exact absurd hba hcb.2.2
    · exact absurd (htr _ _ _ hdc h) had.2.2
    · exact absurd (htr _ _ _ hba h) hcb.2.2
    · have h1 := hcond c b a hba hcb h
      have h2 := hcond a d c hdc had (hsymm _ _ h)
      exact absurd (lt_trans h1.2 h2.2) (lt_irrefl _)
