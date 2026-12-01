import OMAStatements.S_mo_221236
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_221236.main := by
  intro κ _
  obtain ⟨s, hs, hseq⟩ := Order.exists_cof_eq (κ → ℕ)
  rw [← hseq]
  by_contra hle
  push Not at hle
  obtain ⟨e⟩ := Cardinal.le_def _ _ |>.mp hle
  have hne : Nonempty s := by
    obtain ⟨y, hy, -⟩ := hs (fun _ => 0)
    exact ⟨⟨y, hy⟩⟩
  let f : κ → s := Function.invFun e
  have hf : ∀ y : s, f (e y) = y := Function.leftInverse_invFun e.injective
  let g : κ → ℕ := fun α => (f α : κ → ℕ) α + 1
  obtain ⟨b, hb, hgb⟩ := hs g
  have h1 := hgb (e ⟨b, hb⟩)
  simp only [g, hf] at h1
  omega
