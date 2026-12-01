import OMAStatements.S_mo_34741
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_34741.main := by
  intro h
  let P := {s : Finset (Fin 2) // s.card = 1 ∨ s = Finset.univ}
  let root : P := ⟨Finset.univ, Or.inr rfl⟩
  let leaf : Fin 2 → P := fun i => ⟨{i}, Or.inl (Finset.card_singleton i)⟩
  have hleaf_ne : ∀ i, leaf i ≠ root := by
    intro i h'
    have := congrArg (fun x : P => x.1.card) h'
    simp [leaf, root] at this
  have hleaf_inj : ∀ i j, leaf i = leaf j → i = j := by
    intro i j h'
    have := congrArg Subtype.val h'
    simpa [leaf] using this
  have hcases : ∀ x : P, x = root ∨ ∃ i, x = leaf i := by
    rintro ⟨s, hs | hs⟩
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs
      exact Or.inr ⟨i, rfl⟩
    · left; exact Subtype.ext hs
  have hle : ∀ x y : P, x ≤ y ↔ (y = root ∨ x = y) := by
    intro x y
    constructor
    · intro hxy
      rcases hcases y with rfl | ⟨j, rfl⟩
      · exact Or.inl rfl
      · right
        have hsub : x.1 ⊆ {j} := hxy
        rcases Finset.subset_singleton_iff.mp hsub with h0 | h0
        · exfalso
          rcases x.2 with hx | hx
          · rw [h0] at hx; simp at hx
          · rw [h0] at hx; exact absurd hx (by decide)
        · exact Subtype.ext h0
    · rintro (rfl | rfl)
      · exact Finset.subset_univ _
      · exact le_refl _
  have hmem : ∀ (x y : P), x ∈ LowerSet.Iic y ↔ (y = root ∨ x = y) := by
    intro x y; rw [LowerSet.mem_Iic_iff, hle]
  let a : LowerSet P := LowerSet.Iic (leaf 0)
  let b : LowerSet P := LowerSet.Iic (leaf 1)
  have hab : a ⊓ b = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    exfalso
    rw [SetLike.mem_coe, LowerSet.mem_inf_iff] at hx
    obtain ⟨h1, h2⟩ := hx
    rw [hmem] at h1 h2
    rcases h1 with h1 | h1
    · exact hleaf_ne 0 h1
    · rcases h2 with h2 | h2
      · exact hleaf_ne 1 h2
      · rw [h1] at h2; exact absurd (hleaf_inj _ _ h2) (by decide)
  have hspec := h (LowerSet P) a b
  rw [hab, compl_bot, top_himp] at hspec
  have hroot : root ∈ aᶜ ⊔ bᶜ := by rw [hspec]; exact LowerSet.mem_top
  rw [LowerSet.mem_sup_iff] at hroot
  have hbad : ∀ i : Fin 2, root ∉ (LowerSet.Iic (leaf i))ᶜ := by
    intro i hr
    rw [← LowerSet.Iic_le, le_compl_iff_disjoint_right, disjoint_iff] at hr
    have : leaf i ∈ LowerSet.Iic root ⊓ LowerSet.Iic (leaf i) := by
      rw [LowerSet.mem_inf_iff]
      exact ⟨(hmem _ _).mpr (Or.inl rfl), (hmem _ _).mpr (Or.inr rfl)⟩
    rw [hr] at this
    exact this
  rcases hroot with hr | hr
  · exact hbad 0 hr
  · exact hbad 1 hr
