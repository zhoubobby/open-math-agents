import OMAStatements.S_mo_256795
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_256795.main := by
  intro h
  let P := {s : Finset (Fin 3) // s.card = 1 ∨ s = Finset.univ}
  let root : P := ⟨Finset.univ, Or.inr rfl⟩
  let leaf : Fin 3 → P := fun i => ⟨{i}, Or.inl (Finset.card_singleton i)⟩
  have hcases : ∀ x : P, x = root ∨ ∃ i, x = leaf i := by
    rintro ⟨s, hs | hs⟩
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs
      exact Or.inr ⟨i, rfl⟩
    · left; exact Subtype.ext hs
  have hleaf_ne : ∀ i, leaf i ≠ root := by
    intro i h'
    have := congrArg (fun x : P => x.1.card) h'
    simp [leaf, root] at this
  have hleaf_inj : ∀ i j, leaf i = leaf j → i = j := by
    intro i j h'
    have := congrArg Subtype.val h'
    simpa [leaf] using this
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
  let a : LowerSet P := LowerSet.Iic (leaf 2)
  let b : LowerSet P := LowerSet.Iic (leaf 0)
  let c : LowerSet P := LowerSet.Iic (leaf 1)
  have hmem : ∀ (x y : P), x ∈ LowerSet.Iic y ↔ (y = root ∨ x = y) := by
    intro x y; rw [LowerSet.mem_Iic_iff, hle]
  have hcompl : ∀ x : P, x ∈ aᶜ ↔ Disjoint (LowerSet.Iic x) a := by
    intro x
    rw [← LowerSet.Iic_le, le_compl_iff_disjoint_right]
  have hnot_root : root ∉ aᶜ := by
    rw [hcompl, disjoint_iff]
    intro hd
    have : leaf 2 ∈ LowerSet.Iic root ⊓ a := by
      rw [LowerSet.mem_inf_iff]
      exact ⟨(hmem _ _).mpr (Or.inl rfl), (hmem _ _).mpr (Or.inr rfl)⟩
    rw [hd] at this
    exact this
  have hnot2 : leaf 2 ∉ aᶜ := by
    rw [hcompl, disjoint_iff]
    intro hd
    have : leaf 2 ∈ LowerSet.Iic (leaf 2) ⊓ a := by
      rw [LowerSet.mem_inf_iff]
      exact ⟨(hmem _ _).mpr (Or.inr rfl), (hmem _ _).mpr (Or.inr rfl)⟩
    rw [hd] at this
    exact this
  have hleafc : ∀ i : Fin 3, i ≠ 2 → leaf i ∈ aᶜ := by
    intro i hi
    rw [hcompl, disjoint_iff, eq_bot_iff]
    intro x hx
    exfalso
    rw [SetLike.mem_coe, LowerSet.mem_inf_iff] at hx
    obtain ⟨h1, h2⟩ := hx
    rw [hmem] at h1 h2
    rcases h1 with h1 | h1
    · exact hleaf_ne i h1
    · rcases h2 with h2 | h2
      · exact hleaf_ne 2 h2
      · rw [h1] at h2; exact hi (hleaf_inj _ _ h2)
  have hA : aᶜ ≤ b ⊔ c := by
    intro x hx
    rw [SetLike.mem_coe, LowerSet.mem_sup_iff]
    rcases hcases x with rfl | ⟨i, rfl⟩
    · exact absurd hx hnot_root
    · fin_cases i
      · left; exact (hmem _ _).mpr (Or.inr rfl)
      · right; exact (hmem _ _).mpr (Or.inr rfl)
      · exact absurd hx hnot2
  have hspec := h (LowerSet P) a b c
  rw [himp_eq_top_iff, himp_eq_top_iff.mpr hA] at hspec
  have htop : (⊤ : LowerSet P) ≤ LowerSet.Iic root :=
    fun x _ => (hmem _ _).mpr (Or.inl rfl)
  have hn : root ∈ (aᶜ ⇨ b) ⊔ (aᶜ ⇨ c) := hspec (LowerSet.mem_top (a := root))
  rw [LowerSet.mem_sup_iff] at hn
  rcases hn with hn | hn
  · have h1 : LowerSet.Iic root ≤ aᶜ ⇨ b := LowerSet.Iic_le.mpr hn
    have h2 : aᶜ ≤ b := by
      have := le_himp_iff.mp (htop.trans h1)
      rwa [top_inf_eq] at this
    have h3 := h2 (hleafc 1 (by decide))
    rcases (hmem _ _).mp h3 with h4 | h4
    · exact hleaf_ne 0 h4
    · exact absurd (hleaf_inj _ _ h4) (by decide)
  · have h1 : LowerSet.Iic root ≤ aᶜ ⇨ c := LowerSet.Iic_le.mpr hn
    have h2 : aᶜ ≤ c := by
      have := le_himp_iff.mp (htop.trans h1)
      rwa [top_inf_eq] at this
    have h3 := h2 (hleafc 0 (by decide))
    rcases (hmem _ _).mp h3 with h4 | h4
    · exact hleaf_ne 1 h4
    · exact absurd (hleaf_inj _ _ h4) (by decide)
