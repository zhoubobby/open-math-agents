import OMAStatements.S_arxiv_2206_04152
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_04152.main := by
  intro G _ A₁ S₀ S₁ _ hS₀ _ hfin
  classical
  have hword : ∀ g : G, ∃ l : List G, (∀ x ∈ l, x ∈ S₀ ∨ x⁻¹ ∈ S₀) ∧ l.prod = g := by
    intro g
    have hg : g ∈ (Subgroup.closure (S₀ : Set G)).toSubmonoid := by rw [hS₀]; trivial
    rw [Subgroup.closure_toSubmonoid] at hg
    obtain ⟨l, hl, hprod⟩ := Submonoid.exists_list_of_mem_closure hg
    refine ⟨l, fun x hx => ?_, hprod⟩
    rcases hl x hx with h | h
    · exact Or.inl h
    · exact Or.inr (Set.mem_inv.mp h)
  have : Finite (G ⧸ A₁) := Subgroup.finite_quotient_of_finiteIndex
  haveI : Fintype (G ⧸ A₁) := Fintype.ofFinite _
  choose rep hrep using fun q : G ⧸ A₁ => QuotientGroup.mk_surjective q
  choose W hW hWprod using fun q : G ⧸ A₁ => hword (rep q)
  refine ⟨Finset.univ.sup (fun q => (W q).length), fun v w => ?_⟩
  let q : G ⧸ A₁ := ((v⁻¹ * w : G) : G ⧸ A₁)
  refine ⟨W q, hW q, Finset.le_sup (f := fun q => (W q).length) (Finset.mem_univ q), ?_⟩
  have hq : ((rep q : G) : G ⧸ A₁) = ((v⁻¹ * w : G) : G ⧸ A₁) := hrep q
  have hmem := QuotientGroup.eq.mp hq
  refine ⟨((rep q)⁻¹ * (v⁻¹ * w))⁻¹, A₁.inv_mem hmem, ?_⟩
  rw [hWprod q]; group
