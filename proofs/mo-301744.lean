import OMAStatements.S_mo_301744
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301744.main := by
  intro codes leTest hc hrefl hanti
  have hL : IsOpen {p : codes × codes | leTest p = true} :=
    (isOpen_discrete {true}).preimage hc
  have hdisc : DiscreteTopology codes := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hx : (x, x) ∈ {p : codes × codes | leTest p = true} := hrefl x
    obtain ⟨U, W, hU, hW, hxU, hxW, hUW⟩ := isOpen_prod_iff.mp hL x x hx
    have hsub : U ∩ W ⊆ {x} := by
      intro y ⟨hyU, hyW⟩
      have h1 : leTest (x, y) = true := hUW ⟨hxU, hyW⟩
      have h2 : leTest (y, x) = true := hUW ⟨hyU, hxW⟩
      exact (hanti x y h1 h2).symm
    have heq : U ∩ W = {x} := Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr ⟨hxU, hxW⟩)
    rw [← heq]
    exact hU.inter hW
  exact TopologicalSpace.separableSpace_iff_countable.mp inferInstance
