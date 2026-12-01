import OMAStatements.S_mo_507075
import Mathlib

open Topology

theorem OMA.solution : type_of% @OMA.S_mo_507075.main := by
  refine ⟨?_, ?_⟩
  · intro X Y _ _ f hc hP _
    exact ⟨Homeomorph.quotientKerEquivRange (IsClosedMap.isStrictMap hP.isClosedMap hc)⟩
  · intro h
    obtain ⟨e⟩ := h Bool Prop (fun b => b = true) continuous_of_discreteTopology
      (fun K _ => (Set.toFinite _).isCompact) (fun y => Set.toFinite _)
    let pF : Set.range (fun b : Bool => b = true) := ⟨False, false, by simp⟩
    have hopen : IsOpen ({e.symm pF} : Set (Quotient (Setoid.ker fun b : Bool => b = true))) := by
      rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
      exact isOpen_discrete _
    have h2 : IsOpen ({pF} : Set (Set.range (fun b : Bool => b = true))) := by
      have := e.isOpenMap _ hopen
      simpa using this
    rw [isOpen_induced_iff] at h2
    obtain ⟨u, hu, hpre⟩ := h2
    have hFu : False ∈ u := by
      have : pF ∈ (Subtype.val ⁻¹' u) := by rw [hpre]; rfl
      exact this
    have huniv : u = Set.univ := by
      have := hu.mem_nhds hFu
      rw [nhds_false] at this
      simpa using this
    have hT : (⟨True, true, by simp⟩ : Set.range (fun b : Bool => b = true)) ∈
        Subtype.val ⁻¹' u := by
      rw [huniv]; trivial
    rw [hpre] at hT
    have := congrArg Subtype.val hT
    simp [pF] at this
