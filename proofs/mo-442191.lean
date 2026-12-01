import OMAStatements.S_mo_442191
import Mathlib

open OMA.S_mo_442191 in
theorem OMA.solution : type_of% @OMA.S_mo_442191.main := by
  intro X _ _
  classical
  let U : Ultrafilter X := Filter.hyperfilter X
  let F : Set X → Bool := fun A => decide (A ∈ U)
  let t : TopologicalSpace (Set X) := TopologicalSpace.induced F inferInstance
  letI : TopologicalSpace (Set X) := t
  have hF : Continuous F := continuous_induced_dom
  have hpair : Continuous (fun ab : Set X × Set X => (F ab.1, F ab.2)) :=
    (hF.comp continuous_fst).prodMk (hF.comp continuous_snd)
  refine ⟨t, ?_, ?_, ?_, ?_, ?_⟩
  · intro htop
    have hopen : IsOpen {A : Set X | F A = true} := by
      have : IsOpen ({true} : Set Bool) := isOpen_discrete _
      exact ⟨{true}, this, by ext A; simp⟩
    have h2 : @IsOpen (Set X) ⊤ {A : Set X | F A = true} := by rw [← htop]; exact hopen
    rcases (TopologicalSpace.isOpen_top_iff _).mp h2 with h | h
    · have : (Set.univ : Set X) ∈ {A : Set X | F A = true} := by
        exact decide_eq_true (Filter.univ_mem : Set.univ ∈ (U : Filter X))
      rw [h] at this
      exact this
    · have : (∅ : Set X) ∈ {A : Set X | F A = true} := h ▸ Set.mem_univ _
      simp [F] at this
  · apply continuous_induced_rng.mpr
    have : (F ∘ fun x : X => ({x} : Set X)) = fun _ => false := by
      funext x
      simp [F, U, Filter.notMem_hyperfilter_of_finite (Set.finite_singleton x)]
    rw [this]
    exact continuous_const
  · apply continuous_induced_rng.mpr
    have : (F ∘ fun ab : Set X × Set X => ab.1 ∪ ab.2) =
        (fun p : Bool × Bool => p.1 || p.2) ∘ (fun ab => (F ab.1, F ab.2)) := by
      funext ab
      simp [F, Ultrafilter.union_mem_iff]
    rw [this]
    exact continuous_of_discreteTopology.comp hpair
  · apply continuous_induced_rng.mpr
    have : (F ∘ fun ab : Set X × Set X => ab.1 ∩ ab.2) =
        (fun p : Bool × Bool => p.1 && p.2) ∘ (fun ab => (F ab.1, F ab.2)) := by
      funext ab
      simp [F, ← Ultrafilter.mem_coe, Filter.inter_mem_iff]
    rw [this]
    exact continuous_of_discreteTopology.comp hpair
  · apply continuous_induced_rng.mpr
    have : (F ∘ fun ab : Set X × Set X => ab.1 \ ab.2) =
        (fun p : Bool × Bool => p.1 && !p.2) ∘ (fun ab => (F ab.1, F ab.2)) := by
      funext ab
      have key : ab.1 \ ab.2 ∈ U ↔ ab.1 ∈ U ∧ ab.2 ∉ U := by
        rw [Set.diff_eq, ← Ultrafilter.mem_coe, Filter.inter_mem_iff, Ultrafilter.mem_coe,
          Ultrafilter.mem_coe, Ultrafilter.compl_mem_iff_notMem]
      simp only [Function.comp_apply, F]
      by_cases h1 : ab.1 ∈ U <;> by_cases h2 : ab.2 ∈ U <;> simp [key, h1, h2]
    rw [this]
    exact continuous_of_discreteTopology.comp hpair
