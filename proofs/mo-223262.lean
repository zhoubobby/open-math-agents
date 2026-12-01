import OMAStatements.S_mo_223262
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_223262.main) := by
  intro h
  letI t : TopologicalSpace Bool := ⊤
  have hsep : TopologicalSpace.SeparableSpace Bool := inferInstance
  have hpi : (Pi.topologicalSpace : TopologicalSpace (ℝ → Bool)) = ⊤ := by
    simp only [Pi.topologicalSpace, t, induced_top, iInf_top]
  have hsepPi : TopologicalSpace.SeparableSpace (ℝ → Bool) := by
    refine ⟨⟨{fun _ => true}, Set.countable_singleton _, ?_⟩⟩
    rw [dense_iff_inter_open]
    intro U hU hne
    rw [hpi] at hU
    rcases (TopologicalSpace.isOpen_top_iff U).mp hU with h0 | h1
    · exact absurd h0 hne.ne_empty
    · exact ⟨fun _ => true, by rw [h1]; trivial, rfl⟩
  have hc : Countable ℝ := (h ℝ Bool hsep ⟨true, false, by decide⟩).mp hsepPi
  exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr hc)
