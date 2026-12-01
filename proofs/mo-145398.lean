import OMAStatements.S_mo_145398
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_145398.main := by
  refine ⟨?_, ?_⟩
  · intro Ω _ μ ν _ _
    refine ⟨{ Has := fun A => MeasurableSet A ∧ μ A = ν A
              has_empty := ⟨MeasurableSet.empty, by simp⟩
              has_compl := ?_
              has_iUnion_nat := ?_ }, fun A => Iff.rfl⟩
    · rintro a ⟨ha, he⟩
      exact ⟨ha.compl, by rw [prob_compl_eq_one_sub ha, prob_compl_eq_one_sub ha, he]⟩
    · intro f hf h
      refine ⟨MeasurableSet.iUnion fun i => (h i).1, ?_⟩
      rw [measure_iUnion hf fun i => (h i).1, measure_iUnion hf fun i => (h i).1]
      exact tsum_congr fun i => (h i).2
  · intro μ ν _ _ h
    have hp : ∀ i j : Fin 4, i ≠ j →
        (μ {i}).toReal + (μ {j}).toReal = (ν {i}).toReal + (ν {j}).toReal := by
      intro i j hij
      have hd : Disjoint ({i} : Set (Fin 4)) {j} := Set.disjoint_singleton.mpr hij
      have e := h {i, j} (Or.inr (Or.inr (Set.ncard_pair hij)))
      rw [Set.insert_eq, measure_union hd (measurableSet_singleton j),
        measure_union hd (measurableSet_singleton j)] at e
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), e]
    apply Measure.ext_of_singleton
    intro a
    obtain ⟨b, c, hab, hac, hbc⟩ : ∃ b c : Fin 4, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
      fin_cases a
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    have h1 := hp a b hab
    have h2 := hp a c hac
    have h3 := hp b c hbc
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
    linarith
