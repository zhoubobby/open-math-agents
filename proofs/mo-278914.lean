import OMAStatements.S_mo_278914
import Mathlib

open OMA.S_mo_278914 in
theorem OMA.solution : type_of% @OMA.S_mo_278914.main := by
  intro X _
  constructor
  · rintro ⟨hne, hpre⟩
    refine ⟨⟨hne.some⟩, fun g => ?_⟩
    have hU : IsOpen {x | (g x).1.1} :=
      continuous_Prop.mp (continuous_fst.comp (continuous_subtype_val.comp g.continuous))
    have hV : IsOpen {x | (g x).1.2} :=
      continuous_Prop.mp (continuous_snd.comp (continuous_subtype_val.comp g.continuous))
    have cU : Continuous fun x => (g x).1.1 := continuous_fst.comp (continuous_subtype_val.comp g.continuous)
    have cV : Continuous fun x => (g x).1.2 := continuous_snd.comp (continuous_subtype_val.comp g.continuous)
    by_cases hVe : {x | (g x).1.2}.Nonempty
    · by_cases hUe : {x | (g x).1.1}.Nonempty
      · exfalso
        obtain ⟨x, -, hx1, hx2⟩ := hpre _ _ hU hV (by simpa using hUe) (by simpa using hVe)
        exact (g x).2 ⟨hx1, hx2⟩
      · right
        refine ⟨⟨fun x => (g x).1.2, cV⟩, ?_⟩
        refine ContinuousMap.ext fun x => Subtype.ext ?_
        show ((False, (g x).1.2) : Prop × Prop) = (g x).1
        refine Prod.ext (propext ⟨False.elim, fun h => hUe ⟨x, h⟩⟩) rfl
    · left
      refine ⟨⟨fun x => (g x).1.1, cU⟩, ?_⟩
      refine ContinuousMap.ext fun x => Subtype.ext ?_
      show (((g x).1.1, False) : Prop × Prop) = (g x).1
      exact Prod.ext rfl (propext ⟨False.elim, fun h => hVe ⟨x, h⟩⟩)
  · rintro ⟨hne, h⟩
    refine ⟨⟨hne.some, Set.mem_univ _⟩, fun u v hu hv hu' hv' => ?_⟩
    by_contra hc
    have hdisj : ∀ x, ¬ (x ∈ u ∧ x ∈ v) := fun x hx => hc ⟨x, Set.mem_univ _, hx⟩
    let g : C(X, Fork) := ⟨fun x => ⟨(x ∈ u, x ∈ v), hdisj x⟩,
      ((continuous_Prop.mpr hu).prodMk (continuous_Prop.mpr hv)).subtype_mk _⟩
    rcases h g with ⟨f, hf⟩ | ⟨f, hf⟩
    · obtain ⟨x, -, hx⟩ := hv'
      have := congrArg (fun k : C(X, Fork) => (k x).1.2) hf
      simp only [ContinuousMap.comp_apply] at this
      have h2 : (left (f x)).1.2 = False := rfl
      rw [h2] at this
      exact (this ▸ hx : False)
    · obtain ⟨x, -, hx⟩ := hu'
      have := congrArg (fun k : C(X, Fork) => (k x).1.1) hf
      simp only [ContinuousMap.comp_apply] at this
      have h2 : (right (f x)).1.1 = False := rfl
      rw [h2] at this
      exact (this ▸ hx : False)
