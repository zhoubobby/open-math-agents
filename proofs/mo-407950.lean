import OMAStatements.S_mo_407950
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_407950.main := by
  intro M f h
  classical
  set P : (Fin 4 → Bool) → Prop := fun σ => ∀ m : Fin M, ∃ i : Fin 3, σ (f m i).1 = (f m i).2
    with hP
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4 → Bool)))
    (p := P)
  rw [h, Finset.card_univ] at htot
  have h16 : Fintype.card (Fin 4 → Bool) = 16 := by simp
  rw [h16] at htot
  have hc : (Finset.univ.filter (fun σ => ¬ P σ)).card = 1 := by omega
  obtain ⟨σ0, hσ0⟩ := Finset.card_eq_one.mp hc
  have hmem : σ0 ∈ Finset.univ.filter (fun σ => ¬ P σ) := by rw [hσ0]; exact Finset.mem_singleton_self _
  have hnot : ¬ P σ0 := (Finset.mem_filter.mp hmem).2
  simp only [hP] at hnot
  push Not at hnot
  obtain ⟨m, hm⟩ := hnot
  have hv : ∃ v : Fin 4, ∀ i : Fin 3, (f m i).1 ≠ v := by
    by_contra hcon
    push Not at hcon
    have hsub : (Finset.univ : Finset (Fin 4)) ⊆ Finset.univ.image (fun i : Fin 3 => (f m i).1) := by
      intro v _
      obtain ⟨i, hi⟩ := hcon v
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
    have := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin 3))) (f := fun i => (f m i).1)
    simp at this h2
    omega
  obtain ⟨v, hvm⟩ := hv
  let σ1 := Function.update σ0 v (!σ0 v)
  have hne : σ1 ≠ σ0 := by
    intro he
    have := congrFun he v
    simp [σ1] at this
  have hσ1 : σ1 ∈ Finset.univ.filter (fun σ => ¬ P σ) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [hP]
    push Not
    refine ⟨m, fun i => ?_⟩
    simp only [σ1, Function.update_of_ne (hvm i)]
    exact hm i
  rw [hσ0, Finset.mem_singleton] at hσ1
  exact hne hσ1
