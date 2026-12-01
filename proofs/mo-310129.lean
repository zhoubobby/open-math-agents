import OMAStatements.S_mo_310129
import Mathlib

open OMA.S_mo_310129 in
theorem OMA.solution : type_of% @OMA.S_mo_310129.main := by
  classical
  intro n allowed piece rank hne
  have key : ∀ A : Fin n → Finset (Fin n), subsetCount A = ((assignments A).card : ℤ) := by
    intro A
    let S : Fin n → Finset (Fin n → Fin n) := fun j => Finset.univ.filter (fun f => ∀ i, f i ≠ j)
    have h := Finset.inclusion_exclusion_sum_inf_compl (G := ℤ) Finset.univ S
      (fun f => if f ∈ Fintype.piFinset A then 1 else 0)
    have hL : (Finset.univ.inf fun j => (S j)ᶜ) = Finset.univ.filter (fun f => ∀ j, ∃ i, f i = j) := by
      ext f
      simp [S, Finset.mem_inf]
    have hR : ∀ t : Finset (Fin n), t.inf S = Finset.univ.filter (fun f => ∀ i, f i ∉ t) := by
      intro t
      ext f
      simp only [S, Finset.mem_inf, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hf i hi
        exact hf (f i) hi i rfl
      · intro hf j hj i hij
        exact hf i (hij ▸ hj)
    rw [hL] at h
    simp_rw [hR] at h
    simp only [Finset.sum_boole, Finset.filter_filter] at h
    have hA : (Finset.univ.filter fun f => (∀ j, ∃ i, f i = j) ∧ f ∈ Fintype.piFinset A) =
        assignments A := by
      ext f
      simp only [assignments, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hB : ∀ t : Finset (Fin n), (Finset.univ.filter fun f : Fin n → Fin n =>
        (∀ i, f i ∉ t) ∧ f ∈ Fintype.piFinset A) =
        Fintype.piFinset (fun i => (A i).filter (· ∉ t)) := by
      intro t
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · rintro ⟨h1, h2⟩ i
        exact ⟨h2 i, h1 i⟩
      · intro h
        exact ⟨fun i => (h i).2, fun i => (h i).1⟩
    rw [hA] at h
    simp_rw [hB, Fintype.card_piFinset] at h
    rw [h, subsetCount]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [zsmul_eq_mul]
    push_cast
    rfl
  have hforce : assignments (forceRank allowed piece rank) =
      (assignments allowed).filter (fun f => f piece = rank) := by
    ext f
    simp only [assignments, forceRank, Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun i => (h1 i).1, h2⟩, (h1 piece).2 rfl⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨fun i => ⟨h1 i, fun hi => hi ▸ h3⟩, h2⟩
  rw [key, key, hforce]
  push_cast
  rfl
