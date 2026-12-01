import OMAStatements.S_mo_473264
import Mathlib

open OMA.S_mo_473264 in
theorem OMA.solution : type_of% @OMA.S_mo_473264.main := by
  intro μ n t j A B hA hB hcard σ hσ
  -- σ⁻¹ preserves columns
  have hcol : ∀ k x, x ∈ column t k → σ.symm x ∈ column t k := by
    intro k x hx
    rw [← hσ k] at hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simpa using hy
  have hcolOf : ∀ k x, x ∈ column t k → (t.symm (σ.symm x)).1.2 = k := by
    intro k x hx
    exact (Finset.mem_filter.mp (hcol k x hx)).2
  have hrow : ∀ x, rowOf (actOn σ t) x = (t.symm (σ.symm x)).1.1 := by
    intro x; rfl
  have hmemj : ∀ x ∈ A ∪ B, ((t.symm (σ.symm x)).1.1, j) ∈ μ := by
    intro x hx
    have hc := (t.symm (σ.symm x)).2
    rcases Finset.mem_union.mp hx with h | h
    · have e := hcolOf j x (hA h)
      have : (t.symm (σ.symm x)).1 = ((t.symm (σ.symm x)).1.1, j) := Prod.ext rfl e
      rw [this] at hc; exact hc
    · have e := hcolOf (j + 1) x (hB h)
      have : (t.symm (σ.symm x)).1 = ((t.symm (σ.symm x)).1.1, j + 1) := Prod.ext rfl e
      rw [this] at hc
      exact μ.up_left_mem le_rfl (Nat.le_succ j) hc
  classical
  let g : Fin n → Fin n := fun x =>
    if h : ((t.symm (σ.symm x)).1.1, j) ∈ μ then t ⟨((t.symm (σ.symm x)).1.1, j), h⟩ else x
  have hmaps : Set.MapsTo g (A ∪ B : Finset (Fin n)) (column t j) := by
    intro x hx
    have hx' : x ∈ A ∪ B := hx
    simp only [g, dif_pos (hmemj x hx')]
    show _ ∈ Finset.univ.filter _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp [colOf, cellOf]
  obtain ⟨a, ha, b, hb, hab, hg⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  refine ⟨a, ha, b, hb, hab, ?_⟩
  simp only [g, dif_pos (hmemj a ha), dif_pos (hmemj b hb)] at hg
  have := congrArg (fun c => c.1.1) (t.injective hg)
  rw [hrow, hrow]
  exact this
