import OMAStatements.S_mo_454661
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_454661.main := by
  have p1 : ∀ R : Fin 4 → Fin 4 → Prop,
      (∀ x y, R x y →
        R ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) x)
          ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) y)) →
      (∀ x y, R x y →
        R ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) x)
          ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) y)) →
      ∀ f : Equiv.Perm (Fin 4), ∀ x y, R x y → R (f x) (f y) := by
    intro R h1 h2
    let step : Finset (Fin 4 × Fin 4) → Finset (Fin 4 × Fin 4) := fun C =>
      C ∪ C.image (fun q => ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) q.1,
          (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) q.2)) ∪
        C.image (fun q => ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) q.1,
          (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) q.2))
    have hstep : ∀ C, (∀ q ∈ C, R q.1 q.2) → ∀ q ∈ step C, R q.1 q.2 := by
      intro C hC q hq
      simp only [step, Finset.mem_union, Finset.mem_image] at hq
      rcases hq with (h | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
      · exact hC q h
      · exact h1 _ _ (hC p hp)
      · exact h2 _ _ (hC p hp)
    have hiter : ∀ k : ℕ, ∀ x y, R x y → ∀ q ∈ step^[k] {(x, y)}, R q.1 q.2 := by
      intro k x y hxy
      induction k with
      | zero =>
        intro q hq
        simp only [Function.iterate_zero, id, Finset.mem_singleton] at hq
        subst hq; exact hxy
      | succ k ih =>
        intro q hq
        rw [Function.iterate_succ_apply'] at hq
        exact hstep _ ih q hq
    have hcover : ∀ x y a b : Fin 4, (x = y ↔ a = b) → (a, b) ∈ step^[6] {(x, y)} := by
      decide +kernel
    intro f x y hR
    exact hiter 6 x y hR (f x, f y)
      (hcover x y (f x) (f y) ⟨fun h => h ▸ rfl, fun h => f.injective h⟩)
  refine ⟨p1, fun h => ?_⟩
  obtain ⟨R, hR⟩ := h 4 (Subgroup.closure
    {(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 4)),
      (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4))})
  have hg1 := (hR (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 0 1)).mp
    (Subgroup.subset_closure (Set.mem_insert _ _))
  have hg2 := (hR (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3)).mp
    (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
  have hall := p1 R hg1 hg2 (Equiv.swap 0 1)
  have hmem := (hR (Equiv.swap 0 1)).mpr hall
  have hle : Subgroup.closure
      {(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 4)),
        (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4))} ≤
      alternatingGroup (Fin 4) := by
    rw [Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl <;> rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup] <;> decide
  have := hle hmem
  rw [Equiv.Perm.mem_alternatingGroup] at this
  revert this
  decide
