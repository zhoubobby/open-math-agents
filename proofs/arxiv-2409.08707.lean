import OMAStatements.S_arxiv_2409_08707
import Mathlib

open OMA.S_arxiv_2409_08707 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2409_08707.main := by
  intro X _ m hm
  classical
  have hmem : ∀ i j : Fin m, (i, j) ∈ pairs m ↔ i < j := by
    intro i j; simp [pairs]
  -- Dmin basics
  have hmin_le : ∀ (x : Fin m → X) (i j : Fin m), i ≠ j → Dmin hm x ≤ dist (x i) (x j) := by
    intro x i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Finset.inf'_le _ ((hmem i j).mpr h)
    · rw [dist_comm]; exact Finset.inf'_le _ ((hmem j i).mpr h)
  have hle_min : ∀ (x : Fin m → X) (c : ℝ), (∀ i j : Fin m, i < j → c ≤ dist (x i) (x j)) →
      c ≤ Dmin hm x := by
    intro x c h
    exact Finset.le_inf' _ _ fun p hp => h p.1 p.2 ((hmem p.1 p.2).mp hp)
  have hle_max : ∀ (x : Fin m → X) (i j : Fin m), i ≠ j → dist (x i) (x j) ≤ Dmax hm x := by
    intro x i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Finset.le_sup' (fun p : Fin m × Fin m => dist (x p.1) (x p.2)) ((hmem i j).mpr h)
    · rw [dist_comm]
      exact Finset.le_sup' (fun p : Fin m × Fin m => dist (x p.1) (x p.2)) ((hmem j i).mpr h)
  have hmax_le : ∀ (x : Fin m → X) (c : ℝ), (∀ i j : Fin m, i < j → dist (x i) (x j) ≤ c) →
      Dmax hm x ≤ c := by
    intro x c h
    exact Finset.sup'_le _ _ fun p hp => h p.1 p.2 ((hmem p.1 p.2).mp hp)
  have i0 : Fin m := ⟨0, by omega⟩
  have i1 : Fin m := ⟨1, by omega⟩
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp
  have hmin_nn : ∀ x : Fin m → X, 0 ≤ Dmin hm x :=
    fun x => hle_min x 0 fun i j _ => dist_nonneg
  have hmax_nn : ∀ x : Fin m → X, 0 ≤ Dmax hm x :=
    fun x => le_trans dist_nonneg (hle_max x _ _ h01)
  refine ⟨⟨hmin_nn, ?_, ?_, ?_⟩, ⟨hmax_nn, ?_, ?_, ?_⟩⟩
  · intro σ x
    apply le_antisymm
    · apply hle_min x
      intro i j hij
      have := hmin_le (x ∘ σ) (σ.symm i) (σ.symm j) (fun h => hij.ne (σ.symm.injective h))
      simpa using this
    · apply hle_min (x ∘ σ)
      intro i j hij
      exact hmin_le x (σ i) (σ j) (fun h => hij.ne (σ.injective h))
  · intro a
    exact le_antisymm (by simpa using hmin_le (fun _ => a) _ _ h01) (hmin_nn _)
  · intro x z
    set δ := Dmin hm x
    have key : ∀ (i : Fin m) (c : ℝ), c ≤ δ → (∀ k, k ≠ i → c ≤ dist z (x k)) →
        c ≤ Dmin hm (Function.update x i z) := by
      intro i c hc hk
      apply hle_min
      intro j l hjl
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, Function.update_of_ne hjl.ne']
        exact hk l hjl.ne'
      · by_cases hl : l = i
        · subst hl
          rw [Function.update_self, Function.update_of_ne hj, dist_comm]
          exact hk j hj
        · rw [Function.update_of_ne hj, Function.update_of_ne hl]
          exact hc.trans (hmin_le x j l hjl.ne)
    obtain ⟨k0, -, hk0⟩ := Finset.exists_min_image Finset.univ (fun k => dist z (x k))
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hne : (Finset.univ.erase k0).Nonempty := by
      by_cases h : k0 = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨by rw [h]; exact h01.symm, Finset.mem_univ _⟩⟩
      · exact ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ _⟩⟩
    obtain ⟨k1, hk1m, hk1⟩ := Finset.exists_min_image (Finset.univ.erase k0)
      (fun k => dist z (x k)) hne
    have hk10 : k1 ≠ k0 := (Finset.mem_erase.mp hk1m).1
    have hsum2 : ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → f k0 + f k1 ≤ ∑ i, f i := by
      intro f hf
      rw [← Finset.sum_pair hk10.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hf i)
    have hnn : ∀ i, 0 ≤ Dmin hm (Function.update x i z) := fun i => hmin_nn _
    by_cases hA : δ ≤ dist z (x k1)
    · have h1 := key k0 δ le_rfl (fun k hk => hA.trans (hk1 k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩)))
      have := hsum2 _ hnn
      linarith [hnn k1]
    · push Not at hA
      have h1 := key k0 (dist z (x k1)) hA.le
        (fun k hk => hk1 k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩))
      have h2 := key k1 (dist z (x k0)) ((hk0 k1 (Finset.mem_univ _)).trans hA.le)
        (fun k _ => hk0 k (Finset.mem_univ _))
      have htri : δ ≤ dist z (x k0) + dist z (x k1) := by
        have := hmin_le x k0 k1 hk10.symm
        have := dist_triangle (x k0) z (x k1)
        rw [dist_comm (x k0) z] at this
        linarith
      have := hsum2 _ hnn
      linarith
  · intro σ x
    apply le_antisymm
    · apply hmax_le (x ∘ σ)
      intro i j hij
      exact hle_max x (σ i) (σ j) (fun h => hij.ne (σ.injective h))
    · apply hmax_le x
      intro i j hij
      have := hle_max (x ∘ σ) (σ.symm i) (σ.symm j) (fun h => hij.ne (σ.symm.injective h))
      simpa using this
  · intro a
    exact le_antisymm (hmax_le _ 0 (fun i j _ => by simp)) (hmax_nn _)
  · intro x z
    obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_sup' (⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pairs]⟩ : (pairs m).Nonempty)
      (fun p : Fin m × Fin m => dist (x p.1) (x p.2))
    have hlt := (hmem p.1 p.2).mp hp
    have hD : Dmax hm x = dist (x p.1) (x p.2) := hpeq
    have e1 : dist (x p.1) z ≤ Dmax hm (Function.update x p.2 z) := by
      have := hle_max (Function.update x p.2 z) p.1 p.2 hlt.ne
      rwa [Function.update_of_ne hlt.ne, Function.update_self] at this
    have e2 : dist z (x p.2) ≤ Dmax hm (Function.update x p.1 z) := by
      have := hle_max (Function.update x p.1 z) p.1 p.2 hlt.ne
      rwa [Function.update_self, Function.update_of_ne hlt.ne'] at this
    have hsum : Dmax hm (Function.update x p.1 z) + Dmax hm (Function.update x p.2 z) ≤
        ∑ i, Dmax hm (Function.update x i z) := by
      rw [← Finset.sum_pair (f := fun i => Dmax hm (Function.update x i z)) hlt.ne]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hmax_nn _)
    have := dist_triangle (x p.1) z (x p.2)
    linarith
