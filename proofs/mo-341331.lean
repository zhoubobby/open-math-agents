import OMAStatements.S_mo_341331
import Mathlib

open OMA.S_mo_341331 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_341331.main := by
  classical
  refine ⟨fun p hp n => ?_, fun h => ?_⟩
  · let T : Finset ℕ := p.roots.toFinset.biUnion (fun x => {⌊x⌋₊, ⌊x⌋₊ - 1})
    have hsub : hits p n ⊆ (T : Set ℕ) := by
      rintro k ⟨hk1, -, x, ⟨hx1, hx2⟩, hx⟩
      simp only [T, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset,
        Finset.mem_insert, Finset.mem_singleton]
      refine ⟨x, (mem_roots hp).mpr hx, ?_⟩
      have hx0 : 0 ≤ x := le_trans (by positivity) hx1
      have h1 : k ≤ ⌊x⌋₊ := Nat.le_floor hx1
      have h2 : ⌊x⌋₊ ≤ k + 1 := by
        have := Nat.floor_le_floor (R := ℝ) hx2
        rw [show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast] at this
        exact this
      omega
    calc (hits p n).ncard ≤ (T : Set ℕ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet T)
      _ = T.card := Set.ncard_coe_finset T
      _ ≤ ∑ x ∈ p.roots.toFinset, ({⌊x⌋₊, ⌊x⌋₊ - 1} : Finset ℕ).card := Finset.card_biUnion_le
      _ ≤ ∑ x ∈ p.roots.toFinset, 2 := Finset.sum_le_sum (fun x _ => Finset.card_le_two)
      _ = 2 * p.roots.toFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * p.natDegree := by
        have := (Multiset.toFinset_card_le p.roots).trans (card_roots' p)
        omega
  · have h2 := h (X - C 2) (X_sub_C_ne_zero 2) 2
    rw [natDegree_X_sub_C] at h2
    have hsub : ({1, 2} : Set ℕ) ⊆ hits (X - C 2) 2 := by
      intro k hk
      rcases hk with rfl | hk
      · exact ⟨le_rfl, by norm_num, 2, ⟨by norm_num, by norm_num⟩, by simp⟩
      · rw [Set.mem_singleton_iff] at hk
        subst hk
        exact ⟨by norm_num, le_rfl, 2, ⟨by norm_num, by norm_num⟩, by simp⟩
    have hfin : (hits (X - C 2) 2).Finite :=
      (Set.finite_Icc 1 2).subset (fun k hk => ⟨hk.1, hk.2.1⟩)
    have := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_pair (by norm_num)] at this
    omega
