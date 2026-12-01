import OMAStatements.S_mo_116789
import Mathlib

open OMA.S_mo_116789 in
theorem OMA.solution : type_of% @OMA.S_mo_116789.main := by
  intro n hn
  classical
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · intro s hs
    obtain ⟨t, hts, ht⟩ := Int.erdos_ginzburg_ziv (n := n) (s := s.toEnumFinset)
      (fun p => p.1 0) (by simp [hs])
    refine ⟨t.1.map Prod.fst, Multiset.map_fst_le_of_subset_toEnumFinset hts, ?_, ?_⟩
    · simpa using ht.1
    · intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      rw [← Finset.sum_eq_multiset_sum (s := t) (f := Prod.fst), Finset.sum_apply]
      exact ht.2
  · rintro m ⟨hm0, hF⟩
    by_contra hlt
    push Not at hlt
    let z : Fin 1 → ℤ := fun _ => 0
    let o : Fin 1 → ℤ := fun _ => 1
    have hzo : z ≠ o := by
      intro h; have := congrFun h 0; simp [z, o] at this
    set a := min m (n - 1) with ha
    set b := m - a with hb
    have ha1 : a ≤ n - 1 := min_le_right _ _
    have hb1 : b ≤ n - 1 := by omega
    let s := Multiset.replicate a z + Multiset.replicate b o
    obtain ⟨t, hts, htc, hdiv⟩ := hF s (by simp [s]; omega)
    set cz := t.count z
    set co := t.count o
    have hcz : cz ≤ a := by
      have := Multiset.count_le_of_le z hts
      simpa [s, Multiset.count_replicate, hzo, Ne.symm hzo] using this
    have hco : co ≤ b := by
      have := Multiset.count_le_of_le o hts
      simpa [s, Multiset.count_replicate, hzo, Ne.symm hzo] using this
    have ht : t = Multiset.replicate cz z + Multiset.replicate co o := by
      ext x
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
      by_cases hxz : x = z
      · rw [hxz, if_pos rfl, if_neg (Ne.symm hzo), add_zero]
      · by_cases hxo : x = o
        · rw [hxo, if_neg hzo, if_pos rfl, zero_add]
        · have := Multiset.count_le_of_le x hts
          simp [s, Multiset.count_replicate, Ne.symm hxz, Ne.symm hxo] at this
          simp [Ne.symm hxz, Ne.symm hxo, this]
    have hcard : cz + co = n := by
      rw [ht] at htc; simpa using htc
    have hsum : t.sum 0 = co := by
      rw [ht, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate]
      simp [z, o]
    have h0 := hdiv 0
    rw [hsum] at h0
    have h1 : n ∣ co := Int.natCast_dvd_natCast.mp h0
    have hco1 : 1 ≤ co := by omega
    have := Nat.le_of_dvd (by omega) h1
    omega
