import OMAStatements.S_mo_315477
import Mathlib

open OMA.S_mo_315477 in
theorem OMA.solution : type_of% @OMA.S_mo_315477.main := by
  intro m n k
  classical
  let c : Grid m n := (0, 0)
  let n1 : Grid m n := (0, 1)
  let n2 : Grid m n := (1, 0)
  have hc1 : c ≠ n1 := by
    intro h; have := congrArg (fun p : Grid m n => p.2.val) h; simp [c, n1] at this
  have hc2 : c ≠ n2 := by
    intro h; have := congrArg (fun p : Grid m n => p.1.val) h; simp [c, n2] at this
  have h12 : n1 ≠ n2 := by
    intro h; have := congrArg (fun p : Grid m n => p.1.val) h; simp [n1, n2] at this
  have adjc : ∀ y : Grid m n, Adjacent c y → y = n1 ∨ y = n2 := by
    intro y hy
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      have e2 : y.2.val = 1 := by simp [c] at h2; omega
      exact Prod.ext h1.symm (Fin.ext (by simp [n1, e2]))
    · right
      have e1 : y.1.val = 1 := by simp [c] at h2; omega
      exact Prod.ext (Fin.ext (by simp [n2, e1])) h1.symm
  have adj1 : Adjacent c n1 := Or.inl ⟨rfl, Or.inl (by simp [c, n1])⟩
  have adj2 : Adjacent c n2 := Or.inr ⟨rfl, Or.inl (by simp [c, n2])⟩
  clear_value c n1 n2
  set U : Finset (Grid m n) := Finset.univ \ {c, n1, n2} with hU
  have hcardU : U.card = (m + 2) * (n + 2) - 3 := by
    rw [hU, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [Finset.card_insert_of_notMem (by simp [hc1, hc2]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  let F1 : Finset (Grid m n) → Finset (Grid m n) := fun t => insert c (insert n1 t)
  let F2 : Finset (Grid m n) → Finset (Grid m n) := fun t => insert c (insert n2 t)
  let B1 := (U.powersetCard k).image F1
  let B2 := (U.powersetCard k).image F2
  have memU : ∀ t ∈ U.powersetCard k, c ∉ t ∧ n1 ∉ t ∧ n2 ∉ t ∧ t.card = k := by
    intro t ht
    rw [Finset.mem_powersetCard] at ht
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, ht.2⟩ <;>
    · have := ht.1 h
      simp [hU] at this
  have k1 : ∀ t ∈ U.powersetCard k, ((F1 t).erase c).erase n1 = t := by
    intro t ht
    obtain ⟨a1, a2, -, -⟩ := memU t ht
    simp only [F1]
    rw [Finset.erase_insert (by simp [hc1, a1]), Finset.erase_insert a2]
  have k2 : ∀ t ∈ U.powersetCard k, ((F2 t).erase c).erase n2 = t := by
    intro t ht
    obtain ⟨a1, -, a2, -⟩ := memU t ht
    simp only [F2]
    rw [Finset.erase_insert (by simp [hc2, a1]), Finset.erase_insert a2]
  have inj1 : Set.InjOn F1 (U.powersetCard k) := by
    intro t ht t' ht' h
    rw [← k1 t ht, ← k1 t' ht', h]
  have inj2 : Set.InjOn F2 (U.powersetCard k) := by
    intro t ht t' ht' h
    rw [← k2 t ht, ← k2 t' ht', h]
  have hdisj : Disjoint B1 B2 := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs1
    obtain ⟨t', ht', e⟩ := Finset.mem_image.mp hs2
    obtain ⟨-, -, a3, -⟩ := memU t ht
    have : n2 ∈ F1 t := e ▸ (by simp [F2])
    simp only [F1, Finset.mem_insert] at this
    rcases this with h | h | h
    · exact hc2 h.symm
    · exact h12 h.symm
    · exact a3 h
  have cardF1 : ∀ t ∈ U.powersetCard k, (F1 t).card = k + 2 := by
    intro t ht
    obtain ⟨a1, a2, -, a4⟩ := memU t ht
    simp only [F1]
    rw [Finset.card_insert_of_notMem (by simp [hc1, a1]), Finset.card_insert_of_notMem a2, a4]
  have cardF2 : ∀ t ∈ U.powersetCard k, (F2 t).card = k + 2 := by
    intro t ht
    obtain ⟨a1, -, a2, a4⟩ := memU t ht
    simp only [F2]
    rw [Finset.card_insert_of_notMem (by simp [hc2, a1]), Finset.card_insert_of_notMem a2, a4]
  set P := (Finset.univ : Finset (Grid m n)).powersetCard (k + 2) with hP
  have hBP : B1 ∪ B2 ⊆ P := by
    intro s hs
    rw [Finset.mem_union] at hs
    rw [hP, Finset.mem_powersetCard]
    rcases hs with hs | hs
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨Finset.subset_univ _, cardF1 t ht⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨Finset.subset_univ _, cardF2 t ht⟩
  have hsub : evenSubsets m n (k + 2) ⊆ P \ (B1 ∪ B2) := by
    intro s hs
    unfold evenSubsets at hs
    rw [Finset.mem_filter] at hs
    rw [Finset.mem_sdiff]
    refine ⟨hs.1, fun hB => ?_⟩
    rw [Finset.mem_union] at hB
    rcases hB with hB | hB
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨-, -, a3, -⟩ := memU t ht
      have hf : (F1 t).filter (Adjacent c) = {n1} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_singleton, F1, Finset.mem_insert]
        constructor
        · rintro ⟨hm, hy⟩
          rcases adjc y hy with h | h
          · exact h
          · exfalso
            subst h
            rcases hm with h | h | h
            · exact hc2 h.symm
            · exact h12 h.symm
            · exact a3 h
        · rintro rfl; exact ⟨Or.inr (Or.inl rfl), adj1⟩
      have := hs.2 c (by simp [F1])
      rw [hf, Finset.card_singleton] at this
      exact Nat.not_even_one this
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨-, a2, -, -⟩ := memU t ht
      have hf : (F2 t).filter (Adjacent c) = {n2} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_singleton, F2, Finset.mem_insert]
        constructor
        · rintro ⟨hm, hy⟩
          rcases adjc y hy with h | h
          · exfalso
            subst h
            rcases hm with h | h | h
            · exact hc1 h.symm
            · exact h12 h
            · exact a2 h
          · exact h
        · rintro rfl; exact ⟨Or.inr (Or.inl rfl), adj2⟩
      have := hs.2 c (by simp [F2])
      rw [hf, Finset.card_singleton] at this
      exact Nat.not_even_one this
  calc (evenSubsets m n (k + 2)).card ≤ (P \ (B1 ∪ B2)).card := Finset.card_le_card hsub
    _ = P.card - (B1 ∪ B2).card := Finset.card_sdiff_of_subset hBP
    _ = _ := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn inj1,
        Finset.card_image_of_injOn inj2]
      simp only [hP, Finset.card_powersetCard, hcardU, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin]
      rw [two_mul]
