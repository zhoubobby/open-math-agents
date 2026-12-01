import OMAStatements.S_mo_41123
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_41123.main := by
  intro α ι _ E hne hc hint
  obtain ⟨i0⟩ := hne
  obtain ⟨a, b, hab, h0⟩ := Finset.card_eq_two.1 (hc i0)
  by_cases hA : ∀ i, a ∈ E i
  · exact Or.inl ⟨a, hA⟩
  by_cases hB : ∀ i, b ∈ E i
  · exact Or.inl ⟨b, hB⟩
  right
  push_neg at hA hB
  obtain ⟨i1, h1a⟩ := hA
  obtain ⟨i2, h2b⟩ := hB
  have hb1 : b ∈ E i1 := by
    obtain ⟨t, ht⟩ := hint i1 i0
    rw [Finset.mem_inter] at ht
    have h := ht.2
    rw [h0] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · exact absurd (h ▸ ht.1) h1a
    · exact h ▸ ht.1
  have ha2 : a ∈ E i2 := by
    obtain ⟨t, ht⟩ := hint i2 i0
    rw [Finset.mem_inter] at ht
    have h := ht.2
    rw [h0] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · exact h ▸ ht.1
    · exact absurd (h ▸ ht.1) h2b
  obtain ⟨c, hc1⟩ : ∃ c, E i1 = {b, c} := by
    obtain ⟨x, y, hxy, hx⟩ := Finset.card_eq_two.1 (hc i1)
    have : b = x ∨ b = y := by
      rw [hx] at hb1; simpa using hb1
    rcases this with h | h
    · exact ⟨y, by rw [hx, h]⟩
    · exact ⟨x, by rw [hx, h, Finset.pair_comm]⟩
  obtain ⟨d, hd2⟩ : ∃ d, E i2 = {a, d} := by
    obtain ⟨x, y, hxy, hx⟩ := Finset.card_eq_two.1 (hc i2)
    have : a = x ∨ a = y := by
      rw [hx] at ha2; simpa using ha2
    rcases this with h | h
    · exact ⟨y, by rw [hx, h]⟩
    · exact ⟨x, by rw [hx, h, Finset.pair_comm]⟩
  have hca : c ≠ a := fun h => h1a (by rw [hc1]; simp [h])
  have hdb : d ≠ b := fun h => h2b (by rw [hd2]; simp [h])
  have hbc : b ≠ c := by
    intro h
    have := hc i1
    rw [hc1, ← h] at this
    simp at this
  have hcd : c = d := by
    obtain ⟨t, ht⟩ := hint i1 i2
    rw [Finset.mem_inter, hc1, hd2] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with ⟨h1 | h1, h2 | h2⟩
    · exact absurd (h1.symm.trans h2) (Ne.symm hab)
    · exact absurd (h1.symm.trans h2) (Ne.symm hdb)
    · exact absurd (h1.symm.trans h2) hca
    · exact h1.symm.trans h2
  subst hcd
  refine ⟨a, b, c, fun i => ?_⟩
  intro z hz
  by_contra hzn
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzn
  obtain ⟨hza, hzb, hzc⟩ := hzn
  obtain ⟨x, y, hxy, hi⟩ := Finset.card_eq_two.1 (hc i)
  have three : ∀ t0 t1, t0 ∈ E i → t1 ∈ E i → t0 ≠ z → t1 ≠ z → t0 = t1 := by
    intro t0 t1 h0 h1 n0 n1
    rw [hi] at hz h0 h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz h0 h1
    aesop
  obtain ⟨t0, ht0⟩ := hint i i0
  obtain ⟨t1, ht1⟩ := hint i i1
  obtain ⟨t2, ht2⟩ := hint i i2
  rw [Finset.mem_inter] at ht0 ht1 ht2
  have m0 := ht0.2
  have m1 := ht1.2
  have m2 := ht2.2
  rw [h0] at m0
  rw [hc1] at m1
  rw [hd2] at m2
  simp only [Finset.mem_insert, Finset.mem_singleton] at m0 m1 m2
  have n0 : t0 ≠ z := by
    rintro rfl
    rcases m0 with h | h
    · exact hza h
    · exact hzb h
  have n1 : t1 ≠ z := by
    rintro rfl
    rcases m1 with h | h
    · exact hzb h
    · exact hzc h
  have n2 : t2 ≠ z := by
    rintro rfl
    rcases m2 with h | h
    · exact hza h
    · exact hzc h
  have e01 := three t0 t1 ht0.1 ht1.1 n0 n1
  have e02 := three t0 t2 ht0.1 ht2.1 n0 n2
  subst e01
  subst e02
  rcases m0 with h | h <;> rcases m1 with h' | h' <;> rcases m2 with h'' | h'' <;> simp_all
