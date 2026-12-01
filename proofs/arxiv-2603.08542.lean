import OMAStatements.S_arxiv_2603_08542
import Mathlib

open OMA.S_arxiv_2603_08542 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2603_08542.main := by
  intro π hπ hL hR
  classical
  -- one-element-or-empty sets
  have hsing : ∀ (P : Prop) [Decidable P] (z : ℤ), ({x : ℤ | x = z ∧ P}).ncard = if P then 1 else 0 := by
    intro P _ z
    by_cases hP : P
    · rw [if_pos hP]
      have : {x : ℤ | x = z ∧ P} = {z} := by ext x; simp [hP]
      rw [this, Set.ncard_singleton]
    · rw [if_neg hP]
      have : {x : ℤ | x = z ∧ P} = ∅ := by ext x; simp [hP]
      rw [this, Set.ncard_empty]
  have hfin : ∀ (P : Prop) (z : ℤ), ({x : ℤ | x = z ∧ P}).Finite :=
    fun P z => (Set.finite_singleton z).subset (fun x hx => hx.1)
  have step : ∀ a : ℤ, (L π (a + 1) : ℤ) - R π (a + 1) = (L π a : ℤ) - R π a := by
    intro a
    obtain ⟨m, hm⟩ := hπ.2 (a + 1)
    -- left sets
    have hLeq : leftSet π (a + 1) ∪ {x | x = m ∧ m ≤ a} =
        leftSet π a ∪ {x | x = (a + 1) ∧ a + 1 < π (a + 1)} := by
      ext i
      simp only [leftSet, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨rfl, h3⟩)
        · by_cases hi : i = a + 1
          · right; exact ⟨hi, hi ▸ h2⟩
          · left; exact ⟨by omega, by omega⟩
        · left; exact ⟨h3, by omega⟩
      · rintro (⟨h1, h2⟩ | ⟨rfl, h3⟩)
        · by_cases him : i = m
          · right; exact ⟨him, him ▸ h1⟩
          · left
            refine ⟨by omega, ?_⟩
            have : π i ≠ a + 1 := fun h => him (hπ.1 (h.trans hm.symm))
            omega
        · left; exact ⟨le_rfl, h3⟩
    have hLd1 : Disjoint (leftSet π (a + 1)) {x | x = m ∧ m ≤ a} := by
      rw [Set.disjoint_left]
      rintro i ⟨h1, h2⟩ ⟨rfl, -⟩
      omega
    have hLd2 : Disjoint (leftSet π a) {x | x = (a + 1) ∧ a + 1 < π (a + 1)} := by
      rw [Set.disjoint_left]
      rintro i ⟨h1, h2⟩ ⟨rfl, -⟩
      omega
    have hLc := congrArg Set.ncard hLeq
    rw [Set.ncard_union_eq hLd1 (hL (a + 1)) (hfin _ _),
      Set.ncard_union_eq hLd2 (hL a) (hfin _ _), hsing, hsing] at hLc
    -- right sets
    have hReq : rightSet π (a + 1) ∪ {x | x = (a + 1) ∧ π (a + 1) ≤ a} =
        rightSet π a ∪ {x | x = m ∧ a + 1 < m} := by
      ext i
      simp only [rightSet, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨rfl, h3⟩)
        · by_cases him : i = m
          · right; exact ⟨him, him ▸ h1⟩
          · left
            refine ⟨by omega, ?_⟩
            have : π i ≠ a + 1 := fun h => him (hπ.1 (h.trans hm.symm))
            omega
        · left; exact ⟨by omega, h3⟩
      · rintro (⟨h1, h2⟩ | ⟨rfl, h3⟩)
        · by_cases hi : i = a + 1
          · right; exact ⟨hi, hi ▸ h2⟩
          · left; exact ⟨by omega, by omega⟩
        · left; exact ⟨h3, by omega⟩
    have hRd1 : Disjoint (rightSet π (a + 1)) {x | x = (a + 1) ∧ π (a + 1) ≤ a} := by
      rw [Set.disjoint_left]
      rintro i ⟨h1, h2⟩ ⟨rfl, -⟩
      omega
    have hRd2 : Disjoint (rightSet π a) {x | x = m ∧ a + 1 < m} := by
      rw [Set.disjoint_left]
      rintro i ⟨h1, h2⟩ ⟨rfl, -⟩
      omega
    have hRc := congrArg Set.ncard hReq
    rw [Set.ncard_union_eq hRd1 (hR (a + 1)) (hfin _ _),
      Set.ncard_union_eq hRd2 (hR a) (hfin _ _), hsing, hsing] at hRc
    simp only [L, R]
    by_cases hma : m = a + 1
    · have hp : π (a + 1) = a + 1 := hma ▸ hm
      split_ifs at hLc hRc <;> omega
    · have hp : π (a + 1) ≠ a + 1 := fun h => hma (hπ.1 (hm.trans h.symm))
      split_ifs at hLc hRc <;> omega
  have hup : ∀ a : ℤ, ∀ n : ℕ, (L π (a + n) : ℤ) - R π (a + n) = (L π a : ℤ) - R π a := by
    intro a n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ← add_assoc, step, ih]
  intro a b
  rcases le_total a b with h | h
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h)
    have := hup a n
    rw [← hn, add_sub_cancel] at this
    exact this.symm
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h)
    have := hup b n
    rw [← hn, add_sub_cancel] at this
    exact this
