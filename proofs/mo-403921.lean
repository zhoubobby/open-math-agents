import OMAStatements.S_mo_403921
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_403921.main := by
  have s2 : ∀ w : ZMod 2, w ≠ 0 → w ^ 4 = 1 := by decide
  have s3 : ∀ w : ZMod 3, w ≠ 0 → w ^ 4 = 1 := by decide
  have s5 : ∀ w : ZMod 5, w ≠ 0 → w ^ 4 = 1 := by decide
  intro p hp
  have hu : ∀ k : ℤ, IsUnit (k : ℤ_[p]) ↔ ((k : ZMod p) ≠ 0) := by
    intro k
    rw [PadicInt.isUnit_iff, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, ← PadicInt.norm_int_lt_one_iff_dvd]
    constructor
    · intro h; rw [h]; exact lt_irrefl _
    · intro h; exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp h)
  have hcast : ∀ u : ℤ, (u : ℤ_[p]) ^ 4 - 1 = ((u ^ 4 - 1 : ℤ) : ℤ_[p]) := by intro u; push_cast; ring
  have equiv : (∃ u : ℤ, IsUnit (u : ℤ_[p]) ∧ IsUnit ((u : ℤ_[p]) ^ 4 - 1)) ↔
      ∃ w : ZMod p, w ≠ 0 ∧ w ^ 4 ≠ 1 := by
    constructor
    · rintro ⟨u, h1, h2⟩
      rw [hcast, hu] at h2
      rw [hu] at h1
      refine ⟨u, h1, fun h => h2 ?_⟩
      push_cast; rw [h, sub_self]
    · rintro ⟨w, h1, h2⟩
      refine ⟨w.val, ?_, ?_⟩
      · rw [hu]; simpa using h1
      · rw [hcast, hu]; push_cast; simp only [ZMod.natCast_val, ZMod.cast_id', id]
        intro h; exact h2 (sub_eq_zero.mp h)
  rw [equiv]
  constructor
  · rintro ⟨w, h1, h2⟩
    by_contra hlt
    push_neg at hlt
    have h2le := hp.out.two_le
    interval_cases p
    · exact h2 (s2 w h1)
    · exact h2 (s3 w h1)
    · exact absurd hp.out (by norm_num)
    · exact h2 (s5 w h1)
    · exact absurd hp.out (by norm_num)
  · intro h7
    classical
    let S : Finset (ZMod p) := insert 0 (Polynomial.nthRoots 4 (1 : ZMod p)).toFinset
    have hS : S.card < (Finset.univ : Finset (ZMod p)).card := by
      rw [Finset.card_univ, ZMod.card]
      calc S.card ≤ (Polynomial.nthRoots 4 (1 : ZMod p)).toFinset.card + 1 := Finset.card_insert_le _ _
        _ ≤ (Polynomial.nthRoots 4 (1 : ZMod p)).card + 1 := by
            have := Multiset.toFinset_card_le (Polynomial.nthRoots 4 (1 : ZMod p)); omega
        _ ≤ 4 + 1 := by have := Polynomial.card_nthRoots 4 (1 : ZMod p); omega
        _ < p := by omega
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hS
    refine ⟨w, fun h => hw (by simp [S, h]), fun h => hw ?_⟩
    simp only [S, Finset.mem_insert, Multiset.mem_toFinset]
    right
    exact (Polynomial.mem_nthRoots (by norm_num)).mpr h
