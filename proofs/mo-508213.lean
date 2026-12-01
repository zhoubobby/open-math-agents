import OMAStatements.S_mo_508213
import Mathlib

open OMA.S_mo_508213 in
theorem OMA.solution : type_of% @OMA.S_mo_508213.main := by
  have R : ∀ (l : List ℤ) (k : ℕ), partialAlt l (k + 1) = l.getD k 0 - partialAlt l k := by
    intro l k
    unfold partialAlt
    rw [Finset.sum_Icc_succ_top (by omega)]
    rw [show k + 1 - (k + 1) = 0 by omega, pow_zero, one_mul, show k + 1 - 1 = k by omega]
    have : ∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k + 1 - j) * l.getD (j - 1) 0 =
        -∑ j ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k - j) * l.getD (j - 1) 0 := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
      rw [show k + 1 - j = k - j + 1 by omega, pow_succ]
      ring
    rw [this]; ring
  have partA : ∀ l : List ℤ, (∀ x ∈ l, 0 < x) → Valid l →
      ∀ i, i < l.length → l.getD i 0 = 1 → i = 0 ∨ i = l.length - 1 := by
    intro l _ hv i hi h1
    by_contra hne
    push Not at hne
    obtain ⟨hi0, hin⟩ := hne
    have hP1 := hv.2 (i + 1) (by omega) (by omega)
    have hP0 := hv.2 i (by omega) (by omega)
    rw [R, h1] at hP1
    omega
  refine ⟨partA, ?_⟩
  rintro ⟨l, hperm, hv⟩
  have hlen : l.length = 6 := by simpa using hperm.length_eq
  have hmem : ∀ x ∈ l, x = 1 ∨ x = 2 := by
    intro x hx
    have := hperm.subset hx
    simp at this
    exact this
  have hpos : ∀ x ∈ l, 0 < x := by
    intro x hx; rcases hmem x hx with h | h <;> omega
  match l, hlen, hperm, hv, hmem, hpos with
  | [a, b, c, d, e, f], _, hperm, hv, hmem, hpos =>
    have hb : b ≠ 1 := fun h => by
      have := partA _ hpos hv 1 (by simp) (by simp [h]); simp at this
    have hc : c ≠ 1 := fun h => by
      have := partA _ hpos hv 2 (by simp) (by simp [h]); simp at this
    have hd : d ≠ 1 := fun h => by
      have := partA _ hpos hv 3 (by simp) (by simp [h]); simp at this
    have he : e ≠ 1 := fun h => by
      have := partA _ hpos hv 4 (by simp) (by simp [h]); simp at this
    have hb2 : b = 2 := (hmem b (by simp)).resolve_left hb
    have hc2 : c = 2 := (hmem c (by simp)).resolve_left hc
    have hd2 : d = 2 := (hmem d (by simp)).resolve_left hd
    have he2 : e = 2 := (hmem e (by simp)).resolve_left he
    have hcount := hperm.count_eq 2
    subst hb2 hc2 hd2 he2
    simp [List.count_cons] at hcount
    split_ifs at hcount <;> omega
