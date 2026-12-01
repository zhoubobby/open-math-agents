import OMAStatements.S_mo_377343
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_377343.main := by
  intro n c x r hx hsum
  have hx' : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := fun i => by rcases hx i with h | h <;> rw [h] <;> norm_num
  refine ⟨fun hr => ?_, fun hr => ?_, fun hr hc => ?_, fun hr hc => ?_⟩
  · have hz : ∑ i, ((if 0 < c i then c i else 0) - c i * x i) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, hsum, hr, sub_self]
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ (if 0 < c i then c i else 0) - c i * x i := by
      intro i _
      obtain ⟨h0, h1⟩ := hx' i
      split_ifs with h
      · nlinarith
      · push Not at h
        nlinarith
    have he := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := he i (Finset.mem_univ _)
      rw [if_pos hi] at this
      rcases hx i with h | h
      · rw [h] at this
        linarith
      · exact h
    · have := he i (Finset.mem_univ _)
      rw [if_neg (by linarith)] at this
      rcases hx i with h | h
      · exact h
      · rw [h] at this
        linarith
  · have hz : ∑ i, (c i * x i - (if c i < 0 then c i else 0)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, hsum, hr, sub_self]
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ c i * x i - (if c i < 0 then c i else 0) := by
      intro i _
      obtain ⟨h0, h1⟩ := hx' i
      split_ifs with h
      · nlinarith
      · push Not at h
        nlinarith
    have he := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := he i (Finset.mem_univ _)
      rw [if_pos hi] at this
      rcases hx i with h | h
      · rw [h] at this
        linarith
      · exact h
    · have := he i (Finset.mem_univ _)
      rw [if_neg (by linarith)] at this
      rcases hx i with h | h
      · exact h
      · rw [h] at this
        linarith
  · have hnn : ∀ i ∈ Finset.univ, 0 ≤ c i * x i := fun i _ => mul_nonneg (hc i) (hx' i).1
    have he := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (hsum.trans hr)
    intro i hi
    have := he i (Finset.mem_univ _)
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  · have hnn : ∀ i ∈ Finset.univ, 0 ≤ -(c i * x i) := fun i _ => by
      have := mul_nonneg (neg_nonneg.mpr (hc i)) (hx' i).1
      linarith
    have hz : ∑ i, -(c i * x i) = 0 := by rw [Finset.sum_neg_distrib, hsum, hr, neg_zero]
    have he := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz
    intro i hi
    have := he i (Finset.mem_univ _)
    rcases mul_eq_zero.mp (neg_eq_zero.mp this) with h | h
    · linarith
    · exact h
