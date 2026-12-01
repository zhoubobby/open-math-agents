import OMAStatements.S_mo_364927
import Mathlib

open NumberField in
theorem OMA.solution : type_of% @OMA.S_mo_364927.main := by
  intro K _ _ a
  constructor
  · intro hp
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      refine ⟨Ideal.span {a}, hp, ?_, Ideal.subset_span (Set.mem_singleton a), ?_⟩
      · rw [Ne, Ideal.span_singleton_eq_bot]
        exact ha
      · rw [Ideal.absNorm_span_singleton]
  · rintro (rfl | ⟨P, hP, hP0, haP, hn⟩)
    · rw [Set.singleton_zero, Ideal.span_zero]
      exact Ideal.bot_prime
    · have hle : Ideal.span {a} ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr haP
      obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
      have hnorm := congrArg Ideal.absNorm hJ
      rw [map_mul, Ideal.absNorm_span_singleton, hn] at hnorm
      have hPn : Ideal.absNorm P ≠ 0 := by
        rw [Ne, Ideal.absNorm_eq_zero_iff]
        exact hP0
      have hJ1 : Ideal.absNorm J = 1 := by
        have : Ideal.absNorm P * 1 = Ideal.absNorm P * Ideal.absNorm J := by rw [mul_one]; exact hnorm
        exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hPn) this).symm
      rw [Ideal.absNorm_eq_one_iff] at hJ1
      rw [hJ, hJ1, Ideal.mul_top]
      exact hP
