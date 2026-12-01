import OMAStatements.S_mo_486512
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_486512.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro d m n ⟨a, b, rfl⟩ ⟨c, e, rfl⟩
    refine ⟨a * c + d * b * e, Int.natAbs ((a : ℤ) * e - b * c), ?_⟩
    zify
    rw [sq_abs]
    ring
  · intro m x y hm hxy hc p hp hpm
    haveI := Fact.mk hp
    have hm0 : m ≠ 0 := by
      rintro rfl; exact not_squarefree_zero hm
    have hsq : IsSquare (-1 : ZMod m) :=
      ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime (by rw [hxy]; ring) hc
    have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, hm0⟩
    have h4 := Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hmem hsq
    obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq h4
    exact ⟨a, b, by rw [← hab]; ring⟩
  · refine ⟨Nat.prime_five.prime.squarefree, ?_, 1, 1, by norm_num, by norm_num, 2, Nat.prime_two,
      by norm_num, ?_⟩
    · rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.squarefree_mul_iff]
      exact ⟨by norm_num, Nat.prime_two.prime.squarefree, Nat.prime_three.prime.squarefree⟩
    · rintro ⟨a, b, h⟩
      have hb : b ≤ 0 := by nlinarith
      have hb0 : b = 0 := by omega
      subst hb0
      have ha : a ≤ 2 := by nlinarith
      interval_cases a <;> omega
