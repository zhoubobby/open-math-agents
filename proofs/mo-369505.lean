import OMAStatements.S_mo_369505
import Mathlib

open OMA.S_mo_369505 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_369505.main := by
  let g : ℤ[X] → ℤ[X] := fun p => if p.natDegree = 0 then C (2 ^ (p.coeff 0).toNat) else 0
  have hdeg : ∀ p : ℤ[X], (p + 1).natDegree = p.natDegree := by
    intro p
    rw [← C_1, natDegree_add_C]
  refine ⟨g, fun p _ => ?_, ?_, fun p hp => ?_⟩
  · simp only [g]
    split_ifs
    · right
      rw [leadingCoeff_C]
      positivity
    · left
      rfl
  · simp [g]
  · simp only [g, hdeg]
    split_ifs with h
    · have hc : 0 ≤ p.coeff 0 := by
        rcases hp with rfl | hp
        · simp
        · rw [leadingCoeff, h] at hp
          exact hp.le
      rw [coeff_add, coeff_one_zero, Int.toNat_add hc (by norm_num), Int.toNat_one, pow_succ, C_mul,
        mul_comm]
      simp
    · simp
