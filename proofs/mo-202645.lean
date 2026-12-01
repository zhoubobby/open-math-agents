import OMAStatements.S_mo_202645
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_202645.main := by
  intro x hx h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set v := padicValInt 2 x with hv
  have hdvd : ((2 : ℕ) : ℤ) ^ v ∣ x := (padicValInt_dvd_iff v x).mpr (Or.inr le_rfl)
  have hle : (2 : ℤ) ^ v ≤ |x| := by
    have := Int.le_of_dvd (abs_pos.mpr hx) ((dvd_abs _ _).mpr hdvd)
    simpa using this
  have hq : (x : ℚ) ≠ 0 := by exact_mod_cast hx
  rw [padicNorm.eq_zpow_of_nonzero hq, padicValRat.of_int] at h
  have hleQ : (2 : ℚ) ^ v ≤ |(x : ℚ)| := by exact_mod_cast hle
  have hpos : (0 : ℚ) < (2 : ℚ) ^ (-(v : ℤ)) := zpow_pos (by norm_num) _
  have e : (2 : ℚ) ^ v * (2 : ℚ) ^ (-(v : ℤ)) = 1 := by
    rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num))]
  push_cast at h
  nlinarith
