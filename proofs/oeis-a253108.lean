import OMAStatements.S_oeis_a253108
import Mathlib

open OMA.S_oeis_a253108 in
theorem OMA.solution : type_of% @OMA.S_oeis_a253108.main := by
  intro k hk hp
  have hbig : 49 ≤ P k := by
    unfold P
    have : 1 ≤ k ^ 3 := Nat.one_le_pow _ _ hk
    have : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ hk
    omega
  have hmod : ∀ q : ℕ, P k % q = (4 * (k % q) ^ 3 + 14 * (k % q) ^ 2 + 20 * (k % q) + 11) % q := by
    intro q
    unfold P
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  have key : ∀ q : ℕ, 1 < q → q < 49 → P k % q = 0 → False := by
    intro q hq1 hq2 h0
    have hd : q ∣ P k := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd q hd with h | h <;> omega
  refine ⟨fun h => key 5 (by norm_num) (by norm_num) ?_, fun h => key 7 (by norm_num) (by norm_num) ?_,
    fun h => key 11 (by norm_num) (by norm_num) ?_⟩
  · rw [hmod, h]; norm_num
  · rw [hmod, h]; norm_num
  · rw [hmod, h]; norm_num
