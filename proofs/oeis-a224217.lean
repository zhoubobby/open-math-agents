import OMAStatements.S_oeis_a224217
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a224217.main := by
  intro b hp
  by_contra hb
  have h9 : 9 ≤ b ^ 2 + 4 * b + 9 := Nat.le_add_left 9 _
  have key : 2 ∣ b ^ 2 + 4 * b + 9 ∨ 3 ∣ b ^ 2 + 4 * b + 9 := by
    have : b % 2 = 1 ∨ (b % 2 = 0 ∧ (b % 3 = 0 ∨ b % 3 = 2)) := by omega
    rcases this with h | ⟨h, h'⟩
    · left
      apply Nat.dvd_of_mod_eq_zero
      simp [Nat.add_mod, Nat.pow_mod, Nat.mul_mod, h]
    · right
      apply Nat.dvd_of_mod_eq_zero
      rcases h' with h' | h' <;> simp [Nat.add_mod, Nat.pow_mod, Nat.mul_mod, h']
  rcases key with h | h
  · rcases (Nat.Prime.eq_one_or_self_of_dvd hp 2 h) with h1 | h1 <;> omega
  · rcases (Nat.Prime.eq_one_or_self_of_dvd hp 3 h) with h1 | h1 <;> omega
