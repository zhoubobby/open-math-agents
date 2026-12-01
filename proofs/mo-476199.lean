import OMAStatements.S_mo_476199
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_476199.main := by
  have hsq : ∀ r < 24, Nat.Coprime r 24 → r ^ 2 % 24 = 1 := by decide
  have key : ∀ a n : ℕ, Nat.Coprime a 24 → Odd n → a ^ n % 24 = a % 24 := by
    intro a n ha hn
    obtain ⟨k, rfl⟩ := hn
    have hc : Nat.Coprime (a % 24) 24 := by
      rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
      exact ha
    have h2 : a ^ 2 % 24 = 1 := by
      rw [Nat.pow_mod]; exact hsq _ (Nat.mod_lt _ (by norm_num)) hc
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, h2, one_pow]
    simp
  intro p q r x y z _ _ _ hp hq hr _ _ _ hx hy hz e1 e2
  have h1 := key p x hp hx
  have h2 := key q y hq hy
  have h3 := key r z hr hz
  generalize p ^ x = P at *
  generalize q ^ y = Q at *
  generalize r ^ z = R at *
  omega
