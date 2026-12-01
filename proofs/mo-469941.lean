import OMAStatements.S_mo_469941
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_469941.main := by
  intro p hp hlt hmod L M h
  have hL : L < 29 := by
    by_contra hc
    have h1 : 29 ≤ L := Nat.le_of_not_lt hc
    have h2 : 29 * 29 ≤ L * L := Nat.mul_le_mul h1 h1
    nlinarith [Nat.zero_le (27 * M ^ 2)]
  have hM : M < 6 := by
    by_contra hc
    have h1 : 6 ≤ M := Nat.le_of_not_lt hc
    have h2 : 6 * 6 ≤ M * M := Nat.mul_le_mul h1 h1
    nlinarith [Nat.zero_le (L ^ 2)]
  have hpS : p ∈ ({7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157,
      163, 181, 193, 199} : Finset ℕ) := by
    interval_cases p <;>
      first
        | (exfalso; revert hp; norm_num; done)
        | (exfalso; revert hmod; norm_num; done)
        | decide
  have key : ∀ q ∈ ({7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157,
      163, 181, 193, 199} : Finset ℕ), ∀ l < 29, ∀ m < 6, l ^ 2 + 27 * m ^ 2 = 4 * q →
      ((∃ x < q, x ^ 3 % q = 3 % q) ↔ 3 ∣ m) := by decide +kernel
  have hk := key p hpS L hL M hM h
  rw [← hk]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x % p, Nat.mod_lt _ hp.pos, ?_⟩
    calc (x % p) ^ 3 % p = x ^ 3 % p := (Nat.pow_mod x 3 p).symm
      _ = 3 % p := hx
  · rintro ⟨x, -, hx⟩
    exact ⟨x, hx⟩
