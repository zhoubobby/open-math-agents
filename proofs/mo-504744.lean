import OMAStatements.S_mo_504744
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_504744.main := by
  intro x n y hx hn h
  have hx2 : 2 ≤ x := by omega
  rw [← Nat.geomSum_eq hx2 n] at h
  have key : ∀ m : ℕ, (∑ k ∈ Finset.range (m + 2), x ^ k) % 4 = 3 := by
    intro m
    induction m with
    | zero =>
      simp [Finset.sum_range_succ]
      omega
    | succ m ih =>
      have e : ∑ k ∈ Finset.range (m + 1 + 2), x ^ k =
          (∑ k ∈ Finset.range (m + 2), x ^ k) + x ^ (m + 2) := Finset.sum_range_succ _ _
      have hpow : x ^ (m + 2) % 4 = 0 := by
        have e2 : x ^ (m + 2) = x ^ m * (x * x) := by ring
        have h4 : (x * x) % 4 = 0 := by
          have h5 := Nat.mul_mod x x 4
          rw [hx] at h5
          simpa using h5
        rw [e2, Nat.mul_mod, h4]
        simp
      rw [e]
      omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h3 := key m
  rw [h] at h3
  have hy : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
  rcases hy with h0 | h0 | h0 | h0 <;>
    (have h5 := Nat.pow_mod y 2 4
     rw [h0] at h5
     norm_num at h5
     omega)
