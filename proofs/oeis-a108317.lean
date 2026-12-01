import OMAStatements.S_oeis_a108317
import Mathlib

open OMA.S_oeis_a108317 in
theorem OMA.solution : type_of% @OMA.S_oeis_a108317.main := by
  have hR0 : ∀ n, repeatDigits n 0 = 0 := by intro n; simp [repeatDigits]
  have hRs : ∀ n k, repeatDigits n (k + 1) =
      n + 10 ^ (Nat.digits 10 n).length * repeatDigits n k := by
    intro n k
    simp only [repeatDigits, List.replicate_succ, List.flatten_cons, Nat.ofDigits_append,
      Nat.ofDigits_digits]
  have hge : ∀ n k, 0 < k → n ≤ repeatDigits n k := by
    intro n k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
    rw [zero_add, hRs]
    omega
  have key : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ),
      ((10 : ZMod p) ^ (Nat.digits 10 n).length = 1) → ((n + 1 : ℕ) : ZMod p) = 0 → p < n + 1 →
      ∀ k, 0 < k → ¬ (repeatDigits n k + k).Prime := by
    intro p _ n h10 hn1 hpn k hk hprime
    have hmod : ∀ k, (repeatDigits n k : ZMod p) = n * k := by
      intro k
      induction k with
      | zero => simp [hR0]
      | succ k ih =>
        rw [hRs]
        push_cast
        rw [h10, ih]
        ring
    have hdvd : p ∣ repeatDigits n k + k := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [hmod]
      have : ((n : ZMod p) + 1) = 0 := by exact_mod_cast hn1
      linear_combination (k : ZMod p) * this
    rcases (Nat.Prime.eq_one_or_self_of_dvd hprime p hdvd) with h | h
    · exact (Fact.out : p.Prime).one_lt.ne' h
    · have := hge n k hk
      omega
  have h3 : ∀ n, n % 3 = 2 → 2 < n → ∀ k, 0 < k → ¬ (repeatDigits n k + k).Prime := by
    intro n hn hn2
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    refine key 3 n ?_ ?_ (by omega)
    · rw [show (10 : ZMod 3) = 1 by rfl, one_pow]
    · rw [ZMod.natCast_eq_zero_iff]; omega
  have h11 : ∀ n, (Nat.digits 10 n).length = 2 → (n + 1) % 11 = 0 → 11 ≤ n →
      ∀ k, 0 < k → ¬ (repeatDigits n k + k).Prime := by
    intro n hl hn hn2
    have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    refine key 11 n ?_ ?_ (by omega)
    · rw [hl]; rfl
    · rw [ZMod.natCast_eq_zero_iff]; omega
  intro n hn k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
    | exact h3 _ (of_decide_eq_true rfl) (of_decide_eq_true rfl) k hk
    | exact h11 _ (by norm_num) (of_decide_eq_true rfl) (of_decide_eq_true rfl) k hk
