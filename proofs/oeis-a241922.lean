import OMAStatements.S_oeis_a241922
import Mathlib

open OMA.S_oeis_a241922 ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_oeis_a241922.main := by
  intro m hm
  have key : ∀ k, k < m → m ^ 2 - k ^ 2 = (m - k) * (m + k) := by
    intro k hk
    have : (m - k) * (m + k) + k ^ 2 = m ^ 2 := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hk
      rw [show k + d + 1 - k = d + 1 by omega]
      ring
    omega
  have hmsq : m ≤ m ^ 2 := Nat.le_self_pow two_ne_zero m
  have aux : ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → p + q = 2 * m →
      (q - p) / 2 < m ^ 2 ∧ cardFactors (m ^ 2 - ((q - p) / 2) ^ 2) = 2 := by
    intro p q hp hq hle hpq
    have hp2 := hp.two_le
    have hk : (q - p) / 2 < m := by omega
    have e1 : m - (q - p) / 2 = p := by omega
    have e2 : m + (q - p) / 2 = q := by omega
    refine ⟨lt_of_lt_of_le hk hmsq, ?_⟩
    rw [key _ hk, e1, e2, cardFactors_mul hp.ne_zero hq.ne_zero, cardFactors_apply_prime hp,
      cardFactors_apply_prime hq]
  have hE : (∃ k, k < m ^ 2 ∧ cardFactors (m ^ 2 - k ^ 2) = 2) ↔
      ((∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * m) ∨ Nat.IsSemiprime (2 * m - 1)) := by
    constructor
    · rintro ⟨k, -, hk⟩
      by_cases hkm : k < m
      · rw [key k hkm, cardFactors_mul (by omega) (by omega)] at hk
        have h1 : cardFactors (m + k) ≠ 0 := by
          rw [ne_eq, cardFactors_eq_zero_iff_eq_zero_or_one]; omega
        rcases (by omega : cardFactors (m - k) = 0 ∨ cardFactors (m - k) = 1 ∨
            cardFactors (m - k) = 2) with h | h | h
        · have h' := h
          rw [cardFactors_eq_zero_iff_eq_zero_or_one] at h'
          have hmk : m - k = 1 := by rcases h' with h' | h' <;> omega
          right
          have e : 2 * m - 1 = m + k := by omega
          refine ⟨by omega, ?_⟩
          rw [e]
          omega
        · left
          refine ⟨m - k, m + k, cardFactors_eq_one_iff_prime.mp h,
            cardFactors_eq_one_iff_prime.mp (by omega), by omega⟩
        · omega
      · have : m ^ 2 - k ^ 2 = 0 :=
          Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left (not_lt.mp hkm) 2)
        rw [this, cardFactors_zero] at hk
        omega
    · rintro (⟨p, q, hp, hq, hpq⟩ | ⟨h0, h2⟩)
      · rcases le_total p q with hle | hle
        · exact ⟨_, aux p q hp hq hle hpq⟩
        · exact ⟨_, aux q p hq hp hle (by omega)⟩
      · refine ⟨m - 1, by omega, ?_⟩
        rw [key (m - 1) (by omega), show m - (m - 1) = 1 by omega, one_mul,
          show m + (m - 1) = 2 * m - 1 by omega]
        exact h2
  have hsq : ∀ k : ℕ, k ^ 2 ≠ 2 := by
    intro k hk
    have : k ≤ 1 := by nlinarith
    interval_cases k <;> simp at hk
  refine ⟨?_, ?_⟩
  · unfold a
    split_ifs with h
    · exact ⟨fun _ => hE.mp h, fun _ => hsq _⟩
    · exact ⟨fun h2 => absurd rfl h2, fun hr => absurd (hE.mpr hr) h⟩
  · intro p q hp hq hle hpq
    have hP := aux p q hp hq hle hpq
    unfold a
    rw [dif_pos ⟨_, hP⟩]
    exact Nat.pow_le_pow_left (Nat.find_min' _ hP) 2
