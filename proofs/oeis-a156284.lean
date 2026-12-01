import OMAStatements.S_oeis_a156284
import Mathlib

open OMA.S_oeis_a156284 in
theorem OMA.solution : type_of% @OMA.S_oeis_a156284.main := by
  have key : ∀ k p q : ℕ, p ∈ A156284 → q ∈ A156284 → p < q → p + q ≠ 2 ^ k := by
    rintro k p q ⟨hp, hpo, hps⟩ ⟨hq, hqo, hqs⟩ hpq hsum
    have hp3 : 3 ≤ p := by
      rcases hp.eq_two_or_odd' with h | h
      · subst h
        exact absurd hpo (by decide)
      · have := hp.two_le
        rcases Nat.lt_or_ge p 3 with h3 | h3
        · interval_cases p
          exact absurd hpo (by decide)
        · exact h3
    have hk : 3 ≤ k := by
      by_contra hk
      push Not at hk
      interval_cases k <;> simp at hsum <;> omega
    have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [Survives] at hqs
    apply hqs k hk (by omega) (by omega)
    have hpe : 2 ^ k - q = p := by omega
    rw [hpe]
    exact ⟨hp, hps⟩
  intro k p q hp hq
  rcases lt_trichotomy p q with h | h | h
  · exact key k p q hp hq h
  · subst h
    intro hsum
    obtain ⟨hp1, hpo, -⟩ := hp
    rcases k with _ | k
    · simp at hsum
      omega
    · rw [pow_succ] at hsum
      have : p = 2 ^ k := by omega
      have hodd : Odd (2 ^ k) := this ▸ hpo
      rcases k with _ | k
      · simp at this
        exact hp1.one_lt.ne' this
      · rw [pow_succ] at hodd
        exact (Nat.not_even_iff_odd.mpr hodd) (Nat.even_mul.mpr (Or.inr even_two))
  · rw [add_comm]
    exact key k q p hq hp h
