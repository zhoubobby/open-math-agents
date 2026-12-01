import OMAStatements.S_mo_475058
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_475058.main := by
  intro N
  obtain ⟨p, hp, hNp, hmod⟩ := Nat.exists_prime_gt_modEq_one N (by norm_num : (4 : ℕ) ≠ 0)
  haveI := Fact.mk hp
  have h4 : p % 4 ≠ 3 := by
    have h1 : p % 4 = 1 := hmod
    omega
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) h4
  have hns : ∀ c : ℕ, c ^ 2 ≠ p := by
    intro c hc
    have hdvd : c ∣ p := ⟨c, by rw [← hc]; ring⟩
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h1
    · rw [h1] at hc
      have := hp.two_le
      omega
    · rw [h1] at hc
      have := hp.two_le
      nlinarith
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0] at hab
      exact absurd (by simpa using hab) (hns b)
    · exact h0
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · rw [h0] at hab
      exact absurd (by simpa using hab) (hns a)
    · exact h0
  exact ⟨p, a, b, hNp, hp, ha, hb, hab⟩
