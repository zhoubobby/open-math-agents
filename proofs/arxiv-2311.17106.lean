import OMAStatements.S_arxiv_2311_17106
import Mathlib

open OMA.S_arxiv_2311_17106 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17106.main := by
  intro e m he hm a b c d hb0 hbe hd0 hdm
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨?_, ?_⟩
  · rintro ⟨hc, hd⟩
    simp only [qme, rme] at hc hd
    subst hc hd
    have := Int.mul_ediv_add_emod a (m : ℤ)
    linear_combination -(e : ℤ) * this
  · intro hcop heq
    have hco : IsCoprime (m : ℤ) (e : ℤ) := (Nat.isCoprime_iff_coprime.mpr hcop).symm
    have hdvd : (m : ℤ) ∣ (a - d) * e := ⟨c - b, by linear_combination heq⟩
    obtain ⟨t, ht⟩ := hco.dvd_of_dvd_mul_right hdvd
    have ha : a = d + m * t := by linarith
    subst ha
    have hmod : (d + m * t) % (m : ℤ) = d := by
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hd0 hdm]
    have hdiv : (d + m * t) / (m : ℤ) = t := by
      rw [Int.add_mul_ediv_left _ _ hm', Int.ediv_eq_zero_of_lt hd0 hdm, zero_add]
    simp only [qme, rme, hmod, hdiv, and_true]
    have h2 : (m : ℤ) * (c - (e * t + b)) = 0 := by linear_combination -heq
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hm'
    · linarith
