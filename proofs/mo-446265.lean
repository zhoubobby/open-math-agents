import OMAStatements.S_mo_446265
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_446265.main := by
  refine ⟨fun G _ h => ?_, fun G _ h => ?_⟩
  · obtain ⟨g, k, hg, hk, hgk⟩ := h 1 1 2 one_pos one_pos two_pos
    rw [orderOf_eq_one_iff] at hg
    rw [hg, one_mul, hk] at hgk
    exact absurd hgk (by norm_num)
  · have hnc : ∃ a b : G, a * b ≠ b * a := by
      obtain ⟨g, k, hg, hk, hgk⟩ := h 2 2 3 (by norm_num) (by norm_num) (by norm_num)
      refine ⟨g, k, fun hc => ?_⟩
      have hg2 : g ^ 2 = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
      have hk2 : k ^ 2 = 1 := by rw [← hk]; exact pow_orderOf_eq_one k
      have h2 : (g * k) ^ 2 = 1 := by
        rw [(show Commute g k from hc).mul_pow, hg2, hk2, one_mul]
      have := orderOf_dvd_of_pow_eq_one h2
      rw [hgk] at this
      exact absurd this (by norm_num)
    refine ⟨?_, ?_, hnc⟩
    · by_contra hfin
      rw [not_infinite_iff_finite] at hfin
      obtain ⟨g, k, hg, -, -⟩ := h (Nat.card G + 2) 2 2 (by omega) (by norm_num) (by norm_num)
      have := orderOf_le_card (G := G) (x := g)
      omega
    · intro hcyc
      obtain ⟨a, b, hab⟩ := hnc
      exact hab ((IsCyclic.commGroup (α := G)).mul_comm a b)
