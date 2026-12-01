import OMAStatements.S_mo_323722
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_323722.main := by
  intro n hn m
  constructor
  · rintro ⟨s, hcard, hle, hsum⟩
    have h1 : ∀ x ∈ s.map (fun d => d.2 - d.1 + 1), (1 : ℤ) ≤ x := by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp hx
      have := hle d hd
      linarith
    have h2 := Multiset.card_nsmul_le_sum h1
    rw [Multiset.card_map, hcard, hsum, nsmul_eq_mul, mul_one] at h2
    refine ⟨?_, by exact_mod_cast h2⟩
    by_contra h0
    push Not at h0
    have hm : m = 0 := by omega
    rw [hm, Multiset.card_eq_zero] at hcard
    rw [hcard] at hsum
    simp at hsum
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨(0, (n : ℤ) - m) ::ₘ Multiset.replicate (m - 1) (0, 0), ?_, ?_, ?_⟩
    · simp; omega
    · intro d hd
      rcases Multiset.mem_cons.mp hd with h | h
      · rw [h]; simp; omega
      · rw [Multiset.eq_of_mem_replicate h]
    · simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_replicate,
        Multiset.sum_replicate, nsmul_eq_mul]
      push_cast [Nat.cast_sub h1]
      ring
