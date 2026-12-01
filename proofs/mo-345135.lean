import OMAStatements.S_mo_345135
import Mathlib

open OMA.S_mo_345135 in
theorem OMA.solution : type_of% @OMA.S_mo_345135.main := by
  have decomp : ∀ k ∈ S, ∃ a b c : ℕ, k = (a + 2 * b, a + 2 * c, a + b + c) := by
    rintro ⟨k1, k2, k3⟩ hk
    simp only [S, Set.mem_setOf_eq] at hk
    rcases le_total k1 k2 with h | h
    · refine ⟨k1, 0, (k2 - k1) / 2, ?_⟩
      ext <;> simp <;> omega
    · refine ⟨k2, (k1 - k2) / 2, 0, ?_⟩
      ext <;> simp <;> omega
  refine ⟨decomp, ?_⟩
  intro k hk
  constructor
  · rintro ⟨hk0, hirr⟩
    obtain ⟨a, b, c, rfl⟩ := decomp _ hk
    have hpos : 1 ≤ a + b + c := by
      by_contra h0
      apply hk0
      have : a = 0 ∧ b = 0 ∧ c = 0 := by omega
      obtain ⟨rfl, rfl, rfl⟩ := this
      rfl
    by_contra hnot
    -- split off one generator
    have split : ∃ x y : ℕ × ℕ × ℕ, x ∈ S ∧ y ∈ S ∧ x ≠ 0 ∧ y ≠ 0 ∧
        x + y = (a + 2 * b, a + 2 * c, a + b + c) := by
      rcases Nat.eq_zero_or_pos a with ha | ha
      · rcases Nat.eq_zero_or_pos b with hb | hb
        · subst ha hb
          have hc2 : 2 ≤ c := by
            by_contra h; apply hnot; have : c = 1 := by omega
            subst this; simp
          refine ⟨(0, 2, 1), (0, 2 * c - 2, c - 1), by simp [S], by simp [S]; omega,
            by simp, by simp; omega, ?_⟩
          ext <;> simp <;> omega
        · refine ⟨(2, 0, 1), (a + 2 * b - 2, a + 2 * c, a + b + c - 1), by simp [S],
            by simp [S]; omega, by simp, ?_, ?_⟩
          · intro h0
            have := congrArg (fun t => t.2.2) h0
            simp at this
            apply hnot
            have hb1 : b = 1 := by omega
            have hc0 : c = 0 := by omega
            subst ha hb1 hc0; simp
          · ext <;> simp <;> omega
      · refine ⟨(1, 1, 1), (a - 1 + 2 * b, a - 1 + 2 * c, a - 1 + b + c), by simp [S],
          by simp [S]; omega, by simp, ?_, ?_⟩
        · intro h0
          have := congrArg (fun t => t.2.2) h0
          simp at this
          apply hnot
          have ha1 : a = 1 := by omega
          have hb0 : b = 0 := by omega
          have hc0 : c = 0 := by omega
          subst ha1 hb0 hc0; simp
        · ext <;> simp <;> omega
    obtain ⟨x, y, hx, hy, hx0, hy0, hxy⟩ := split
    rcases hirr x hx y hy hxy with h | h
    · exact hx0 h
    · exact hy0 h
  · intro hmem
    refine ⟨?_, ?_⟩
    · rcases hmem with h | h | h <;> simp_all
    · rintro ⟨x1, x2, x3⟩ hx ⟨y1, y2, y3⟩ hy hxy
      simp only [S, Set.mem_setOf_eq] at hx hy
      have e := hxy
      simp only [Prod.mk_add_mk, Prod.ext_iff] at e
      rcases hmem with h | h | h <;> simp only [Set.mem_singleton_iff, Prod.ext_iff] at h <;>
        rcases (show x3 = 0 ∨ y3 = 0 by omega) with h3 | h3 <;>
        [left; right; left; right; left; right] <;> ext <;> simp <;> omega
