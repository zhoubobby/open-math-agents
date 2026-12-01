import OMAStatements.S_mo_83880
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_83880.main := by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
  have hex : (∃ x y : ℤ, x • (a1, a2) + y • (b1, b2) = (c1, c2)) ↔
      ∃ x y : ℤ, x * a1 + y * b1 = c1 ∧ x * a2 + y * b2 = c2 := by
    simp [Prod.ext_iff]
  rw [hex]
  simp only [OMA.S_mo_83880.latticeTest, OMA.S_mo_83880.det]
  constructor
  · rintro ⟨x, y, h1, h2⟩
    split_ifs with H1 H2 H3
    · exact ⟨⟨x, by rw [← h1, ← h2]; ring⟩, ⟨y, by rw [← h1, ← h2]; ring⟩⟩
    · have H1' : a1 * b2 - a2 * b1 = 0 := by simpa using H1
      refine ⟨?_, ?_, ?_⟩
      · rw [← h1, ← h2]; linear_combination y * H1'
      · rw [← h1, ← h2]; linear_combination (-x) * H1'
      · rw [← h1]
        exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left ..) x)
          (dvd_mul_of_dvd_right (Int.gcd_dvd_right ..) y)
    · push Not at H2
      obtain ⟨ha, hb⟩ := H2
      refine ⟨?_, ?_⟩
      · rw [← h1, ha, hb]; ring
      · rw [← h2]
        exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left ..) x)
          (dvd_mul_of_dvd_right (Int.gcd_dvd_right ..) y)
    · push Not at H2 H3
      obtain ⟨ha, hb⟩ := H2
      obtain ⟨ha', hb'⟩ := H3
      rw [← h1, ← h2, ha, hb, ha', hb']
      simp
  · intro h
    split_ifs at h with H1 H2 H3
    · obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := h
      refine ⟨x, y, ?_, ?_⟩
      · apply mul_left_cancel₀ H1
        linear_combination (-a1) * hx + (-b1) * hy
      · apply mul_left_cancel₀ H1
        linear_combination (-a2) * hx + (-b2) * hy
    · have H1' : a1 * b2 - a2 * b1 = 0 := by simpa using H1
      obtain ⟨hac, hbc, ⟨k, hk⟩⟩ := h
      have hg := Int.gcd_eq_gcd_ab a1 b1
      refine ⟨Int.gcdA a1 b1 * k, Int.gcdB a1 b1 * k, ?_, ?_⟩
      · rw [hk, hg]; ring
      · have e1 : Int.gcdA a1 b1 * k * a1 + Int.gcdB a1 b1 * k * b1 = c1 := by
          rw [hk, hg]; ring
        by_cases ha : a1 = 0
        · have hb : b1 ≠ 0 := by
            rcases H2 with h' | h'
            · exact absurd ha h'
            · exact h'
          apply mul_left_cancel₀ hb
          linear_combination (-(Int.gcdA a1 b1 * k)) * H1' + b2 * e1 - hbc
        · apply mul_left_cancel₀ ha
          linear_combination (Int.gcdB a1 b1 * k) * H1' + a2 * e1 - hac
    · push Not at H2
      obtain ⟨ha, hb⟩ := H2
      obtain ⟨hc1, ⟨k, hk⟩⟩ := h
      have hg := Int.gcd_eq_gcd_ab a2 b2
      refine ⟨Int.gcdA a2 b2 * k, Int.gcdB a2 b2 * k, ?_, ?_⟩
      · rw [ha, hb, hc1]; ring
      · rw [hk, hg]; ring
    · push Not at H2 H3
      obtain ⟨ha, hb⟩ := H2
      obtain ⟨ha', hb'⟩ := H3
      simp only [Prod.mk.injEq] at h
      refine ⟨0, 0, ?_, ?_⟩
      · rw [h.1]; ring
      · rw [h.2]; ring
