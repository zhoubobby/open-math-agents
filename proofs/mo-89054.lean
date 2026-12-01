import OMAStatements.S_mo_89054
import Mathlib

open OMA.S_mo_89054 in
theorem OMA.solution : type_of% @OMA.S_mo_89054.main := by
  refine ⟨?_, ⟨⟨1, 0, 0, 0, by norm_num⟩, ⟨0, 1, 0, 0, by norm_num⟩, ?_⟩,
    ⟨⟨1, 0, 0, 0, by norm_num⟩, ⟨1, 1, 0, 0, by norm_num⟩, ?_⟩⟩
  · rintro A B m n ⟨x1, y1, z1, w1, rfl⟩ ⟨x2, y2, z2, w2, rfl⟩
    refine ⟨x1 * x2 - A * y1 * y2 - B * z1 * z2 - A * B * w1 * w2,
      x1 * y2 + y1 * x2 + B * (z1 * w2 - w1 * z2),
      x1 * z2 + z1 * x2 + A * (w1 * y2 - y1 * w2),
      x1 * w2 + w1 * x2 + y1 * z2 - z1 * y2, ?_⟩
    ring
  · rintro ⟨x, y, z, w, h⟩
    have hx : x ^ 2 ≤ 7 := by nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg w]
    have hz : z ^ 2 ≤ 7 := by nlinarith [sq_nonneg y, sq_nonneg x, sq_nonneg w]
    have hy : y ^ 2 ≤ 3 := by nlinarith [sq_nonneg x, sq_nonneg z, sq_nonneg w]
    have hw : w ^ 2 ≤ 3 := by nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg x]
    have hx' : -2 ≤ x ∧ x ≤ 2 := by constructor <;> nlinarith
    have hz' : -2 ≤ z ∧ z ≤ 2 := by constructor <;> nlinarith
    have hy' : -1 ≤ y ∧ y ≤ 1 := by constructor <;> nlinarith
    have hw' : -1 ≤ w ∧ w ≤ 1 := by constructor <;> nlinarith
    obtain ⟨hx1, hx2⟩ := hx'
    obtain ⟨hz1, hz2⟩ := hz'
    obtain ⟨hy1, hy2⟩ := hy'
    obtain ⟨hw1, hw2⟩ := hw'
    interval_cases x <;> interval_cases y <;> interval_cases z <;> interval_cases w <;> omega
  · rintro ⟨x, y, z, w, h⟩
    have h1 : 0 ≤ 3 * z ^ 2 + z * w + 3 * w ^ 2 := by nlinarith [sq_nonneg (z + w), sq_nonneg (z - w)]
    have h2 : 0 ≤ 3 * x ^ 2 + x * y + 3 * y ^ 2 := by nlinarith [sq_nonneg (x + y), sq_nonneg (x - y)]
    have hx' : -2 ≤ x ∧ x ≤ 2 := by constructor <;> nlinarith [sq_nonneg (x + 6 * y), sq_nonneg (z + w)]
    have hy' : -2 ≤ y ∧ y ≤ 2 := by constructor <;> nlinarith [sq_nonneg (6 * x + y), sq_nonneg (z + w)]
    have hz' : -2 ≤ z ∧ z ≤ 2 := by constructor <;> nlinarith [sq_nonneg (z + 6 * w), sq_nonneg (x + y)]
    have hw' : -2 ≤ w ∧ w ≤ 2 := by constructor <;> nlinarith [sq_nonneg (6 * z + w), sq_nonneg (x + y)]
    obtain ⟨hx1, hx2⟩ := hx'
    obtain ⟨hz1, hz2⟩ := hz'
    obtain ⟨hy1, hy2⟩ := hy'
    obtain ⟨hw1, hw2⟩ := hw'
    interval_cases x <;> interval_cases y <;> interval_cases z <;> interval_cases w <;> omega
