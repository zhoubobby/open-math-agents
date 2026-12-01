import OMAStatements.S_mo_249566
import Mathlib

open OMA.S_mo_249566 in
theorem OMA.solution : type_of% @OMA.S_mo_249566.main := by
  constructor
  · intro x y F G hx hy hF hG
    set r := Real.sqrt (x ^ 2 + y ^ 2) with hr
    have hr2 : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
    have hrx : x < r := by
      rw [hr]; apply Real.lt_sqrt_of_sq_lt; nlinarith
    have hfs : fSol (x, y) = x * (x + r) := rfl
    rw [hfs]
    constructor
    · rintro ⟨h1, h2⟩
      have hGy : G = y ^ 2 := by
        have : G * (G - y ^ 2) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h
        · linarith
        · linarith
      refine ⟨hGy, ?_⟩
      have hprod : (F - x ^ 2 - x * r) * (F - x ^ 2 + x * r) = 0 := by
        rw [hGy] at h1; nlinarith
      rcases mul_eq_zero.mp hprod with h | h
      · linarith
      · nlinarith
    · rintro ⟨hGy, hFv⟩
      rw [hGy, hFv]
      constructor
      · nlinarith
      · ring
  · intro hq
    have hc := hq 2
    have hP : ((1 : ℝ), (1 / 100 : ℝ)) ∈ {p : ℝ × ℝ | p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ∧
        2 ≤ fSol p} := by
      refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
      show 2 ≤ 1 * (1 + Real.sqrt (1 ^ 2 + (1 / 100) ^ 2))
      have : 1 ≤ Real.sqrt (1 ^ 2 + (1 / 100 : ℝ) ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
      linarith
    have hQ : ((17 / 20 : ℝ), (5 / 4 : ℝ)) ∈ {p : ℝ × ℝ | p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ∧
        2 ≤ fSol p} := by
      refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
      show 2 ≤ 17 / 20 * (17 / 20 + Real.sqrt ((17 / 20) ^ 2 + (5 / 4 : ℝ) ^ 2))
      have : 3 / 2 + 3 / 1000 ≤ Real.sqrt ((17 / 20 : ℝ) ^ 2 + (5 / 4 : ℝ) ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
      linarith
    have hM := hc hP hQ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    obtain ⟨_, hM2⟩ := hM
    have hmid : (1 / 2 : ℝ) • ((1 : ℝ), (1 / 100 : ℝ)) + (1 / 2 : ℝ) • ((17 / 20 : ℝ), (5 / 4 : ℝ)) =
        ((37 / 40 : ℝ), (63 / 100 : ℝ)) := by
      ext <;> simp <;> norm_num
    rw [hmid] at hM2
    change 2 ≤ 37 / 40 * (37 / 40 + Real.sqrt ((37 / 40) ^ 2 + (63 / 100 : ℝ) ^ 2)) at hM2
    have : Real.sqrt ((37 / 40 : ℝ) ^ 2 + (63 / 100 : ℝ) ^ 2) < 28 / 25 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
