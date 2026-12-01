import OMAStatements.S_arxiv_2201_02019
import Mathlib

open OMA.S_arxiv_2201_02019 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2201_02019.main := by
  intro k hk
  -- core relation
  have core : ∀ i₁ j₁ i₂ j₂ : ℕ, p k i₁ j₁ = p k i₂ j₂ →
      ((j₁ : ℤ) - j₂) = (k : ℤ) * (((i₁ : ℤ) - i₂) - 2 * ((j₁ : ℤ) - j₂)) := by
    intro i₁ j₁ i₂ j₂ h
    simp only [p] at h
    have h2 : 2 * ((2 * (k : ℤ) + 1) * ((j₁ : ℤ) - j₂) - (k : ℤ) * ((i₁ : ℤ) - i₂)) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · norm_num at h3
    · linear_combination h3
  have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
  refine ⟨?_, ?_⟩
  · intro i₁ j₁ i₂ j₂ hj1 hj1' hj2 hj2' _ _
    constructor
    · intro h
      have hc := core i₁ j₁ i₂ j₂ h
      set m := ((i₁ : ℤ) - i₂) - 2 * ((j₁ : ℤ) - j₂) with hm
      have hJ1 : ((j₁ : ℤ) - j₂) ≤ k - 1 := by push_cast; omega
      have hJ2 : -((k : ℤ) - 1) ≤ ((j₁ : ℤ) - j₂) := by push_cast; omega
      have hm0 : m = 0 := by
        rcases lt_trichotomy m 0 with hlt | heq | hgt
        · have : (k : ℤ) * m ≤ -k := by nlinarith
          linarith
        · exact heq
        · have : (k : ℤ) * m ≥ k := by nlinarith
          linarith
      rw [hm0, mul_zero] at hc
      have hj : j₁ = j₂ := by omega
      have hi : ((i₁ : ℤ) - i₂) = 0 := by rw [hc] at hm; linarith
      exact ⟨by omega, hj⟩
    · rintro ⟨rfl, rfl⟩; rfl
  · intro i₁ j₁ i₂ j₂ hj1 hj1' hj2 hj2' hi1 hi2 hle
    constructor
    · intro h
      have hc := core i₁ j₁ i₂ j₂ h
      set m := ((i₁ : ℤ) - i₂) - 2 * ((j₁ : ℤ) - j₂) with hm
      have hJ1 : ((j₁ : ℤ) - j₂) ≤ k := by push_cast; omega
      have hJ2 : -(k : ℤ) ≤ ((j₁ : ℤ) - j₂) := by push_cast; omega
      have hmr : m = -1 ∨ m = 0 ∨ m = 1 := by
        rcases lt_trichotomy m 0 with hlt | heq | hgt
        · by_cases hm1 : m = -1
          · left; exact hm1
          · have : m ≤ -2 := by omega
            have : (k : ℤ) * m ≤ -2 * k := by nlinarith
            linarith
        · right; left; exact heq
        · by_cases hm1 : m = 1
          · right; right; exact hm1
          · have : m ≥ 2 := by omega
            have : (k : ℤ) * m ≥ 2 * k := by nlinarith
            linarith
      rcases hmr with h1 | h1 | h1
      · rw [h1] at hc
        have : ((i₁ : ℤ) - i₂) = 2 * ((j₁ : ℤ) - j₂) - 1 := by linarith
        exfalso
        have : (i₂ : ℤ) ≤ i₁ := by exact_mod_cast hle
        linarith
      · rw [h1, mul_zero] at hc
        left
        have hi : ((i₁ : ℤ) - i₂) = 0 := by rw [hc] at hm; linarith
        exact ⟨by omega, by omega⟩
      · rw [h1, mul_one] at hc
        have hj1v : j₁ = k + 1 := by omega
        have hj2v : j₂ = 1 := by omega
        have hI : ((i₁ : ℤ) - i₂) = 2 * k + 1 := by rw [hc] at hm; linarith
        right
        have : i₁ = i₂ + (2 * k + 1) := by omega
        rcases Nat.lt_or_ge i₂ 1 with h0 | h0
        · left; exact ⟨by omega, by omega, hj1v, hj2v⟩
        · right; exact ⟨by omega, by omega, hj1v, hj2v⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
      · rfl
      · simp only [p]; push_cast; ring
      · simp only [p]; push_cast; ring
