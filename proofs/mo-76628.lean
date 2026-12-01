import OMAStatements.S_mo_76628
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_76628.main := by
  intro d hd hmod hdom hufd
  have hN : ∀ z : ℤ√(-(d : ℤ)), z.norm = z.re * z.re + d * z.im * z.im := by
    intro z; rw [Zsqrtd.norm_def]; ring
  have hNnn : ∀ z : ℤ√(-(d : ℤ)), 0 ≤ z.norm := by
    intro z; rw [hN]
    have := mul_nonneg (Int.natCast_nonneg d) (mul_self_nonneg z.im)
    nlinarith [mul_self_nonneg z.re]
  have hd5 : (5 : ℤ) ≤ d := by omega
  have h2re : (2 : ℤ√(-(d : ℤ))).re = 2 := rfl
  have h2im : (2 : ℤ√(-(d : ℤ))).im = 0 := rfl
  have hN2 : (2 : ℤ√(-(d : ℤ))).norm = 4 := by rw [hN, h2re, h2im]; ring
  have hirr : Irreducible (2 : ℤ√(-(d : ℤ))) := by
    rw [irreducible_iff]
    refine ⟨?_, ?_⟩
    · rw [Zsqrtd.isUnit_iff_norm_isUnit, hN2, Int.isUnit_iff]
      omega
    · intro a b hab
      have hn := congrArg Zsqrtd.norm hab
      rw [Zsqrtd.norm_mul, hN2] at hn
      have ha := hNnn a
      have hb := hNnn b
      have hnot2 : ∀ z : ℤ√(-(d : ℤ)), z.norm ≠ 2 := by
        intro z hz
        rw [hN] at hz
        rcases eq_or_ne z.im 0 with h0 | h0
        · rw [h0] at hz
          have : z.re * z.re = 2 := by linarith
          have h3 : z.re ≤ 1 ∨ 2 ≤ z.re := by omega
          have h4 : z.re ≥ -1 ∨ z.re ≤ -2 := by omega
          rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> nlinarith
        · have : 1 ≤ z.im * z.im := by
            rcases lt_or_gt_of_ne h0 with h | h <;> nlinarith
          nlinarith
      have hbpos : 0 < b.norm := by
        rcases eq_or_lt_of_le hb with h | h
        · rw [← h] at hn; simp at hn
        · exact h
      have hale : a.norm ≤ 4 := by nlinarith
      have hna := hnot2 a
      interval_cases h : a.norm
      · simp at hn
      · left
        rw [Zsqrtd.isUnit_iff_norm_isUnit, h]; exact isUnit_one
      · exact absurd rfl hna
      · omega
      · right
        rw [Zsqrtd.isUnit_iff_norm_isUnit]
        have : b.norm = 1 := by linarith
        rw [this]; exact isUnit_one
  have hp : Prime (2 : ℤ√(-(d : ℤ))) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  have hprod : (⟨1, 1⟩ : ℤ√(-(d : ℤ))) * ⟨1, -1⟩ = 2 * ⟨2 * ((d : ℤ) / 4) + 1, 0⟩ := by
    have hdd : (d : ℤ) = 4 * ((d : ℤ) / 4) + 1 := by omega
    ext
    · simp only [Zsqrtd.re_mul, h2re, h2im]
      linarith
    · simp only [Zsqrtd.im_mul, h2re, h2im]
      ring
  have hdvd : (2 : ℤ√(-(d : ℤ))) ∣ (⟨1, 1⟩ : ℤ√(-(d : ℤ))) * ⟨1, -1⟩ := ⟨_, hprod⟩
  rcases hp.dvd_or_dvd hdvd with ⟨c, hc⟩ | ⟨c, hc⟩
  · have := congrArg Zsqrtd.im hc
    simp only [Zsqrtd.im_mul, h2re, h2im] at this
    omega
  · have := congrArg Zsqrtd.im hc
    simp only [Zsqrtd.im_mul, h2re, h2im] at this
    omega
