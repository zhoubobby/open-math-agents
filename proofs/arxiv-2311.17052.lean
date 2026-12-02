import OMAStatements.S_arxiv_2311_17052
import Mathlib

open OMA.S_arxiv_2311_17052 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17052.main := by
  intro lam hlam
  set r := Real.sqrt lam with hrdef
  have hr2 : r ^ 2 = lam := Real.sq_sqrt hlam.le
  have hr0 : 0 < r := Real.sqrt_pos.mpr hlam
  have hL : ∀ ζ : ℝ, ζ < 1 → L (-ζ) = 1 / (1 - ζ) := by
    intro ζ hζ
    unfold L
    have e : (fun x : ℝ => Real.exp (-(-ζ) * x) * Real.exp (-x)) =
        fun x => Real.exp ((ζ - 1) * x) := by
      funext x; rw [← Real.exp_add]; ring_nf
    rw [e, integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero,
      show ζ - 1 = -(1 - ζ) by ring, div_neg, neg_div, neg_neg]
  have hv : ∀ ζ ∈ Set.Ioo (0 : ℝ) 1, v lam ζ = lam / (1 - ζ) + 1 / ζ := by
    rintro ζ ⟨h0, h1⟩
    unfold v
    rw [hL ζ h1]
    have : (1 : ℝ) - ζ ≠ 0 := by linarith
    field_simp
    ring
  have hgap : ∀ ζ ∈ Set.Ioo (0 : ℝ) 1, lam / (1 - ζ) + 1 / ζ - (1 + r) ^ 2 =
      ((1 + r) * ζ - 1) ^ 2 / (ζ * (1 - ζ)) := by
    rintro ζ ⟨h0, h1⟩
    have : (1 : ℝ) - ζ ≠ 0 := by linarith
    rw [← hr2]
    field_simp
    ring
  have hq : ∀ ζ ∈ Set.Ioo (0 : ℝ) 1, ∀ w : ℝ, lam / (1 - ζ) + 1 / ζ - w =
      (w * ζ ^ 2 - (1 + w - lam) * ζ + 1) / (ζ * (1 - ζ)) := by
    rintro ζ ⟨h0, h1⟩ w
    have : (1 : ℝ) - ζ ≠ 0 := by linarith
    field_simp
    ring
  set zs := 1 / (1 + r) with hzs
  have hzs0 : 0 < zs := by positivity
  have hzs1 : zs < 1 := by rw [hzs, div_lt_one (by linarith)]; linarith
  have hzsI : zs ∈ Set.Ioo (0 : ℝ) 1 := ⟨hzs0, hzs1⟩
  have hvzs : v lam zs = (1 + r) ^ 2 := by
    have := hgap zs hzsI
    rw [← hv zs hzsI] at this
    have h2 : (1 + r) * zs - 1 = 0 := by rw [hzs]; field_simp; ring
    rw [h2] at this
    simp at this
    linarith
  refine ⟨hv, ⟨⟨zs, hzsI, hvzs⟩, ?_⟩, ?_, ?_⟩
  · rintro y ⟨ζ, hζ, rfl⟩
    have := hgap ζ hζ
    rw [← hv ζ hζ] at this
    have hpos : 0 ≤ ((1 + r) * ζ - 1) ^ 2 / (ζ * (1 - ζ)) := by
      apply div_nonneg (sq_nonneg _)
      exact mul_nonneg hζ.1.le (by linarith [hζ.2])
    linarith
  · intro ζ hζ
    constructor
    · intro h
      have := hgap ζ hζ
      rw [← hv ζ hζ, h, sub_self] at this
      have hden : ζ * (1 - ζ) ≠ 0 := mul_ne_zero hζ.1.ne' (by linarith [hζ.2])
      have h2 := (div_eq_zero_iff.mp this.symm).resolve_right hden
      have h3 : (1 + r) * ζ - 1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h2
      rw [hzs, eq_div_iff (by linarith)]
      linarith
    · rintro rfl; exact hvzs
  · intro w hw
    have h1r : 0 < (1 + r) ^ 2 := by positivity
    have hwpos : 0 < w := lt_of_lt_of_le h1r hw
    have e1r : (1 + r) ^ 2 = 1 + 2 * r + r ^ 2 := by ring
    set B := 1 + w - lam with hB
    set D := B ^ 2 - 4 * w with hD
    have hDfac : D = (w - (1 + r) ^ 2) * (w - (1 - r) ^ 2) := by
      rw [hD, hB, ← hr2]; ring
    have hD0 : 0 ≤ D := by
      rw [hDfac]
      have hmr : (1 - r) ^ 2 ≤ (1 + r) ^ 2 := by nlinarith only [hr0]
      exact mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr (hmr.trans hw))
    have hBpos : 0 < B := by rw [hB, ← hr2]; linarith only [hw, hr0, e1r]
    have hsD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD0
    have hsD0 : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
    have hsDB : Real.sqrt D < B := by
      rw [show B = Real.sqrt (B ^ 2) from (Real.sqrt_sq hBpos.le).symm]
      apply Real.sqrt_lt_sqrt hD0
      rw [hD]; linarith only [hwpos]
    set zm := (B - Real.sqrt D) / (2 * w) with hzm
    set zp := (B + Real.sqrt D) / (2 * w) with hzp
    have hzmdef : zetaInv lam w = zm := rfl
    have hzm0 : 0 < zm := div_pos (sub_pos.mpr hsDB) (by linarith only [hwpos])
    have hsum : zm + zp = B / w := by
      rw [hzm, hzp]; field_simp; ring
    have hpr : (B - Real.sqrt D) * (B + Real.sqrt D) = 4 * w := by
      rw [show (B - Real.sqrt D) * (B + Real.sqrt D) = B ^ 2 - Real.sqrt D ^ 2 by ring, hsD, hD]
      ring
    have hprod : zm * zp = 1 / w := by
      rw [hzm, hzp, div_mul_div_comm, hpr]
      field_simp
      ring
    have hfac : ∀ ζ : ℝ, w * ζ ^ 2 - B * ζ + 1 = w * (ζ - zm) * (ζ - zp) := by
      intro ζ
      rw [show w * (ζ - zm) * (ζ - zp) = w * ζ ^ 2 - w * (zm + zp) * ζ + w * (zm * zp) by ring,
        hsum, hprod]
      field_simp
    have hzmle : zm ≤ zs := by
      rw [hzm, hzs, div_le_div_iff₀ (by linarith only [hwpos]) (by linarith only [hr0])]
      have key : B * (1 + r) - 2 * w ≤ Real.sqrt D * (1 + r) := by
        by_cases hneg : B * (1 + r) - 2 * w ≤ 0
        · have hY : 0 ≤ Real.sqrt D * (1 + r) := mul_nonneg hsD0 (by linarith only [hr0])
          linarith only [hneg, hY]
        · push Not at hneg
          have hsq : (B * (1 + r) - 2 * w) ^ 2 ≤ (Real.sqrt D * (1 + r)) ^ 2 := by
            rw [mul_pow, hsD, hD, hB, ← hr2, ← sub_nonneg]
            have e : ((1 + w - r ^ 2) ^ 2 - 4 * w) * (1 + r) ^ 2 - ((1 + w - r ^ 2) * (1 + r) - 2 * w) ^ 2
                = 4 * (w * r * (w - (1 + r) ^ 2)) := by ring
            rw [e]
            exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hwpos.le hr0.le) (sub_nonneg.mpr hw))
          have hY : 0 ≤ Real.sqrt D * (1 + r) := mul_nonneg hsD0 (by linarith only [hr0])
          exact (pow_le_pow_iff_left₀ hneg.le hY two_ne_zero).mp hsq
      have e : (B - Real.sqrt D) * (1 + r) = B * (1 + r) - Real.sqrt D * (1 + r) := by ring
      linarith only [key, e]
    have hzmI : zm ∈ Set.Ioo (0 : ℝ) 1 := ⟨hzm0, lt_of_le_of_lt hzmle hzs1⟩
    have hroot : ∀ ζ ∈ Set.Ioo (0 : ℝ) 1, v lam ζ = w ↔ w * ζ ^ 2 - B * ζ + 1 = 0 := by
      intro ζ hζ
      rw [hv ζ hζ, ← sub_eq_zero, hq ζ hζ w, div_eq_zero_iff]
      have hden : ζ * (1 - ζ) ≠ 0 := mul_ne_zero hζ.1.ne' (by linarith [hζ.2])
      simp only [hden, or_false]
      rw [hB]
    rw [hzmdef]
    clear_value zm zp D B zs r
    refine ⟨⟨hzm0, hzmle⟩, ?_⟩
    rintro ζ ⟨h0, hle⟩
    have hζI : ζ ∈ Set.Ioo (0 : ℝ) 1 := ⟨h0, lt_of_le_of_lt hle hzs1⟩
    rw [hroot ζ hζI, hfac]
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · exact absurd h'' hwpos.ne'
        · exact sub_eq_zero.mp h''
      · -- ζ = zp ≥ zs ≥ ζ, so ζ = zs and then w = (1+r)^2, D = 0
        have hζp : ζ = zp := sub_eq_zero.mp h'
        have hqzs : w * zs ^ 2 - B * zs + 1 ≤ 0 := by
          have e := hq zs hzsI w
          rw [← hv zs hzsI, hvzs, ← hB] at e
          have hden : 0 < zs * (1 - zs) := mul_pos hzs0 (sub_pos.mpr hzs1)
          rw [eq_div_iff hden.ne'] at e
          rw [← e]
          exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw) hden.le
        have hzpzs : zp ≤ zs := by rw [← hζp]; exact hle
        have hqz : w * zs ^ 2 - B * zs + 1 = 0 := by
          apply le_antisymm hqzs
          rw [hfac]
          exact mul_nonneg (mul_nonneg hwpos.le (sub_nonneg.mpr hzmle)) (sub_nonneg.mpr hzpzs)
        have hvw : v lam zs = w := (hroot zs hzsI).mpr hqz
        rw [hvzs] at hvw
        have hD00 : D = 0 := by rw [hDfac, ← hvw]; ring
        have : Real.sqrt D = 0 := by rw [hD00, Real.sqrt_zero]
        rw [hζp, hzp, hzm, this, add_zero, sub_zero]
    · intro h; rw [h]; ring
