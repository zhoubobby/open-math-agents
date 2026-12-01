import OMAStatements.S_mo_29691
import Mathlib

open OMA.S_mo_29691 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_29691.main := by
  have hprod : ∀ A : Set ℝ, A ⊆ Set.Icc (0 : ℝ) 1 →
      hatA A = A ×ˢ (Set.Icc (0 : ℝ) 1 \ A) := by
    intro A hA
    ext x
    simp only [hatA, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_sdiff]
    constructor
    · rintro ⟨_, h2, h3, h4⟩; exact ⟨h3, h2, h4⟩
    · rintro ⟨h3, h2, h4⟩; exact ⟨hA h3, h2, h3, h4⟩
  have hval : ∀ A : Set ℝ, MeasurableSet A → A ⊆ Set.Icc (0 : ℝ) 1 →
      volume (hatA A) = volume A * (1 - volume A) := by
    intro A hAm hA
    rw [hprod A hA, Measure.volume_eq_prod, Measure.prod_prod,
      measure_sdiff hA hAm.nullMeasurableSet (ne_top_of_le_ne_top (by simp : volume (Set.Icc (0:ℝ) 1) ≠ ⊤) (measure_mono hA)), Real.volume_Icc]
    simp
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      ENNReal.ofReal x * (1 - ENNReal.ofReal x) ≤ 1 / 4 := by
    intro x hx0 hx1
    have e : (1 : ENNReal) - ENNReal.ofReal x = ENNReal.ofReal (1 - x) := by
      rw [ENNReal.ofReal_sub _ hx0]; simp
    rw [e, ← ENNReal.ofReal_mul hx0]
    have h4 : (1 / 4 : ENNReal) = ENNReal.ofReal (1 / 4) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    rw [h4]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [sq_nonneg (x - 1 / 2)]
  apply le_antisymm
  · apply iSup_le; intro A; apply iSup_le; intro hAm; apply iSup_le; intro hA
    rw [hval A hAm hA]
    have hle : volume A ≤ 1 := by
      calc volume A ≤ volume (Set.Icc (0 : ℝ) 1) := measure_mono hA
        _ = 1 := by simp
    have hne : volume A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
    rw [← ENNReal.ofReal_toReal hne]
    exact key _ ENNReal.toReal_nonneg (by
      have := ENNReal.toReal_mono ENNReal.one_ne_top hle; simpa using this)
  · have hA : Set.Icc (0 : ℝ) (1 / 2) ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.Icc_subset_Icc le_rfl (by norm_num)
    have := hval (Set.Icc (0 : ℝ) (1 / 2)) measurableSet_Icc hA
    rw [Real.volume_Icc] at this
    refine le_trans ?_ (le_iSup₂_of_le (f := fun A (_ : MeasurableSet A) =>
      ⨆ (_ : A ⊆ Set.Icc (0 : ℝ) 1), volume (hatA A)) (Set.Icc (0 : ℝ) (1 / 2))
      measurableSet_Icc (le_iSup_of_le hA le_rfl))
    rw [this]
    rw [show (1 / 2 : ℝ) - 0 = 1 / 2 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
    simp only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [one_div, one_div, ENNReal.one_sub_inv_two,
      ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
