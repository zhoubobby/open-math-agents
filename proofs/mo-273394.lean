import OMAStatements.S_mo_273394
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_273394.main := by
  intro φ hφ β hβ hg
  set γ := gaussianReal 0 1 with hγ
  set g : ℝ → ℝ := fun x => x * φ (β * x) with hgdef
  have hneg : γ.map (fun x => -x) = γ := by
    rw [hγ, gaussianReal_map_neg, neg_zero]
  have hgmap : Integrable g (γ.map (fun x => -x)) := by rw [hneg]; exact hg
  have hgn : Integrable (fun x => g (-x)) γ :=
    hgmap.comp_aemeasurable measurable_neg.aemeasurable
  have hint_eq : ∫ x, g (-x) ∂γ = ∫ x, g x ∂γ := by
    have := integral_map (μ := γ) (f := g) measurable_neg.aemeasurable
      (by rw [hneg]; exact hg.aestronglyMeasurable)
    rw [hneg] at this
    exact this.symm
  set k : ℝ → ℝ := fun x => g x + g (-x) with hk
  have hkint : Integrable k γ := hg.add hgn
  have hkpos : ∀ x, x ≠ 0 → 0 < k x := by
    intro x hx
    simp only [hk, hgdef]
    rcases lt_or_gt_of_ne hx with h | h
    · have := hφ (-x) (by linarith)
      have e1 : β * -x = -(β * x) := by ring
      have e2 : β * x = -(β * -x) := by ring
      have h' := hφ (β * -x) (by nlinarith)
      rw [show -(β * -x) = β * x by ring] at h'
      rw [show β * -x = -(β * x) by ring] at h' ⊢
      nlinarith
    · have h' := hφ (β * x) (by positivity)
      rw [show β * -x = -(β * x) by ring]
      nlinarith
  have hknn : 0 ≤ k := by
    intro x
    by_cases hx : x = 0
    · simp [hk, hgdef, hx]
    · exact (hkpos x hx).le
  have hkpos_int : 0 < ∫ x, k x ∂γ := by
    rw [integral_pos_iff_support_of_nonneg hknn hkint]
    have hsub : ({0}ᶜ : Set ℝ) ⊆ Function.support k := by
      intro x hx
      exact (hkpos x hx).ne'
    have h0 : γ {0} = 0 :=
      (gaussianReal_absolutelyContinuous 0 one_ne_zero) (Real.volume_singleton)
    have h1 : γ ({0}ᶜ) = 1 := by
      rw [measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), h0, measure_univ,
        tsub_zero]
    calc (0 : ENNReal) < 1 := one_pos
      _ = γ ({0}ᶜ) := h1.symm
      _ ≤ γ (Function.support k) := measure_mono hsub
  have hsplit : ∫ x, k x ∂γ = ∫ x, g x ∂γ + ∫ x, g (-x) ∂γ := integral_add hg hgn
  rw [hsplit, hint_eq] at hkpos_int
  show 0 < ∫ x, g x ∂γ
  linarith
