import OMAStatements.S_mo_302846
import Mathlib

open MeasureTheory OMA.S_mo_302846 in
theorem OMA.solution : type_of% @OMA.S_mo_302846.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v h
    unfold functional
    rw [integral_congr_ae (show (fun x => |u x|) =ᵐ[volume] fun x => |v x| from h.fun_comp abs)]
  · intro u z
    unfold functional
    rw [integral_sub_right_eq_self (fun x => |u x|) z]
  · rintro ⟨f, hf, hrep⟩
    let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
    let u : ℝ → ℝ := fun x => φ x
    let v : ℝ → ℝ := fun x => φ (x - 10)
    let w : ℝ → ℝ := fun x => u x + v x
    have hu_s : ContDiff ℝ (↑(⊤ : ℕ∞)) u := φ.contDiff
    have hv_s : ContDiff ℝ (↑(⊤ : ℕ∞)) v := φ.contDiff.comp (contDiff_id.sub contDiff_const)
    have hw_s : ContDiff ℝ (↑(⊤ : ℕ∞)) w := hu_s.add hv_s
    have hu_c : HasCompactSupport u := φ.hasCompactSupport
    have hv_c : HasCompactSupport v := hu_c.comp_homeomorph (Homeomorph.subRight 10)
    have hw_c : HasCompactSupport w := hu_c.add hv_c
    have hu_d : Differentiable ℝ u := hu_s.differentiable (by simp)
    have hv_d : Differentiable ℝ v := hv_s.differentiable (by simp)
    -- f (0, 0) = 0
    have h00 : f (0, 0) = 0 := by
      have := hrep (fun _ => 0) contDiff_const HasCompactSupport.zero
      simp only [functional, abs_zero, integral_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, ENNReal.ofReal_zero, deriv_const', lintegral_const,
        Real.volume_univ] at this
      rcases (mul_eq_zero.mp this.symm) with h | h
      · exact h
      · exact absurd h ENNReal.top_ne_zero
    -- tsupports
    have htu : tsupport u = Metric.closedBall 0 2 := φ.tsupport_eq
    have htv : tsupport v ⊆ Metric.closedBall 10 2 := by
      refine closure_minimal ?_ Metric.isClosed_closedBall
      intro x hx
      have : x - 10 ∈ Function.support (fun y => φ y) := hx
      rw [φ.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at this
      rw [Metric.mem_closedBall, Real.dist_eq]
      show |x - 10| ≤ 2
      exact this.le
    have hsplit : ∀ x, x ∉ tsupport u ∨ x ∉ tsupport v := by
      intro x
      by_contra hc
      push Not at hc
      obtain ⟨h1, h2⟩ := hc
      rw [htu, Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1
      have h2' := htv h2
      rw [Metric.mem_closedBall, Real.dist_eq] at h2'
      have := abs_le.mp h1
      have := abs_le.mp h2'
      linarith
    have hpt : ∀ x, f (w x, deriv w x) = f (u x, deriv u x) + f (v x, deriv v x) := by
      intro x
      have hdw : deriv w x = deriv u x + deriv v x := deriv_add (hu_d x) (hv_d x)
      rw [hdw]
      show f (u x + v x, deriv u x + deriv v x) = _
      rcases hsplit x with h | h
      · rw [image_eq_zero_of_notMem_tsupport h, deriv_of_notMem_tsupport h, h00]
        simp only [zero_add]
      · rw [image_eq_zero_of_notMem_tsupport h, deriv_of_notMem_tsupport h, h00]
        simp only [add_zero]
    have hmeas : Measurable fun x => f (u x, deriv u x) :=
      hf.comp (hu_s.continuous.measurable.prodMk (measurable_deriv u))
    have hdv : ∀ x, deriv v x = deriv u (x - 10) := fun x => deriv_comp_sub_const (f := u) 10 x
    have hI : ∫⁻ x, f (w x, deriv w x) = 2 * ∫⁻ x, f (u x, deriv u x) := by
      simp_rw [hpt]
      rw [lintegral_add_left hmeas]
      have : ∫⁻ x, f (v x, deriv v x) = ∫⁻ x, f (u x, deriv u x) := by
        simp_rw [hdv]
        exact lintegral_sub_right_eq_self (fun x => f (u x, deriv u x)) 10
      rw [this, two_mul]
    have hFu := hrep u hu_s hu_c
    have hFw := hrep w hw_s hw_c
    rw [hI, ← hFu] at hFw
    -- compute integrals
    have hui : Integrable u := φ.integrable
    have hvi : Integrable v := hui.comp_sub_right 10
    have ha : 0 < ∫ x, u x := φ.integral_pos
    have hau : ∫ x, |u x| = ∫ x, u x := by
      congr 1; funext x; exact abs_of_nonneg (φ.nonneg' x)
    have haw : ∫ x, |w x| = 2 * ∫ x, u x := by
      have : (fun x => |w x|) = fun x => u x + v x := by
        funext x; exact abs_of_nonneg (add_nonneg (φ.nonneg' x) (φ.nonneg' _))
      rw [this, integral_add hui hvi]
      have : ∫ x, v x = ∫ x, u x := integral_sub_right_eq_self (fun x => u x) 10
      rw [this]; ring
    unfold functional at hFw
    rw [hau, haw] at hFw
    set a := ∫ x, u x
    have e2 : (2 : ENNReal) * ENNReal.ofReal (a ^ 2) = ENNReal.ofReal (2 * a ^ 2) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    rw [e2, ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at hFw
    nlinarith
