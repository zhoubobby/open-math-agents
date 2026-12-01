import OMAStatements.S_mo_89325
import Mathlib

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_89325.main := by
  intro b h
  have hnorm : ∀ x : ℝ, 0 < x → ‖OMA.S_mo_89325.integrand 0 b x‖ = x⁻¹ * Real.exp (-x ^ 2 / 2) := by
    intro x hx
    unfold OMA.S_mo_89325.integrand
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have hs : Real.sqrt (x ^ 2 + 0 ^ 2) = x := by
      rw [show x ^ 2 + 0 ^ 2 = x ^ 2 by ring, Real.sqrt_sq hx.le]
    rw [hs, abs_of_pos (inv_pos.mpr hx)]
    congr 2
    simp [sq]
  have hn : IntegrableOn (fun x : ℝ => ‖OMA.S_mo_89325.integrand 0 b x‖) (Ioo 0 1) :=
    h.norm.integrableOn
  have hbound : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioo 0 1) := by
    refine Integrable.mono' (hn.const_mul (Real.exp (1 / 2)))
      ((measurable_id.pow_const _).aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo (fun x hx => ?_)
    obtain ⟨hx0, hx1⟩ := hx
    rw [hnorm x hx0, Real.rpow_neg_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx0)]
    have he : 1 ≤ Real.exp (1 / 2) * Real.exp (-x ^ 2 / 2) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      nlinarith
    have hxi : 0 < x⁻¹ := inv_pos.mpr hx0
    nlinarith
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff one_pos] at hbound
  norm_num at hbound
