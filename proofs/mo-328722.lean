import OMAStatements.S_mo_328722
import Mathlib

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_328722.main := by
  intro a b lam p hab _
  set μ := volume.restrict (Ioo a b) with hμ
  set E := Real.exp (-a) - Real.exp (-b) with hE
  have hEpos : 0 < E := by
    rw [hE, sub_pos]; exact Real.exp_lt_exp.mpr (by linarith)
  have hexpint : ∫ y in Ioo a b, Real.exp (-y) = E := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_comp_neg (fun y => Real.exp y), integral_exp]
  have hint_exp : IntegrableOn (fun y => Real.exp (-y)) (Ioo a b) :=
    ((Real.continuous_exp.comp continuous_neg).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hcomp : ∀ c : ℝ, ∫ y in Ioo a b, Real.exp (-y) * (1 + c * Real.exp y) = E + c * (b - a) := by
    intro c
    have e : (fun y => Real.exp (-y) * (1 + c * Real.exp y)) = fun y => Real.exp (-y) + c := by
      funext y
      rw [mul_add, mul_one, ← mul_assoc, mul_comm (Real.exp (-y)) c, mul_assoc, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero, mul_one]
    rw [e, integral_add hint_exp (integrableOn_const (by simp)), hexpint, setIntegral_const,
      Real.volume_real_Ioo_of_le hab.le, smul_eq_mul]
    ring
  have hsplit : ∀ (f : ℝ → ℝ) (x : ℝ), ∫ y in Ioo a b, Real.exp (x - y) * f y =
      Real.exp x * ∫ y in Ioo a b, Real.exp (-y) * f y := by
    intro f x
    rw [← integral_const_mul]
    congr 1
    funext y
    rw [Real.exp_sub, Real.exp_neg]
    ring
  constructor
  · rintro ⟨f, -, hf⟩ hlam
    set K := ∫ y in Ioo a b, Real.exp (-y) * f y with hK
    have hfae : ∀ᵐ y ∂μ, Real.exp (-y) * f y = Real.exp (-y) * (1 + lam * K * Real.exp y) := by
      filter_upwards [hf] with y hy
      rw [hsplit] at hy
      congr 1
      linear_combination hy
    have := integral_congr_ae hfae
    rw [← hK, hcomp] at this
    rw [hlam] at this
    have hba : b - a ≠ 0 := by linarith
    field_simp at this
    linarith
  · intro hlam
    have hne : 1 - lam * (b - a) ≠ 0 := by
      intro h
      apply hlam
      rw [eq_div_iff (by linarith : b - a ≠ 0)]
      linarith
    set K := E / (1 - lam * (b - a)) with hK
    refine ⟨fun x => 1 + lam * K * Real.exp x, ?_, ?_⟩
    · have hc : Continuous fun x => 1 + lam * K * Real.exp x := by fun_prop
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
        hc.continuousOn
      refine MemLp.of_bound hc.aestronglyMeasurable C ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact Filter.Eventually.of_forall fun x hx => hC x (Ioo_subset_Icc_self hx)
    · refine Filter.Eventually.of_forall fun x => ?_
      rw [hsplit, hcomp]
      have : K * (1 - lam * (b - a)) = E := by rw [hK]; field_simp
      linear_combination (lam * Real.exp x) * this
