import OMAStatements.S_mo_497345
import Mathlib

open MeasureTheory Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497345.main) := by
  intro h
  let w : ℝ → ℝ := fun x => 4 * x - 1
  let ξ : ℝ → ℝ := fun x => 2 * x ^ 2 - x
  have hwc : Continuous w := by fun_prop
  have hξc : Continuous ξ := by fun_prop
  have memLp_of_cont : ∀ f : ℝ → ℝ, Continuous f →
      MemLp f 2 (volume.restrict (Ioo (0:ℝ) 1)) := by
    intro f hf
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
      hf.continuousOn
    refine MemLp.of_bound hf.aestronglyMeasurable C ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall fun x hx => hC x (Ioo_subset_Icc_self hx)
  have hdξ : ∀ x, deriv ξ x = w x := by
    intro x
    have : HasDerivAt ξ (4 * x - 1) x := by
      show HasDerivAt (fun x : ℝ => 2 * x ^ 2 - x) (4 * x - 1) x
      have h2 := (((hasDerivAt_id x).pow 2).const_mul (2 : ℝ)).sub (hasDerivAt_id x)
      have e : (2 : ℝ) * (((2 : ℕ) : ℝ) * id x ^ (2 - 1) * 1) - 1 = 4 * x - 1 := by
        simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]; ring
      rw [e] at h2
      exact h2
    rw [this.deriv]
  have hξac : AbsolutelyContinuousOnInterval ξ 0 1 :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have key := h w ξ (memLp_of_cont w hwc) (memLp_of_cont ξ hξc) (by
    intro φ hφ _ hφ0
    rw [AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hξac hφ]
    simp_rw [hdξ]
    have : φ 1 * 1 ≥ 0 := by have := hφ0 1 ⟨by norm_num, le_rfl⟩; linarith
    simp only [ξ]
    norm_num
    linarith)
  rw [ae_restrict_iff' measurableSet_Ioo, Filter.Eventually, mem_ae_iff] at key
  have hsub : Ioo (0:ℝ) (1 / 4) ⊆ {x | x ∈ Ioo (0:ℝ) 1 → 0 ≤ w x}ᶜ := by
    intro x hx hP
    have := hP ⟨hx.1, by linarith [hx.2]⟩
    simp only [w] at this
    linarith [hx.2]
  have := measure_mono_null hsub key
  rw [Real.volume_Ioo] at this
  norm_num at this
