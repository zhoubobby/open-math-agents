import OMAStatements.S_mo_303349
import Mathlib

open OMA.S_mo_303349 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_303349.main := by
  let f : Cusp → ℂ := fun q => q.2.choose
  have hf : ∀ q : Cusp, param (f q) = q.val := fun q => q.2.choose_spec
  have hf1 : ∀ q : Cusp, (f q) ^ 2 = q.val.1 := fun q => by
    have := congrArg Prod.fst (hf q)
    simpa [param] using this
  have hf2 : ∀ q : Cusp, (f q) ^ 3 = q.val.2 := fun q => by
    have := congrArg Prod.snd (hf q)
    simpa [param] using this
  have hinj : ∀ z w : ℂ, param z = param w → z = w := by
    intro z w h
    simp only [param, Prod.mk.injEq] at h
    obtain ⟨h2, h3⟩ := h
    by_cases hz : z = 0
    · subst hz
      have : w ^ 2 = 0 := by rw [← h2]; ring
      exact (pow_eq_zero_iff (by norm_num)).mp this |>.symm
    · have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
      have : z * z ^ 2 = w * z ^ 2 := by
        calc z * z ^ 2 = z ^ 3 := by ring
          _ = w ^ 3 := h3
          _ = w * w ^ 2 := by ring
          _ = w * z ^ 2 := by rw [h2]
      exact mul_right_cancel₀ hz2 this
  have hfg : ∀ z : ℂ, ∀ q : Cusp, q.val = param z → f q = z := fun z q hq =>
    hinj _ _ ((hf q).trans hq)
  have hfx : ∀ q : Cusp, q.val.1 ≠ 0 → f q = q.val.2 / q.val.1 := by
    intro q hq
    rw [← hf1, ← hf2, eq_div_iff (by rw [hf1]; exact hq)]
    ring
  have horig : ∀ q : Cusp, q.val.1 = 0 → q = origin := by
    intro q hq
    have h0 : f q = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by rw [hf1, hq])
    apply Subtype.ext
    rw [← hf q, h0]
    simp [origin, param]
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro q
    by_cases hq : q.val.1 = 0
    · have hz : f q = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by rw [hf1, hq])
      rw [ContinuousAt, hz, tendsto_zero_iff_norm_tendsto_zero]
      have h1 : Tendsto (fun q' : Cusp => q'.val.1) (𝓝 q) (𝓝 0) := by
        rw [← hq]
        exact (continuous_fst.comp continuous_subtype_val).tendsto q
      have h2 : Tendsto (fun q' : Cusp => Real.sqrt ‖q'.val.1‖) (𝓝 q) (𝓝 0) := by
        have h1n := h1.norm
        rw [norm_zero] at h1n
        have := (Real.continuous_sqrt.tendsto 0).comp h1n
        rw [Real.sqrt_zero] at this
        exact this
      refine h2.congr (fun q' => ?_)
      rw [← hf1, norm_pow, Real.sqrt_sq (norm_nonneg _)]
    · have hcont : ContinuousAt (fun q' : Cusp => q'.val.2 / q'.val.1) q :=
        ((continuous_snd.comp continuous_subtype_val).continuousAt).div
          ((continuous_fst.comp continuous_subtype_val).continuousAt) hq
      refine hcont.congr ?_
      have hopen : IsOpen {q' : Cusp | q'.val.1 ≠ 0} :=
        (isOpen_ne_fun (continuous_fst.comp continuous_subtype_val) continuous_const)
      filter_upwards [hopen.mem_nhds hq] with q' hq'
      exact (hfx q' hq').symm
  · intro p hp
    have hp1 : p.val.1 ≠ 0 := fun h => hp (horig p h)
    refine ⟨{w | w.1 ≠ 0}, fun w => w.2 / w.1,
      isOpen_ne_fun continuous_fst continuous_const, hp1, ?_, fun q hq => (hfx q hq).symm⟩
    intro w hw
    have h1 : DifferentiableAt ℂ (fun w : ℂ × ℂ => w.2) w := differentiableAt_snd
    have h2 : DifferentiableAt ℂ (fun w : ℂ × ℂ => w.1) w := differentiableAt_fst
    have h3 := h1.mul (h2.inv hw)
    simp only [← div_eq_mul_inv] at h3
    exact h3.differentiableWithinAt
  · rintro ⟨U, F, hU, h0U, hF, hagree⟩
    have h0 : origin.val = ((0 : ℂ), (0 : ℂ)) := rfl
    have hd : DifferentiableAt ℂ F (0, 0) := hF.differentiableAt (hU.mem_nhds (h0 ▸ h0U))
    have hparam : HasDerivAt param ((((2 : ℕ) : ℂ) * (0 : ℂ) ^ (2 - 1)), (((3 : ℕ) : ℂ) * (0 : ℂ) ^ (3 - 1))) 0 :=
      (hasDerivAt_pow 2 (0 : ℂ)).prodMk (hasDerivAt_pow 3 (0 : ℂ))
    have hv : ((((2 : ℕ) : ℂ) * (0 : ℂ) ^ (2 - 1)), (((3 : ℕ) : ℂ) * (0 : ℂ) ^ (3 - 1))) = (0 : ℂ × ℂ) := by
      ext <;> simp
    rw [hv] at hparam
    have hcomp : HasDerivAt (fun z => F (param z)) 0 0 := by
      have h00 : param 0 = ((0 : ℂ), (0 : ℂ)) := by simp [param]
      rw [← h00] at hd
      have := hd.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hparam
      rw [map_zero] at this
      exact this
    have hev : (fun z => F (param z)) =ᶠ[𝓝 0] id := by
      have hcp : Continuous param := by
        unfold param
        fun_prop
      have hU' : param ⁻¹' U ∈ 𝓝 (0 : ℂ) := by
        apply hcp.continuousAt.preimage_mem_nhds
        have h00 : param 0 = origin.val := by simp [param, origin]
        rw [h00]
        exact hU.mem_nhds h0U
      filter_upwards [hU'] with z hz
      have := hagree ⟨param z, z, rfl⟩ hz
      rw [this]
      exact hfg z _ rfl
    have hid : HasDerivAt (fun z => F (param z)) 1 0 := (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq hev
    exact zero_ne_one (hcomp.unique hid)
