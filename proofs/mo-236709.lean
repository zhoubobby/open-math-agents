import OMAStatements.S_mo_236709
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_236709.main := by
  intro T E _ _ _ A P ev t₀ v₀ hP hA hv1 hfix
  have hcont : ContinuousAt (fun t => P t v₀) t₀ := hP.clm_apply continuousAt_const
  have hn : ContinuousAt (fun t => ‖P t v₀‖) t₀ := hcont.norm
  have h0 : ‖P t₀ v₀‖ ≠ 0 := by rw [hfix, hv1]; norm_num
  refine ⟨fun t => ‖P t v₀‖⁻¹ • P t v₀, (hn.inv₀ h0).smul hcont, ?_, ?_⟩
  · simp only [hfix, hv1, inv_one, one_smul]
  · have hpos : ∀ᶠ t in 𝓝 t₀, 0 < ‖P t v₀‖ := by
      apply hn.eventually (lt_mem_nhds _)
      show 0 < ‖P t₀ v₀‖; rw [hfix, hv1]; norm_num
    filter_upwards [hpos] with t ht
    refine ⟨?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ht.ne']
    · rw [map_smul, hA t v₀, smul_comm]
