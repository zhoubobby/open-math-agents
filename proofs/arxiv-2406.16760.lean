import OMAStatements.S_arxiv_2406_16760
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_16760.main := by
  intro V W _ _ _ _ _ _ U hdim hinj
  by_contra hlt
  push Not at hlt
  have hU : 1 < Module.finrank ℂ U := by omega
  have : Nontrivial U := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega : 0 < Module.finrank ℂ U)
  obtain ⟨x, hx⟩ := exists_ne (0 : U)
  obtain ⟨y, hxy⟩ := exists_linearIndependent_pair_of_one_lt_finrank hU hx
  have hx' : (x : V →ₗ[ℂ] W) ≠ 0 := fun h => hx (Subtype.ext h)
  have hxinj : Function.Injective (x : V →ₗ[ℂ] W) := hinj _ x.2 hx'
  haveI : Nontrivial V := by
    by_contra hV
    rw [not_nontrivial_iff_subsingleton] at hV
    apply hx'
    ext v
    rw [Subsingleton.elim v 0, map_zero, LinearMap.zero_apply]
  let e : V ≃ₗ[ℂ] W := LinearMap.linearEquivOfInjective (x : V →ₗ[ℂ] W) hxinj hdim
  let T : Module.End ℂ V := e.symm.toLinearMap ∘ₗ (y : V →ₗ[ℂ] W)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have hTv : T v = c • v := hv.apply_eq_smul
  have hyv : (y : V →ₗ[ℂ] W) v = c • (x : V →ₗ[ℂ] W) v := by
    have := congrArg e hTv
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      map_smul] at this
    rw [this]
    rfl
  set z : U := y - c • x with hz
  have hz0 : z ≠ 0 := by
    intro h0
    have := (LinearIndependent.pair_iff.mp hxy) (-c) 1 (by
      rw [hz, sub_eq_zero] at h0
      rw [h0]; simp)
    exact one_ne_zero this.2
  have hzinj := hinj (z : V →ₗ[ℂ] W) z.2 (fun h => hz0 (Subtype.ext h))
  have hzv : (z : V →ₗ[ℂ] W) v = 0 := by
    rw [hz]
    simp only [Submodule.coe_sub, Submodule.coe_smul, LinearMap.sub_apply, LinearMap.smul_apply]
    rw [hyv, sub_self]
  exact hv.2 (hzinj (hzv.trans (map_zero _).symm))
