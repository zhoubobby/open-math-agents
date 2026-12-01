import OMAStatements.S_mo_80134
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_80134.main := by
  intro G _ ⟨a, b, c, hab, hac, hbc⟩
  classical
  by_cases hcomm : ∀ x y : G, x * y = y * x
  · by_cases hexp : ∀ x : G, x * x = 1
    · -- elementary abelian 2-group: swap two basis vectors over ZMod 2
      let cg : CommGroup G := { ‹Group G› with mul_comm := hcomm }
      let _ : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule (n := 2) (fun x => by
        rw [two_nsmul]; exact hexp (Additive.toMul x))
      let B := Module.Basis.ofVectorSpace (ZMod 2) (Additive G)
      have htwo : ∃ i j : Module.Basis.ofVectorSpaceIndex (ZMod 2) (Additive G), i ≠ j := by
        by_contra hsub
        push Not at hsub
        have hval : ∀ v : Additive G, v = 0 ∨ ∃ i, v = B i := by
          intro v
          rcases isEmpty_or_nonempty (Module.Basis.ofVectorSpaceIndex (ZMod 2) (Additive G)) with he | ⟨⟨i0⟩⟩
          · left
            have := B.linearCombination_repr v
            rw [← this]
            simp [Finsupp.linearCombination_apply, Subsingleton.elim (B.repr v) 0]
          · have hv := B.linearCombination_repr v
            have hsupp : ∀ i, i = i0 := fun i => hsub i i0
            have : Subsingleton (Module.Basis.ofVectorSpaceIndex (ZMod 2) (Additive G)) := ⟨hsub⟩
            let _ : Fintype (Module.Basis.ofVectorSpaceIndex (ZMod 2) (Additive G)) :=
              Fintype.ofSubsingleton i0
            have : v = (B.repr v i0) • B i0 := by
              apply B.repr.injective
              ext i
              rw [hsupp i]
              simp
            have hc : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
            rcases hc (B.repr v i0) with h | h
            · left; rw [this, h, zero_smul]
            · right; exact ⟨i0, by rw [this, h, one_smul]⟩
        have hcard : ∀ u v w : Additive G, u ≠ v → u ≠ w → v ≠ w → False := by
          intro u v w huv huw hvw
          rcases hval u with hu | ⟨i, hu⟩ <;> rcases hval v with hv | ⟨j, hv⟩ <;>
            rcases hval w with hw | ⟨k, hw⟩
          all_goals first
            | exact huv (hu.trans hv.symm)
            | exact huw (hu.trans hw.symm)
            | exact hvw (hv.trans hw.symm)
            | (rw [hsub i j] at hu; exact huv (hu.trans hv.symm))
            | (rw [hsub i k] at hu; exact huw (hu.trans hw.symm))
            | (rw [hsub j k] at hv; exact hvw (hv.trans hw.symm))
        exact hcard (Additive.ofMul a) (Additive.ofMul b) (Additive.ofMul c)
          (fun h => hab (Additive.ofMul.injective h)) (fun h => hac (Additive.ofMul.injective h))
          (fun h => hbc (Additive.ofMul.injective h))
      obtain ⟨i, j, hij⟩ := htwo
      let φL := B.equiv B (Equiv.swap i j)
      let φ : G ≃* G :=
        { toFun := fun g => Additive.toMul (φL (Additive.ofMul g))
          invFun := fun g => Additive.toMul (φL.symm (Additive.ofMul g))
          left_inv := fun g => by simp
          right_inv := fun g => by simp
          map_mul' := fun g h => by
            show Additive.toMul (φL (Additive.ofMul g + Additive.ofMul h)) = _
            rw [map_add]; rfl }
      refine ⟨φ, fun h => ?_⟩
      have := congrArg (fun f : G ≃* G => f (Additive.toMul (B i))) h
      simp only [φ, MulEquiv.coe_mk, Equiv.coe_fn_mk, ofMul_toMul, MulEquiv.refl_apply] at this
      rw [Module.Basis.equiv_apply, Equiv.swap_apply_left] at this
      exact hij (B.injective (Additive.toMul.injective this)).symm
    · push Not at hexp
      obtain ⟨x, hx⟩ := hexp
      let φ : G ≃* G :=
        { toFun := fun g => g⁻¹
          invFun := fun g => g⁻¹
          left_inv := fun g => inv_inv g
          right_inv := fun g => inv_inv g
          map_mul' := fun g h => by rw [mul_inv_rev, hcomm] }
      refine ⟨φ, fun h => hx ?_⟩
      have := congrArg (fun f : G ≃* G => f x) h
      simp only [φ, MulEquiv.coe_mk, Equiv.coe_fn_mk, MulEquiv.refl_apply] at this
      calc x * x = x * x⁻¹ := by rw [this]
        _ = 1 := mul_inv_cancel x
  · push Not at hcomm
    obtain ⟨g, h, hgh⟩ := hcomm
    refine ⟨MulAut.conj g, fun he => hgh ?_⟩
    have := congrArg (fun f : G ≃* G => f h) he
    simp only [MulAut.conj_apply, MulEquiv.refl_apply] at this
    calc g * h = g * h * g⁻¹ * g := by group
      _ = h * g := by rw [this]
