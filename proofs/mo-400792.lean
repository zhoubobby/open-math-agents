import OMAStatements.S_mo_400792
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_400792.main := by
  refine ⟨⟨PUnit.{u_1+1}, inferInstance, 1, ?_⟩, ?_⟩
  · intro N _ f _ hN
    have hsub : Set.range f ⊆ {1} := by
      rintro _ ⟨g, rfl⟩
      exact Set.mem_singleton_iff.mpr ((congrArg f (Subsingleton.elim g 1)).trans (map_one f))
    have : Subgroup.normalClosure (Set.range f) = ⊥ := by
      refine eq_bot_iff.mpr (Subgroup.normalClosure_le_normal fun x hx => ?_)
      simpa using hsub hx
    have hN1 : (⊤ : Subgroup N) = ⊥ := hN.symm.trans this
    have : Subsingleton N := by
      constructor
      intro a b
      have ha : a ∈ (⊥ : Subgroup N) := hN1 ▸ Subgroup.mem_top a
      have hb : b ∈ (⊥ : Subgroup N) := hN1 ▸ Subgroup.mem_top b
      rw [Subgroup.mem_bot] at ha hb
      rw [ha, hb]
    exact Cardinal.le_one_iff_subsingleton.mpr this
  · refine ⟨ULift.{u_1} (Multiplicative ℤ), inferInstance, ?_⟩
    intro κ
    let V := Multiplicative (κ.out →₀ ZMod 3)
    let φ : ULift.{u_1} (Multiplicative ℤ) →* MulAut V :=
      (zpowersHom (MulAut V) (MulEquiv.inv V)).comp MulEquiv.ulift.toMonoidHom
    refine ⟨V ⋊[φ] ULift.{u_1} (Multiplicative ℤ), inferInstance, SemidirectProduct.inr,
      SemidirectProduct.inr_injective, ?_, ?_⟩
    · set K := Subgroup.normalClosure (Set.range (SemidirectProduct.inr :
        ULift.{u_1} (Multiplicative ℤ) →* V ⋊[φ] ULift.{u_1} (Multiplicative ℤ)))
      have hr : ∀ g, SemidirectProduct.inr g ∈ K := fun g =>
        Subgroup.subset_normalClosure ⟨g, rfl⟩
      let t : ULift.{u_1} (Multiplicative ℤ) := ⟨Multiplicative.ofAdd 1⟩
      have hφt : ∀ v : V, φ t v = v⁻¹ := by
        intro v
        show ((zpowersHom (MulAut V) (MulEquiv.inv V)) (Multiplicative.ofAdd 1)) v = v⁻¹
        simp
      have hl : ∀ v : V, SemidirectProduct.inl v ∈ K := by
        intro v
        have h1 : SemidirectProduct.inl v * SemidirectProduct.inr t *
            (SemidirectProduct.inl v)⁻¹ ∈ K := Subgroup.normalClosure_normal.conj_mem _ (hr t) _
        have h2 : (SemidirectProduct.inl (v * v) : V ⋊[φ] ULift.{u_1} (Multiplicative ℤ)) =
            SemidirectProduct.inl v * SemidirectProduct.inr t *
            (SemidirectProduct.inl v)⁻¹ * (SemidirectProduct.inr t)⁻¹ := by
          rw [show (SemidirectProduct.inl v : V ⋊[φ] ULift.{u_1} (Multiplicative ℤ)) * SemidirectProduct.inr t *
              (SemidirectProduct.inl v)⁻¹ * (SemidirectProduct.inr t)⁻¹ =
              SemidirectProduct.inl v * (SemidirectProduct.inr t * SemidirectProduct.inl v⁻¹ *
              SemidirectProduct.inr t⁻¹) by simp only [map_inv, mul_assoc],
            ← SemidirectProduct.inl_aut, hφt, inv_inv, map_mul]
        have h3 : SemidirectProduct.inl (v * v) ∈ K := by
          rw [h2]; exact K.mul_mem h1 (K.inv_mem (hr t))
        have hw : ∀ w : κ.out →₀ ZMod 3, w = w + w + (w + w) := by
          intro w
          ext i
          simp only [Finsupp.add_apply]
          generalize w i = z
          fin_cases z <;> rfl
        have hv : v = (v * v) * (v * v) := hw v
        rw [hv, map_mul]
        exact K.mul_mem h3 h3
      rw [eq_top_iff]
      intro x _
      rw [← SemidirectProduct.inl_left_mul_inr_right x]
      exact K.mul_mem (hl _) (hr _)
    · have h1 : Cardinal.mk κ.out ≤ Cardinal.mk V := by
        refine Cardinal.mk_le_of_injective (f := fun i => Multiplicative.ofAdd
          (Finsupp.single i (1 : ZMod 3))) ?_
        intro i j h
        exact Finsupp.single_left_injective (by decide) (Multiplicative.ofAdd.injective h)
      have h2 : Cardinal.mk V ≤ Cardinal.mk (V ⋊[φ] ULift.{u_1} (Multiplicative ℤ)) :=
        Cardinal.mk_le_of_injective SemidirectProduct.inl_injective
      rw [Cardinal.mk_out] at h1
      exact h1.trans h2
