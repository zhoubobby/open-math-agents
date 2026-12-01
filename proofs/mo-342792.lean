import OMAStatements.S_mo_342792
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_342792.main := by
  refine ⟨?_, ?_⟩
  · intro G H _ _ f K
    refine ⟨le_rfl, ?_⟩
    intro Y _ u hu
    have hwd : ∀ a b : H, a⁻¹ * b ∈ K.map f →
        a • u (QuotientGroup.mk 1) = b • u (QuotientGroup.mk 1) := by
      intro a b hab
      obtain ⟨k, hk, hkab⟩ := Subgroup.mem_map.mp hab
      have hb : b = a * f k := by rw [hkab]; group
      have h1 : (QuotientGroup.mk k : G ⧸ K) = QuotientGroup.mk 1 := by
        rw [QuotientGroup.eq]; simpa using hk
      rw [hb, mul_smul, ← hu, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, h1]
    let v : H ⧸ K.map f → Y := fun q => Quotient.liftOn' q
      (fun h => h • u (QuotientGroup.mk 1))
      (fun a b hab => hwd a b (QuotientGroup.leftRel_apply.mp hab))
    have hv : ∀ h : H, v (QuotientGroup.mk h) = h • u (QuotientGroup.mk 1) := fun h => rfl
    refine ⟨v, ⟨?_, ?_⟩, ?_⟩
    · intro h x
      induction x using QuotientGroup.induction_on with
      | H z => rw [MulAction.Quotient.smul_mk, hv, hv, smul_eq_mul, mul_smul]
    · intro a
      rw [hv, ← hu, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    · rintro w ⟨hw1, hw2⟩
      funext x
      induction x using QuotientGroup.induction_on with
      | H z =>
        have : (QuotientGroup.mk z : H ⧸ K.map f) = z • QuotientGroup.mk 1 := by
          rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
        rw [hv, this, hw1]
        congr 1
        simpa using hw2 1
  · intro n k _ _
    have hmap : (OMA.S_mo_342792.period n).map (OMA.S_mo_342792.circleMap k)
        = OMA.S_mo_342792.period (k * n) := by
      unfold OMA.S_mo_342792.period OMA.S_mo_342792.circleMap
      rw [MonoidHom.map_zpowers]
      congr 1
      simp only [zpowersHom_apply]
      apply Multiplicative.toAdd.injective
      simp only [toAdd_pow, toAdd_zpow, toAdd_ofAdd, nsmul_eq_mul, smul_eq_mul, zsmul_eq_mul]
      push_cast
      ring
    rw [← hmap]
    generalize OMA.S_mo_342792.period n = K
    generalize OMA.S_mo_342792.circleMap k = f
    refine ⟨le_rfl, ?_⟩
    intro Y _ u hu
    have hwd : ∀ a b : Multiplicative ℤ, a⁻¹ * b ∈ K.map f →
        a • u (QuotientGroup.mk 1) = b • u (QuotientGroup.mk 1) := by
      intro a b hab
      obtain ⟨k', hk, hkab⟩ := Subgroup.mem_map.mp hab
      have hb : b = a * f k' := by rw [hkab]; group
      have h1 : (QuotientGroup.mk k' : Multiplicative ℤ ⧸ K) = QuotientGroup.mk 1 := by
        rw [QuotientGroup.eq]; simpa using hk
      rw [hb, mul_smul, ← hu, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, h1]
    let v : Multiplicative ℤ ⧸ K.map f → Y := fun q => Quotient.liftOn' q
      (fun h => h • u (QuotientGroup.mk 1))
      (fun a b hab => hwd a b (QuotientGroup.leftRel_apply.mp hab))
    have hv : ∀ h : Multiplicative ℤ, v (QuotientGroup.mk h) = h • u (QuotientGroup.mk 1) := fun h => rfl
    refine ⟨v, ⟨?_, ?_⟩, ?_⟩
    · intro h x
      induction x using QuotientGroup.induction_on with
      | H z => rw [MulAction.Quotient.smul_mk, hv, hv, smul_eq_mul, mul_smul]
    · intro a
      rw [hv, ← hu, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    · rintro w ⟨hw1, hw2⟩
      funext x
      induction x using QuotientGroup.induction_on with
      | H z =>
        have : (QuotientGroup.mk z : Multiplicative ℤ ⧸ K.map f) = z • QuotientGroup.mk 1 := by
          rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
        rw [hv, this, hw1]
        congr 1
        simpa using hw2 1
