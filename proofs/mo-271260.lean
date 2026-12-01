import OMAStatements.S_mo_271260
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_271260.main := by
  intro hall
  have tors : ∀ x x' : Equiv.Perm (Fin 3), ∃! g : Equiv.Perm (Fin 3), g • x = x' := fun x x' =>
    ⟨x' * x⁻¹, by simp [smul_eq_mul], fun g hg => by
      simp only [smul_eq_mul] at hg; rw [← hg]; group⟩
  have H := hall (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) tors tors
  obtain ⟨A, hA1, hA2⟩ := H
  letI := A
  let r := OMA.S_mo_271260.balancingStep (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3))
    (Equiv.Perm (Fin 3))
  let k : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let x : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let c : Equiv.Perm (Fin 3) := k⁻¹ * x * k * x⁻¹
  have hc : c ≠ 1 := by decide
  have step : ∀ g a b : Equiv.Perm (Fin 3), Quot.mk r (g * a, b) = Quot.mk r (a, g * b) :=
    fun g a b => Quot.sound ⟨g, a, b, rfl, rfl⟩
  have e1 : Quot.mk r (c, (1 : Equiv.Perm (Fin 3))) = Quot.mk r (1, 1) := by
    have s1 : Quot.mk r (c, (1 : Equiv.Perm (Fin 3))) = Quot.mk r (1, c) := by
      simpa using step c 1 1
    have s2 : Quot.mk r ((1 : Equiv.Perm (Fin 3)), (1 : Equiv.Perm (Fin 3))) =
        Quot.mk r (x, x⁻¹) := by
      simpa using (step x 1 x⁻¹).symm
    have s3 : Quot.mk r (x, x⁻¹) = Quot.mk r (k⁻¹ * x, k * x⁻¹) := by
      simpa using step k (k⁻¹ * x) x⁻¹
    have s4 : Quot.mk r (k⁻¹ * x, k * x⁻¹) = Quot.mk r (1, k⁻¹ * x * (k * x⁻¹)) := by
      simpa using step (k⁻¹ * x) 1 (k * x⁻¹)
    rw [s1, s2, s3, s4]
    simp only [c, mul_assoc]
  obtain ⟨g, -, huniq⟩ := hA2 (Quot.mk r (1, 1)) (Quot.mk r (1, 1))
  have h1 : (1 : Equiv.Perm (Fin 3)) • Quot.mk r ((1 : Equiv.Perm (Fin 3)), (1 : Equiv.Perm (Fin 3)))
      = Quot.mk r (1, 1) := one_smul _ _
  have h2 : c • Quot.mk r ((1 : Equiv.Perm (Fin 3)), (1 : Equiv.Perm (Fin 3))) = Quot.mk r (1, 1) := by
    rw [hA1]
    simpa using e1
  exact hc ((huniq c h2).trans (huniq 1 h1).symm)
