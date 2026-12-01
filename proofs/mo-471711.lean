import OMAStatements.S_mo_471711
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_471711.main := by
  intro K _ x₁ y₁ z₁ x₂ y₂ z₂ hx₁ hy₁ hx₂ hy₂ ha hb
  dsimp only
  set u := -((y₂⁻¹ * x₂ - y₁⁻¹ * x₁)⁻¹ * (y₂⁻¹ * z₂ - y₁⁻¹ * z₁)) with hudef
  set v := -((x₂⁻¹ * y₂ - x₁⁻¹ * y₁)⁻¹ * (x₂⁻¹ * z₂ - x₁⁻¹ * z₁)) with hvdef
  have hu : (y₂⁻¹ * x₂ - y₁⁻¹ * x₁) * u = -(y₂⁻¹ * z₂ - y₁⁻¹ * z₁) := by
    rw [hudef, mul_neg, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  set v' := -(y₁⁻¹ * x₁ * u + y₁⁻¹ * z₁) with hv'def
  clear_value u v v'
  have hk : y₁⁻¹ * x₁ * u + y₁⁻¹ * z₁ = y₂⁻¹ * x₂ * u + y₂⁻¹ * z₂ := by
    rw [sub_mul] at hu
    rw [← sub_eq_zero]
    have e : y₁⁻¹ * x₁ * u + y₁⁻¹ * z₁ - (y₂⁻¹ * x₂ * u + y₂⁻¹ * z₂) =
        -((y₂⁻¹ * x₂ * u - y₁⁻¹ * x₁ * u) + (y₂⁻¹ * z₂ - y₁⁻¹ * z₁)) := by
      simp only [mul_assoc]
      abel
    rw [e]
    simp only [mul_assoc] at hu ⊢
    rw [hu, neg_add_cancel, neg_zero]
  have e1 : x₁ * u + y₁ * v' + z₁ = 0 := by
    rw [hv'def]
    simp only [mul_neg, mul_add, ← mul_assoc, mul_inv_cancel₀ hy₁, one_mul]
    abel
  have e2 : x₂ * u + y₂ * v' + z₂ = 0 := by
    rw [hv'def, hk]
    simp only [mul_neg, mul_add, ← mul_assoc, mul_inv_cancel₀ hy₂, one_mul]
    abel
  have f1 : u + x₁⁻¹ * y₁ * v' + x₁⁻¹ * z₁ = 0 := by
    have := congrArg (x₁⁻¹ * ·) e1
    simp only [mul_add, mul_zero, ← mul_assoc, inv_mul_cancel₀ hx₁, one_mul] at this
    exact this
  have f2 : u + x₂⁻¹ * y₂ * v' + x₂⁻¹ * z₂ = 0 := by
    have := congrArg (x₂⁻¹ * ·) e2
    simp only [mul_add, mul_zero, ← mul_assoc, inv_mul_cancel₀ hx₂, one_mul] at this
    exact this
  have hv' : (x₂⁻¹ * y₂ - x₁⁻¹ * y₁) * v' = -(x₂⁻¹ * z₂ - x₁⁻¹ * z₁) := by
    rw [sub_mul, ← sub_eq_zero]
    have e : x₂⁻¹ * y₂ * v' - x₁⁻¹ * y₁ * v' - -(x₂⁻¹ * z₂ - x₁⁻¹ * z₁) =
        (u + x₂⁻¹ * y₂ * v' + x₂⁻¹ * z₂) - (u + x₁⁻¹ * y₁ * v' + x₁⁻¹ * z₁) := by
      abel
    rw [e, f1, f2, sub_zero]
  have hvv : v = v' := by
    have hc : (x₂⁻¹ * z₂ - x₁⁻¹ * z₁) = -((x₂⁻¹ * y₂ - x₁⁻¹ * y₁) * v') := by
      rw [hv', neg_neg]
    rw [hvdef, hc, mul_neg, neg_neg, ← mul_assoc, inv_mul_cancel₀ hb, one_mul]
  rw [hvv, mul_one, mul_one]
  exact ⟨e1, e2⟩
