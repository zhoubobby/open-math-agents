import OMAStatements.S_mo_402419
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402419.main := by
  intro A _ φ hφ
  have hg : ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = Multiplicative.ofAdd 1 := by decide
  constructor
  · intro h a
    let x : A ⋊[φ] Multiplicative (ZMod 2) := ⟨a, 1⟩
    let y : A ⋊[φ] Multiplicative (ZMod 2) := ⟨1, Multiplicative.ofAdd 1⟩
    have := congrArg SemidirectProduct.left (h x y)
    simp only [SemidirectProduct.mul_left, x, y, map_one, hφ,
      MulEquiv.inv_apply, one_mul, mul_one] at this
    have e : a * a = a * a⁻¹ := by
      first | (congr 1; done) | (congr 1; exact this) | (congr 1; exact this.symm)
    rw [e, mul_inv_cancel]
  · intro h x y
    have hid : ∀ g, ∀ a : A, φ g a = a := by
      intro g a
      rcases hg g with rfl | rfl
      · simp
      · rw [hφ, MulEquiv.inv_apply]
        exact inv_eq_of_mul_eq_one_left (h a)
    apply SemidirectProduct.ext
    · simp only [SemidirectProduct.mul_left, hid]
      exact mul_comm _ _
    · simp only [SemidirectProduct.mul_right]
      exact mul_comm _ _
