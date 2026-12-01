import OMAStatements.S_mo_291001
import Mathlib

open TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_291001.main := by
  intro K L _ _ _ hfin hrank hdom
  let m : L ⊗[K] L →ₐ[K] L := Algebra.TensorProduct.lmul' K
  have hinj : Function.Injective m := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    have hmulinj : Function.Injective (LinearMap.mulLeft K x) := by
      intro a b hab
      exact mul_left_cancel₀ hx0 hab
    have hsurj := LinearMap.injective_iff_surjective.mp hmulinj
    obtain ⟨y, hy⟩ := hsurj 1
    have h1 : m (x * y) = 1 := by
      rw [show x * y = 1 from hy, map_one]
    rw [map_mul, hx, zero_mul] at h1
    exact zero_ne_one h1
  have hle := LinearMap.finrank_le_finrank_of_injective (f := m.toLinearMap) hinj
  rw [Module.finrank_tensorProduct] at hle
  nlinarith
