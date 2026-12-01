import OMAStatements.S_mo_235646
import Mathlib

open OMA.S_mo_235646 in
theorem OMA.solution : type_of% @OMA.S_mo_235646.main := by
  have hsurj : Function.Surjective reduceSecond := by decide
  have hker : ∀ x : ZMod 2 × ZMod 4, reduceSecond x = 0 → ∃ y, 2 • y = x := by decide
  have hdbl : ∀ z : ZMod 2 × ZMod 4, reduceSecond (2 • z) = 0 := by decide
  have hord : ∀ x : ZMod 2 × ZMod 4, reduceSecond x = (0, 1) → 2 • x ≠ 0 := by decide
  have h10 : reduceSecond (1, 0) = (1, 0) := by decide
  refine ⟨fun A B _ _ ψ => ⟨MulEquiv.prodCongr (MulEquiv.refl A) ψ, fun x => rfl⟩,
    hsurj, ?_, ?_⟩
  · rw [AddSubgroup.characteristic_iff_le_comap]
    intro ϕ x hx
    rw [AddMonoidHom.mem_ker] at hx
    obtain ⟨y, rfl⟩ := hker x hx
    simp only [AddSubgroup.mem_comap, AddMonoidHom.mem_ker, AddEquiv.coe_toAddMonoidHom, map_nsmul]
    rw [← map_nsmul]
    exact hdbl _
  · rintro ⟨φ, hφ⟩
    have h1 := hφ (1, 0)
    rw [h10] at h1
    apply hord (φ (1, 0)) h1
    rw [← map_nsmul]
    have : (2 • ((1, 0) : ZMod 2 × ZMod 4)) = 0 := by decide
    rw [this, map_zero]
