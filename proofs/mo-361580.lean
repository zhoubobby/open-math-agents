import OMAStatements.S_mo_361580
import Mathlib

open OMA.S_mo_361580

theorem OMA.solution : type_of% @OMA.S_mo_361580.main := by
  intro G X H _ _ _ φ
  constructor
  · intro hφ
    have h1 : ∀ y, φ 1 y = 1 := by
      intro y
      have := hφ 1 1 y
      simpa using this
    refine ⟨{ toFun := fun g => ⟨fun y => φ g (g⁻¹ • y), g⟩
              map_one' := ?_
              map_mul' := ?_ }, fun g => rfl, fun g x => by simp⟩
    · apply SemidirectProduct.ext
      · funext y
        simp [h1]
      · rfl
    · intro g k
      apply SemidirectProduct.ext
      · funext y
        simp only [SemidirectProduct.mul_left, Pi.mul_apply]
        rw [hφ]
        simp [onFunctions, mul_inv_rev, mul_smul]
      · rfl
  · rintro ⟨s, hs1, hs2⟩ g k x
    rw [← hs2, ← hs2, ← hs2, map_mul, SemidirectProduct.mul_left, hs1]
    simp [onFunctions, mul_smul]
