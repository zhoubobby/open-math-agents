import OMAStatements.S_mo_343158
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_343158.main := by
  rintro ⟨f, hf⟩
  let Z := Subgroup.center (QuaternionGroup 2)
  have hcen : ∀ x : QuaternionGroup 2, x ∈ Z ↔ x = 1 ∨ x = QuaternionGroup.a 2 := by
    intro x
    rw [Subgroup.mem_center_iff]
    revert x
    decide
  let g : QuaternionGroup 2 → QuaternionGroup 2 ⧸ Z := fun x => (x : QuaternionGroup 2 ⧸ Z)
  have hsq : ∀ x : QuaternionGroup 2, g x * g x = 1 := by
    intro x
    show ((x * x : QuaternionGroup 2) : QuaternionGroup 2 ⧸ Z) = 1
    rw [QuotientGroup.eq_one_iff, hcen]
    revert x
    decide
  have hne : ∀ x y : QuaternionGroup 2, ¬ (x⁻¹ * y = 1 ∨ x⁻¹ * y = QuaternionGroup.a 2) →
      g x ≠ g y := by
    intro x y h hxy
    apply h
    rw [← hcen]
    exact QuotientGroup.eq.mp hxy
  have hsq8 : ∀ y : QuaternionGroup 2, y * y = 1 → y = 1 ∨ y = QuaternionGroup.a 2 := by decide
  have hval : ∀ x, f (g x) = 1 ∨ f (g x) = QuaternionGroup.a 2 := by
    intro x
    apply hsq8
    rw [← map_mul, hsq, map_one]
  have h1 : f (g 1) = 1 := by
    show f 1 = 1
    exact map_one f
  have d01 := hne 1 (QuaternionGroup.a 1) (by decide)
  have d02 := hne 1 (QuaternionGroup.xa 0) (by decide)
  have d03 := hne 1 (QuaternionGroup.xa 1) (by decide)
  have d12 := hne (QuaternionGroup.a 1) (QuaternionGroup.xa 0) (by decide)
  have d13 := hne (QuaternionGroup.a 1) (QuaternionGroup.xa 1) (by decide)
  have d23 := hne (QuaternionGroup.xa 0) (QuaternionGroup.xa 1) (by decide)
  have i01 := fun h => d01 (hf h)
  have i02 := fun h => d02 (hf h)
  have i12 := fun h => d12 (hf h)
  rcases hval (QuaternionGroup.a 1) with e1 | e1 <;>
    rcases hval (QuaternionGroup.xa 0) with e2 | e2
  · exact i01 (h1.trans e1.symm)
  · exact i01 (h1.trans e1.symm)
  · exact i02 (h1.trans e2.symm)
  · exact i12 (e1.trans e2.symm)
