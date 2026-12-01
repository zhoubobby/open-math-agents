import OMAStatements.S_mo_253244
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_253244.main := by
  refine ⟨fun A B _ _ ρ z => ?_, fun A B _ _ ρ => ?_⟩
  · rw [Subgroup.mem_center_iff]
    constructor
    · intro h
      refine ⟨fun a => ?_, fun b => ?_⟩
      · have h1 := congrArg SemidirectProduct.left (h (SemidirectProduct.inl a))
        simpa using h1
      · have h1 := h (SemidirectProduct.inr b)
        have hl := congrArg SemidirectProduct.left h1
        have hr := congrArg SemidirectProduct.right h1
        simp at hl hr
        exact ⟨hl, hr⟩
    · rintro ⟨h1, h2⟩ w
      ext
      · simp only [SemidirectProduct.mul_left]
        rw [(h2 w.right).1, h1]
      · simp only [SemidirectProduct.mul_right]
        exact (h2 w.right).2
  · constructor
    · rintro ⟨e⟩ b a
      have hc : ∀ x y : A ⋊[ρ] B, x * y = y * x := by
        intro x y
        apply e.injective
        rw [map_mul, map_mul, mul_comm]
      have h1 := congrArg SemidirectProduct.left
        (hc (SemidirectProduct.inr b) (SemidirectProduct.inl a))
      simpa using h1
    · intro h
      refine ⟨{ toFun := fun z => (z.left, z.right),
                invFun := fun p => ⟨p.1, p.2⟩,
                left_inv := fun z => rfl,
                right_inv := fun p => rfl,
                map_mul' := fun x y => ?_ }⟩
      simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, h, Prod.mk_mul_mk]
