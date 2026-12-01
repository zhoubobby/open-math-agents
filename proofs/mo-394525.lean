import OMAStatements.S_mo_394525
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_394525.main := by
  intro X G K _ _ _ _
  classical
  let Q : X → Quotient (MulAction.orbitRel K (Quotient (MulAction.orbitRel G X))) :=
    fun x => Quotient.mk _ (Quotient.mk _ x)
  let H : Subgroup (Equiv.Perm X) :=
    { carrier := {σ | ∀ x, Q (σ x) = Q x}
      mul_mem' := fun {a b} ha hb x => by
        simp only [Set.mem_ofPred_eq] at *
        rw [Equiv.Perm.mul_apply, ha, hb]
      one_mem' := fun x => rfl
      inv_mem' := fun {a} ha x => by
        simp only [Set.mem_ofPred_eq] at *
        have := ha (a⁻¹ x)
        simp only [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at this
        exact this.symm }
  refine ⟨H, fun x y => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨h, hh⟩, rfl⟩
    exact (hh x).symm
  · intro hxy
    have hxy' : Q x = Q y := hxy
    refine ⟨⟨Equiv.swap x y, ?_⟩, ?_⟩
    · intro z
      rcases eq_or_ne z x with rfl | hzx
      · rw [Equiv.swap_apply_left]; exact hxy'.symm
      rcases eq_or_ne z y with rfl | hzy
      · rw [Equiv.swap_apply_right]; exact hxy'
      rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
    · show Equiv.swap x y x = y
      exact Equiv.swap_apply_left x y
