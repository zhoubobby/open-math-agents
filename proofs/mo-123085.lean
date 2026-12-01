import OMAStatements.S_mo_123085
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_123085.main := by
  intro n S R d hd hS hR l u
  have hd0 : ∀ i, d i ≠ 0 := fun i => (hd i).ne'
  have key : ∀ i, (R *ᵥ (diagonal d *ᵥ u)) i = (S *ᵥ u) i / d i := by
    intro i
    have hDu : diagonal d *ᵥ u = fun j => d j * u j := funext (Matrix.mulVec_diagonal d u)
    rw [hDu]
    simp only [Matrix.mulVec, dotProduct, hR, Finset.sum_div]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have := hd0 j
    have := hd0 i
    field_simp
  rw [funext_iff, funext_iff]
  refine forall_congr' (fun i => ?_)
  rw [key, Pi.smul_apply, Pi.smul_apply, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal,
    smul_eq_mul, smul_eq_mul, div_eq_iff (hd0 i)]
  constructor <;> intro h <;> linarith
