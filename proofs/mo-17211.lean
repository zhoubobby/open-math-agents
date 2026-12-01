import OMAStatements.S_mo_17211
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_17211.main := by
  refine ⟨fun p _ k _ _ _ => inferInstance, ?_, ?_⟩
  · intro p hp R _ _ _ P hP
    refine ⟨WittVector.map_surjective _ Ideal.Quotient.mk_surjective, ?_⟩
    haveI : Nontrivial (R ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hP.ne_top
    haveI : CharP (R ⧸ P) p := by
      rw [CharP.charP_iff_prime_eq_zero hp.out]
      rw [← map_natCast (Ideal.Quotient.mk P), CharP.cast_eq_zero, map_zero]
    infer_instance
  · intro p _
    have hinj : Function.Injective (fun n : ℕ => (WittVector.equiv p).symm (n : ℤ_[p])) :=
      (WittVector.equiv p).symm.injective.comp Nat.cast_injective
    exact Infinite.of_injective _ hinj
