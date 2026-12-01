import OMAStatements.S_mo_245434
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_245434.main := by
  have hsq : ∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] [PerfectRing R p]
      (P : Ideal R), P.IsPrime → P * P = P := by
    intro R _ p _ _ _ P hP
    apply le_antisymm Ideal.mul_le_left
    intro x hx
    set y := (frobeniusEquiv R p).symm x with hy
    have hyp : y ^ p = x := by
      have h1 : (frobeniusEquiv R p) y = x := RingEquiv.apply_symm_apply _ x
      rwa [frobeniusEquiv_apply, frobenius_def] at h1
    have hyP : y ∈ P := hP.mem_of_pow_mem p (hyp ▸ hx)
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    rw [← hyp, show p = 1 + (p - 1) by omega, pow_add, pow_one]
    exact Ideal.mul_mem_mul hyP (Ideal.pow_mem_of_mem P hyP _ (by omega))
  refine ⟨?_, hsq, ?_⟩
  · intro R _ _ I hfg hI
    have := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (IsLocalRing.maximalIdeal R)
      (I : Submodule R R) hfg (by rw [Ideal.smul_eq_mul]; exact hI.le)
      (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
    exact this
  · intro R _ _ p _ _ _ P hP
    refine le_antisymm Ideal.mul_le_right ?_
    calc P = P * P := (hsq R p P hP).symm
      _ ≤ IsLocalRing.maximalIdeal R * P :=
        Ideal.mul_mono_left (IsLocalRing.le_maximalIdeal hP.ne_top)
