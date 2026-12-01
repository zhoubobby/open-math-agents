import OMAStatements.S_mo_87120
import Mathlib

open TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_87120.main := by
  intro p q hp hq hpq
  refine ⟨?_, ?_⟩
  · intro n
    have hcop : IsCoprime ((p ^ n : ℕ) : ℤ) ((q ^ n : ℕ) : ℤ) := by
      rw [Nat.isCoprime_iff_coprime]
      exact Nat.Coprime.pow n n ((Nat.coprime_primes hp.out hq.out).mpr hpq)
    obtain ⟨u, v, huv⟩ := hcop
    have hall : ∀ z : ZMod (p ^ n) ⊗[ℤ] ZMod (q ^ n), z = 0 := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul x y =>
        have hx : ((p ^ n : ℕ) : ℤ) • x = 0 := by
          rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
        have hy : ((q ^ n : ℕ) : ℤ) • y = 0 := by
          rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
        calc x ⊗ₜ[ℤ] y = (u * ((p ^ n : ℕ) : ℤ) + v * ((q ^ n : ℕ) : ℤ)) • (x ⊗ₜ[ℤ] y) := by
              rw [huv, one_smul]
          _ = u • ((((p ^ n : ℕ) : ℤ) • x) ⊗ₜ[ℤ] y) + v • (x ⊗ₜ[ℤ] (((q ^ n : ℕ) : ℤ) • y)) := by
              rw [add_smul, mul_smul, mul_smul, smul_tmul', tmul_smul]
          _ = 0 := by rw [hx, hy, zero_tmul, tmul_zero, smul_zero, smul_zero, add_zero]
      | add a b ha hb => rw [ha, hb, add_zero]
    exact ⟨fun a b => (hall a).trans (hall b).symm⟩
  · have hB : Module.Baer ℤ ℚ := Module.Baer.of_divisible ℚ
    have ext : ∀ (P : Type) [CommRing P] [CharZero P], ∃ φ : P →ₗ[ℤ] ℚ, φ 1 = 1 := by
      intro P _ _
      obtain ⟨h, hh⟩ := hB.extension_property (Algebra.linearMap ℤ P)
        (fun a b hab => by simpa using hab) (Algebra.linearMap ℤ ℚ)
      refine ⟨h, ?_⟩
      have := congrArg (fun F : ℤ →ₗ[ℤ] ℚ => F 1) hh
      simpa using this
    obtain ⟨φ, hφ⟩ := ext ℤ_[p]
    obtain ⟨ψ, hψ⟩ := ext ℤ_[q]
    let L : ℤ_[p] ⊗[ℤ] ℤ_[q] →ₗ[ℤ] ℚ := TensorProduct.lift (((LinearMap.mul ℤ ℚ).comp φ).compl₂ ψ)
    have hL : L ((1 : ℤ_[p]) ⊗ₜ (1 : ℤ_[q])) = 1 := by
      show (((LinearMap.mul ℤ ℚ).comp φ).compl₂ ψ) 1 1 = 1
      rw [LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.mul_apply', hφ, hψ, one_mul]
    refine nontrivial_of_ne ((1 : ℤ_[p]) ⊗ₜ (1 : ℤ_[q])) 0 ?_
    intro h0
    rw [h0, map_zero] at hL
    exact zero_ne_one hL
