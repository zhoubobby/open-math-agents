import OMAStatements.S_mo_48705
import Mathlib

open Polynomial IntermediateField in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48705.main) := by
  intro h
  have hsq : ∀ b : ZMod 7, b ^ 2 ≠ 5 := by decide
  have h25 : (2 : ZMod 7) = -5 := by decide
  have h50 : (5 : ZMod 7) ≠ 0 := by decide
  have h58 : (5 : ZMod 7) ^ 8 ≠ 1 := by decide
  have _ : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  apply h 0 2
  have e : (X ^ 6 + C (0 : ZMod 7) * X + C 2 : (ZMod 7)[X]) = X ^ (3 * 2) - C 5 := by
    rw [h25, map_neg, map_zero]; ring
  rw [e]
  refine X_pow_mul_sub_C_irreducible (n := 3) (m := 2) (a := (5 : ZMod 7)) ?_ ?_
  · exact X_pow_sub_C_irreducible_of_prime Nat.prime_two hsq
  · intro E _ _ x hx
    apply X_pow_sub_C_irreducible_of_prime Nat.prime_three
    intro b hb
    have hmne : (X ^ 2 - C (5 : ZMod 7)) ≠ 0 := (monic_X_pow_sub_C _ two_ne_zero).ne_zero
    have hint : IsIntegral (ZMod 7) x := by
      by_contra hni
      rw [minpoly.eq_zero hni] at hx
      exact hmne hx.symm
    have hfr : Module.finrank (ZMod 7) (ZMod 7)⟮x⟯ = 2 := by
      rw [adjoin.finrank hint, hx, natDegree_X_pow_sub_C]
    have : Module.Finite (ZMod 7) (ZMod 7)⟮x⟯ :=
      Module.finite_of_finrank_pos (by rw [hfr]; norm_num)
    have : Finite (ZMod 7)⟮x⟯ := Module.finite_of_finite (ZMod 7)
    let _ : Fintype (ZMod 7)⟮x⟯ := Fintype.ofFinite _
    have hcard : Fintype.card (ZMod 7)⟮x⟯ = 49 := by
      rw [Module.card_eq_pow_finrank (K := ZMod 7), hfr, ZMod.card]; norm_num
    have hx2 : x ^ 2 = algebraMap (ZMod 7) E 5 := by
      have := minpoly.aeval (ZMod 7) x
      rw [hx] at this
      simp only [map_sub, map_pow, aeval_X, aeval_C] at this
      exact sub_eq_zero.mp this
    have hb0 : b ≠ 0 := by
      intro h0
      rw [h0, zero_pow three_ne_zero] at hb
      have := congrArg (algebraMap (ZMod 7)⟮x⟯ E) hb
      rw [AdjoinSimple.algebraMap_gen, map_zero] at this
      rw [← this, zero_pow two_ne_zero] at hx2
      have h5 : (algebraMap (ZMod 7) E) 5 = algebraMap (ZMod 7) E 0 := by rw [← hx2, map_zero]
      exact h50 ((algebraMap (ZMod 7) E).injective h5)
    have h48 : b ^ 48 = 1 := by
      have := FiniteField.pow_card_sub_one_eq_one b hb0
      rwa [hcard] at this
    have h16 : x ^ 16 = 1 := by
      have : (AdjoinSimple.gen (ZMod 7) x) ^ 16 = 1 := by
        rw [← hb, ← pow_mul]; exact h48
      have := congrArg (algebraMap (ZMod 7)⟮x⟯ E) this
      rwa [map_pow, AdjoinSimple.algebraMap_gen, map_one] at this
    rw [show (16 : ℕ) = 2 * 8 by norm_num, pow_mul, hx2, ← map_pow, ← map_one (algebraMap (ZMod 7) E)]
      at h16
    exact h58 ((algebraMap (ZMod 7) E).injective h16)
