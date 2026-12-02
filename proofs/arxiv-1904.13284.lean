import OMAStatements.S_arxiv_1904_13284
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_1904_13284.main := by
  intro A _
  let φ : A[X] →+* TrivSqZeroExt A A :=
    eval₂RingHom (TrivSqZeroExt.inlHom A A) (TrivSqZeroExt.inr 1)
  have hφX : φ X = TrivSqZeroExt.inr 1 := by simp [φ]
  have hφC : ∀ a, φ (C a) = TrivSqZeroExt.inl a := by intro a; simp [φ]
  have hlin : ∀ a b : A, φ (C a + C b * X) = TrivSqZeroExt.inl a + TrivSqZeroExt.inr b := by
    intro a b
    rw [map_add, map_mul, hφC, hφC, hφX, TrivSqZeroExt.inl_mul_inr, smul_eq_mul, mul_one]
  have hφX2 : φ (X ^ 2) = 0 := by
    rw [map_pow, hφX, sq, TrivSqZeroExt.inr_mul_inr]
  have hsurj : Function.Surjective φ := by
    intro x
    refine ⟨C x.fst + C x.snd * X, ?_⟩
    rw [hlin]
    exact (TrivSqZeroExt.inl_fst_add_inr_snd_eq x)
  have hker : RingHom.ker φ = Ideal.span {(X : A[X]) ^ 2} := by
    apply le_antisymm
    · intro p hp
      rw [RingHom.mem_ker] at hp
      set r := p - (C (p.coeff 0) + C (p.coeff 1) * X) with hr
      have hdvd : (X : A[X]) ^ 2 ∣ r := by
        rw [X_pow_dvd_iff]
        intro d hd
        interval_cases d <;> simp [hr, coeff_C, coeff_C_mul_X]
      obtain ⟨q, hq⟩ := hdvd
      have hp' : p = (C (p.coeff 0) + C (p.coeff 1) * X) + X ^ 2 * q := by
        rw [← hq, hr]; ring
      have hφp : φ p = TrivSqZeroExt.inl (p.coeff 0) + TrivSqZeroExt.inr (p.coeff 1) := by
        conv_lhs => rw [hp']
        rw [map_add, map_mul, hφX2, zero_mul, add_zero, hlin]
      rw [hp] at hφp
      have h0 : p.coeff 0 = 0 := by
        have := congrArg TrivSqZeroExt.fst hφp
        simpa using this.symm
      have h1 : p.coeff 1 = 0 := by
        have := congrArg TrivSqZeroExt.snd hφp
        simpa using this.symm
      rw [hp', h0, h1]
      simp only [map_zero, zero_mul, add_zero, zero_add]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact hφX2
  exact ⟨((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)).symm⟩
