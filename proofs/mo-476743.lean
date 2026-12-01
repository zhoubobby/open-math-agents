import OMAStatements.S_mo_476743
import Mathlib

open OMA.S_mo_476743

theorem OMA.solution : type_of% @OMA.S_mo_476743.main := by
  have part2 : ∀ e o : Entries 4, AllOrthogonal (assemble e o) ↔ o ∈ (sliceMap e).ker := by
    intro e o
    rw [LinearMap.mem_ker]
    simp only [AllOrthogonal, assemble, Fin.sum_univ_two, sliceMap, LinearMap.coe_mk,
      AddHom.coe_mk]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have s1 := congrArg star h1
      have s2 := congrArg star h2
      have s3 := congrArg star h3
      simp only [star_add, star_mul', star_star, star_zero] at s1 s2 s3
      simp only [Complex.star_def] at s1 s2 s3
      funext i
      fin_cases i
      · simp; linear_combination s1
      · simp; linear_combination s2
      · simp; linear_combination s3
    · intro h
      have h1 := congrFun h 0
      have h2 := congrFun h 1
      have h3 := congrFun h 2
      simp at h1 h2 h3
      try simp only [Complex.star_def] at h1 h2 h3
      have s1 := congrArg (starRingEnd ℂ) h1
      have s2 := congrArg (starRingEnd ℂ) h2
      have s3 := congrArg (starRingEnd ℂ) h3
      simp only [map_add, map_mul, Complex.conj_conj, map_zero] at s1 s2 s3
      refine ⟨?_, ?_, ?_⟩
      · (try simp only [Complex.star_def]); linear_combination s1
      · (try simp only [Complex.star_def]); linear_combination s2
      · (try simp only [Complex.star_def]); linear_combination s3
  refine ⟨?_, part2, ?_, ?_⟩
  · intro T
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  · intro e
    have h := LinearMap.finrank_range_add_finrank_ker (sliceMap e)
    have h1 : Module.finrank ℝ (Entries 4) = 8 := by
      simp [Entries, Module.finrank_pi_fintype, Complex.finrank_real_complex]
    have h2 : Module.finrank ℝ (LinearMap.range (sliceMap e)) ≤ 6 := by
      calc _ ≤ Module.finrank ℝ (Entries 3) := Submodule.finrank_le _
        _ = 6 := by simp [Entries, Module.finrank_pi_fintype, Complex.finrank_real_complex]
    omega
  · intro e he w
    let J : Entries 3 →ₗ[ℝ] Entries 4 :=
      { toFun := fun u => completeOdd u 0
        map_add' := by intro u v; funext i; fin_cases i <;> simp [completeOdd]
        map_smul' := by intro c u; funext i; fin_cases i <;> simp [completeOdd] }
    let A := (sliceMap e).comp J
    have hsplit : ∀ u, sliceMap e (completeOdd u w) = A u + sliceMap e (completeOdd 0 w) := by
      intro u
      have : completeOdd u w = J u + completeOdd 0 w := by
        funext i; fin_cases i <;> simp [J, completeOdd]
      rw [this, map_add]
      rfl
    have hinj : Function.Injective A := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro u hu
      have h0 := congrFun hu 0
      have h1 := congrFun hu 1
      have h2 := congrFun hu 2
      simp [A, J, sliceMap, completeOdd] at h0 h1 h2
      try simp only [Complex.star_def] at h0 h1 h2
      have i0 : ‖e 0‖ * ‖u 0‖ ≤ ‖e 1‖ * ‖u 1‖ + ‖e 2‖ * ‖u 2‖ := by
        have : (starRingEnd ℂ) (e 0) * u 0 = -(e 1 * (starRingEnd ℂ) (u 1) + e 2 * (starRingEnd ℂ) (u 2)) := by
          linear_combination h0
        calc ‖e 0‖ * ‖u 0‖ = ‖(starRingEnd ℂ) (e 0) * u 0‖ := by rw [norm_mul, Complex.norm_conj]
          _ = ‖e 1 * (starRingEnd ℂ) (u 1) + e 2 * (starRingEnd ℂ) (u 2)‖ := by rw [this, norm_neg]
          _ ≤ ‖e 1 * (starRingEnd ℂ) (u 1)‖ + ‖e 2 * (starRingEnd ℂ) (u 2)‖ := norm_add_le _ _
          _ = _ := by rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
      have i1 : ‖e 0‖ * ‖u 1‖ ≤ ‖e 1‖ * ‖u 0‖ + ‖e 3‖ * ‖u 2‖ := by
        have : (starRingEnd ℂ) (e 0) * u 1 = -(e 1 * (starRingEnd ℂ) (u 0) + e 3 * (starRingEnd ℂ) (u 2)) := by
          linear_combination h1
        calc ‖e 0‖ * ‖u 1‖ = ‖(starRingEnd ℂ) (e 0) * u 1‖ := by rw [norm_mul, Complex.norm_conj]
          _ = ‖e 1 * (starRingEnd ℂ) (u 0) + e 3 * (starRingEnd ℂ) (u 2)‖ := by rw [this, norm_neg]
          _ ≤ ‖e 1 * (starRingEnd ℂ) (u 0)‖ + ‖e 3 * (starRingEnd ℂ) (u 2)‖ := norm_add_le _ _
          _ = _ := by rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
      have i2 : ‖e 0‖ * ‖u 2‖ ≤ ‖e 2‖ * ‖u 0‖ + ‖e 3‖ * ‖u 1‖ := by
        have : (starRingEnd ℂ) (e 0) * u 2 = -(e 2 * (starRingEnd ℂ) (u 0) + e 3 * (starRingEnd ℂ) (u 1)) := by
          linear_combination h2
        calc ‖e 0‖ * ‖u 2‖ = ‖(starRingEnd ℂ) (e 0) * u 2‖ := by rw [norm_mul, Complex.norm_conj]
          _ = ‖e 2 * (starRingEnd ℂ) (u 0) + e 3 * (starRingEnd ℂ) (u 1)‖ := by rw [this, norm_neg]
          _ ≤ ‖e 2 * (starRingEnd ℂ) (u 0)‖ + ‖e 3 * (starRingEnd ℂ) (u 1)‖ := norm_add_le _ _
          _ = _ := by rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
      have n0 := norm_nonneg (u 0)
      have n1 := norm_nonneg (u 1)
      have n2 := norm_nonneg (u 2)
      have m1 := norm_nonneg (e 1)
      have m2 := norm_nonneg (e 2)
      have m3 := norm_nonneg (e 3)
      have hS : ‖u 0‖ + ‖u 1‖ + ‖u 2‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖u 0‖ + ‖u 1‖ + ‖u 2‖ := lt_of_le_of_ne (by positivity) (Ne.symm hne)
        nlinarith [mul_nonneg m1 n2, mul_nonneg m2 n1, mul_nonneg m3 n0]
      have z0 : u 0 = 0 := norm_eq_zero.mp (by linarith)
      have z1 : u 1 = 0 := norm_eq_zero.mp (by linarith)
      have z2 : u 2 = 0 := norm_eq_zero.mp (by linarith)
      funext i
      fin_cases i
      · exact z0
      · exact z1
      · exact z2
    have hsurj : Function.Surjective A := LinearMap.injective_iff_surjective.mp hinj
    obtain ⟨u0, hu0⟩ := hsurj (-(sliceMap e (completeOdd 0 w)))
    have key : ∀ u, AllOrthogonal (assemble e (completeOdd u w)) ↔
        A u = -(sliceMap e (completeOdd 0 w)) := by
      intro u
      rw [part2, LinearMap.mem_ker, hsplit, add_eq_zero_iff_eq_neg]
    refine ⟨u0, (key u0).mpr hu0, fun u hu => hinj ?_⟩
    rw [(key u).mp hu, hu0]
