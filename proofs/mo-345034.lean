import OMAStatements.S_mo_345034
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_345034.main := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  have hne : B.repr 1 ≠ 0 := by
    intro h
    have : (1 : ℝ) = 0 := B.repr.injective (by rw [h, map_zero])
    exact one_ne_zero this
  obtain ⟨i, hi⟩ : ∃ i, B.repr 1 i ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Finsupp.ext h)
  let f : ℝ →ₗ[ℚ] ℚ := (B.repr 1 i)⁻¹ • B.coord i
  have hf1 : f 1 = 1 := by
    simp [f, Module.Basis.coord_apply, inv_mul_cancel₀ hi]
  have hsurj : Function.Surjective f := by
    intro q
    refine ⟨(q : ℝ), ?_⟩
    have : ((q : ℝ)) = q • (1 : ℝ) := by rw [Rat.smul_def, mul_one]
    rw [this, map_smul, hf1, smul_eq_mul, mul_one]
  let g : ℝ →+ ℚ := f.toAddMonoidHom
  have hg : Function.Surjective g := hsurj
  let e := QuotientAddGroup.quotientKerEquivOfSurjective g hg
  refine ⟨g.ker, ?_, ?_⟩
  · exact Countable.of_equiv _ e.symm.toEquiv
  · exact Infinite.of_injective e.symm e.symm.injective
