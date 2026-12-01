import OMAStatements.S_mo_259813
import Mathlib

open Matrix Unitary in
theorem OMA.solution : type_of% @OMA.S_mo_259813.main := by
  intro n _ _ _ A B hA hB
  dsimp only
  have hspec := hB.isHermitian.spectral_theorem
  simp only [conjStarAlgAut_apply, Unitary.coe_star, star_star] at hspec ⊢
  have hu1 : star (hB.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *
      (hB.isHermitian.eigenvectorUnitary : Matrix n n ℝ) = 1 := Unitary.coe_star_mul_self _
  have hu2 : (hB.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *
      star (hB.isHermitian.eigenvectorUnitary : Matrix n n ℝ) = 1 := Unitary.coe_mul_star_self _
  have hev : ∀ i, 0 < hB.isHermitian.eigenvalues i := hB.eigenvalues_pos
  generalize hB.isHermitian.eigenvalues = ev at *
  generalize (hB.isHermitian.eigenvectorUnitary : Matrix n n ℝ) = u at *
  have hM : (star u * A * u).PosDef := by
    have hinj : Function.Injective u.mulVec := by
      intro x y h
      have := congrArg (star u).mulVec h
      simpa [Matrix.mulVec_mulVec, hu1] using this
    have := hA.conjTranspose_mul_mul_same hinj
    simpa [Matrix.star_eq_conjTranspose] using this
  have htr : trace (star u * A * u) = trace A := by
    rw [Matrix.trace_mul_cycle, hu2, Matrix.one_mul]
  have hAtr : 0 < trace A := hA.trace_pos
  have hAB : trace (A * B) = ∑ i, (star u * A * u) i i * ev i := by
    rw [hspec]
    have e : A * (u * diagonal (RCLike.ofReal ∘ ev) * star u) =
        (A * u * diagonal (RCLike.ofReal ∘ ev)) * star u := by
      simp only [Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    simp [Matrix.trace, Matrix.mul_diagonal]
  have hABpos : 0 < trace (A * B) := by
    rw [hAB]
    exact Finset.sum_pos (fun i _ => mul_pos hM.diag_pos (hev i)) Finset.univ_nonempty
  refine ⟨fun i => div_pos hM.diag_pos hAtr, ?_, ?_, ?_⟩
  · rw [← Finset.sum_div]
    change trace (star u * A * u) / trace A = 1
    rw [htr, div_self hAtr.ne']
  · rw [hAB, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  · refine ⟨(trace (A * B) / trace A) • (1 : Matrix n n ℝ), PosDef.one.smul (div_pos hABpos hAtr),
      by simp, ?_⟩
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    field_simp
