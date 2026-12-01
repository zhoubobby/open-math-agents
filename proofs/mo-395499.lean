import OMAStatements.S_mo_395499
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_395499.main) := by
  rintro ⟨c, h⟩
  have h1 := (h 2 1 (Equiv.swap 0 1)).1
  have htop : OMA.S_mo_395499.intrinsic ((1 : Equiv.Perm (Fin 2)).permMatrix ℝ)
      ((Equiv.swap (0 : Fin 2) 1).permMatrix ℝ) = ⊤ := by
    unfold OMA.S_mo_395499.intrinsic
    rw [iInf_eq_top]
    rintro ⟨f, hf, h0, h1, horth⟩
    exfalso
    have hcont : ContinuousOn (fun t => (f t).det) (Set.Icc (0 : ℝ) 1) :=
      fun t ht => ((continuous_id.matrix_det).continuousAt).comp_continuousWithinAt (hf t ht)
    have hd0 : (f 0).det = 1 := by rw [h0, Matrix.det_permutation]; simp
    have hd1 : (f 1).det = -1 := by
      rw [h1, Matrix.det_permutation, Equiv.Perm.sign_swap (by decide)]; simp
    obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hcont
      (show (0 : ℝ) ∈ Set.Icc ((f 1).det) ((f 0).det) by rw [hd0, hd1]; norm_num)
    have hsq := congrArg Matrix.det (horth t ht)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hsq
    simp only at hzero
    rw [hzero] at hsq
    norm_num at hsq
  rw [htop] at h1
  exact ENNReal.natCast_ne_top _ (top_le_iff.mp h1)
