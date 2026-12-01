import OMAStatements.S_mo_129909
import Mathlib

open OMA.S_mo_129909 in
theorem OMA.solution : type_of% @OMA.S_mo_129909.main := by
  intro R _ k m v j
  constructor
  · have hexp : detVec v j = ∑ r : Fin (k + 1),
        ((-1) ^ (r : ℕ) * Matrix.det (Matrix.of fun (a : Fin k) (c : Fin k) =>
          v (Fin.succAbove r a) (j c))) • v r := by
      funext i
      simp only [detVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Matrix.det_succ_column_zero]
      apply Finset.sum_congr rfl
      intro r _
      simp only [Matrix.of_apply, Fin.cons_zero]
      have hsub : (Matrix.of fun r c => v r ((Fin.cons i j : Fin (k + 1) → Fin m) c)).submatrix
          r.succAbove Fin.succ = Matrix.of fun a c => v (r.succAbove a) (j c) := by
        ext a c; simp
      rw [hsub]
      ring
    rw [hexp]
    exact Submodule.sum_mem _ (fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩))
  · intro l
    unfold detVec
    apply Matrix.det_zero_of_column_eq (i := 0) (j := l.succ) (Fin.succ_ne_zero l).symm
    intro r
    simp
