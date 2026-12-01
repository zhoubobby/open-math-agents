import OMAStatements.S_mo_355222
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_355222.main := by
  rintro x ⟨C, hC⟩
  obtain ⟨a, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := C))
    (fun n => by simpa [Real.norm_eq_abs] using hC n)
  exact ⟨a, φ, hφ, hlim⟩
