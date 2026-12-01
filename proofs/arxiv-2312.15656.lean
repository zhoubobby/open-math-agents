import OMAStatements.S_arxiv_2312_15656
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2312_15656.main) := by
  intro h
  have := h 2 (fun n => 2 * (n : ℝ)) (fun _ => 0) (fun _ => 1) (by norm_num)
    (fun n _ => ⟨by positivity, le_rfl, zero_le_one⟩)
    (fun n => by push_cast; ring_nf; norm_num) 1 le_rfl
  norm_num at this
