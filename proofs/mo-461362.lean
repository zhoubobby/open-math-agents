import OMAStatements.S_mo_461362
import Mathlib

open OMA.S_mo_461362

theorem OMA.solution : type_of% @OMA.S_mo_461362.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ c u v w
    simp only [cubic]
    ring
  · intro K _ c u v t
    simp only [chart, cubic]
    ring
  · intro K _ c x y z w hz hw hcub
    have hc : cubic c (x / z) (y / z) 1 = w ^ 2 / z ^ 3 := by
      rw [hcub]; simp only [cubic]; field_simp
    simp only [chart, hc]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only <;> field_simp <;> ring
  · intro K _ c u v t ht hh
    simp only [chart]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> field_simp <;> ring
