import OMAStatements.S_mo_156921
import Mathlib

open Finset OMA.S_mo_156921 in
theorem OMA.solution : type_of% @OMA.S_mo_156921.main := by
  intro β _ p f hp hsum hdep hind
  have hconst : f 0 = f 1 := by
    by_contra hne
    obtain ⟨a, b, hab⟩ := hdep
    apply hab
    have hfilt : univ.filter (fun b' => f b' = f b) = {b} := by
      ext b'
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro h
        fin_cases b <;> fin_cases b' <;> simp_all [eq_comm]
      · rintro rfl; rfl
    have := hind a (f b)
    rw [hfilt, sum_singleton, sum_singleton] at this
    exact this
  have hY1 : ∑ b, pY p b = 1 := by
    unfold pY
    rw [Finset.sum_comm]
    exact hsum
  intro b z
  by_cases hz : f 0 = z
  · have hfilt : univ.filter (fun b' => f b' = z) = univ := by
      apply Finset.filter_true_of_mem
      intro b' _
      fin_cases b'
      · exact hz
      · simpa [← hconst] using hz
    have hfb : f b = z := by fin_cases b <;> simp_all
    rw [hfilt, hY1, if_pos hfb, mul_one]
  · have hfilt : univ.filter (fun b' => f b' = z) = ∅ := by
      apply Finset.filter_false_of_mem
      intro b' _
      fin_cases b'
      · exact hz
      · simpa [← hconst] using hz
    have hfb : ¬ f b = z := by fin_cases b <;> simp_all
    rw [hfilt, sum_empty, if_neg hfb, mul_zero]
