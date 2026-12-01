import OMAStatements.S_oeis_a261931
import Mathlib

open OMA.S_oeis_a261931 in
theorem OMA.solution : type_of% @OMA.S_oeis_a261931.main := by
  have hlen : ∀ k, (build k).length = 2 * k + 2 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [build, step, List.length_append, List.length_cons, List.length_nil, ih]
      ring
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold a261931
  rw [show 2 * (m + 1) / 2 = m + 1 by omega]
  simp only [build, step]
  rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right (by rw [hlen]; omega)]
  rw [hlen, show 2 * (m + 1) - (2 * m + 2) = 0 by omega]
  simp
