import OMAStatements.S_mo_271310
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_271310.main := by
  intro k _ p hp
  by_contra hne
  have hv : p.vars.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    exact hne ⟨p.coeff 0, MvPolynomial.vars_eq_empty_iff_eq_C.mp h0⟩
  obtain ⟨i, hi⟩ := hv
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset p.vars
  have hi' : i ∈ (MvPolynomial.rename (Equiv.swap i j) p).vars := by rw [hp i j]; exact hi
  obtain ⟨l, hl, hli⟩ := MvPolynomial.mem_vars_rename _ p hi'
  have : l = j := by
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at hli
    exact hli
  rw [this] at hl
  exact hj hl
