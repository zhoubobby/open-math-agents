import OMAStatements.S_mo_38952
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_38952.main := by
  refine ⟨((1 : ℤ), (0 : ℤ)), by simp, ?_, ?_⟩
  · intro p hp
    haveI : Fact p.Prime := ⟨hp⟩
    have hne : (((1 : ℤ) : ZMod p), ((0 : ℤ) : ZMod p)) ≠ 0 := by
      intro h
      have := congrArg Prod.fst h
      simp at this
    exact ⟨Submodule.span (ZMod p) {(((1 : ℤ) : ZMod p), ((0 : ℤ) : ZMod p))},
      finrank_span_singleton hne, Submodule.mem_span_singleton_self _⟩
  · apply Filter.Tendsto.cesaro
    apply tendsto_inv_atTop_zero.comp
    apply tendsto_atTop_mono (f := fun i : ℕ => (i : ℝ))
    · intro i
      have := Nat.add_two_le_nth_prime i
      have h2 : (i : ℝ) + 2 ≤ (Nat.nth Nat.Prime i : ℝ) := by exact_mod_cast this
      linarith
    · exact tendsto_natCast_atTop_atTop
