import OMAStatements.S_mo_144367
import Mathlib

open OMA.S_mo_144367 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144367.main) := by
  intro h
  let B : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.diagonal ![1, 2]) (by simp)
  let W : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {![1, 1]}
  have hA : Invariant ((1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) W := by
    intro v hv; simpa using hv
  have hB := (h 2 1 B (by rw [one_mul, mul_one]) W).mp hA
  have hmem : (B : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![1, 1] ∈ W :=
    hB _ (Submodule.mem_span_singleton_self _)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
  have e0 := congrFun ha 0
  have e1 := congrFun ha 1
  simp [B, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mulVec_diagonal] at e0 e1
  rw [e0] at e1
  norm_num at e1
