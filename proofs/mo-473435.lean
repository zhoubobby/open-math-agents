import OMAStatements.S_mo_473435
import Mathlib

open OMA.S_mo_473435 in
theorem OMA.solution : type_of% @OMA.S_mo_473435.main := by
  refine ⟨ℕ, fun x z => z ≤ x, fun n => Set.Iic n, fun n => Set.Iic_subset_Iic.mpr (Nat.le_succ n),
    fun n => ⟨n, Set.mem_Iic.mpr le_rfl, fun y hy => ⟨y, hy, Set.mem_Iic.mp hy, le_rfl⟩⟩, ?_⟩
  rintro ⟨x, -, hx⟩
  obtain ⟨z, -, h1, h2⟩ := hx (x + 1) (Set.mem_iUnion.mpr ⟨x + 1, Set.mem_Iic.mpr le_rfl⟩)
  omega
