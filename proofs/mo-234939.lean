import OMAStatements.S_mo_234939
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_234939.main := by
  intro N
  refine ⟨(N.factorial : ℤ), by exact_mod_cast (Nat.factorial_pos N).ne', fun H hH hm => ?_⟩
  by_contra hle
  push_neg at hle
  have hpos : 0 < H.index := Nat.pos_of_ne_zero hH.index_ne_zero
  have hmem : H.index • (1 : ℤ) ∈ H := AddSubgroup.nsmul_index_mem H 1
  obtain ⟨c, hc⟩ := Nat.dvd_factorial hpos hle
  apply hm
  have : (N.factorial : ℤ) = (c : ℤ) • (H.index • (1 : ℤ)) := by
    rw [hc]; push_cast; simp [mul_comm]
  rw [this]
  exact H.zsmul_mem hmem _
