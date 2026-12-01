import OMAStatements.S_mo_262823
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_262823.main := by
  have h1 : (⟨1, 1⟩ : Zsqrtd 2) * ⟨-1, 1⟩ = 1 := by decide
  have h2 : (⟨1, -1⟩ : Zsqrtd 2) * ⟨-1, -1⟩ = 1 := by decide
  have h3 : (⟨1, 1⟩ : Zsqrtd 2) * ⟨1, -1⟩ = -1 := by decide
  refine ⟨isUnit_iff_exists_inv.mpr ⟨_, h1⟩, isUnit_iff_exists_inv.mpr ⟨_, h2⟩, fun u v hu hv => ⟨?_, ?_⟩⟩
  · -- real embedding
    have hs : Real.sqrt 2 * Real.sqrt 2 = ((2 : ℤ) : ℝ) := by
      rw [Real.mul_self_sqrt (by norm_num)]; norm_num
    let φ : Zsqrtd 2 →+* ℝ := Zsqrtd.lift ⟨Real.sqrt 2, hs⟩
    have hφ : ∀ z : Zsqrtd 2, φ z = z.re + z.im * Real.sqrt 2 := fun z => rfl
    have hs1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hupos : 0 < φ u := by rw [hφ, hu]; simp; linarith
    have hvneg : φ v < 0 := by rw [hφ, hv]; simp; linarith
    intro heq
    have hvmem : v ∈ Subgroup.zpowers u := heq ▸ Subgroup.mem_zpowers v
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hvmem
    let w : ℝˣ := Units.map φ.toMonoidHom u
    have hw : (w : ℝ) = φ u := rfl
    have hval : φ v = (w : ℝ) ^ k := by
      rw [← hk, ← Units.val_zpow_eq_zpow_val]
      show φ ((u ^ k : (Zsqrtd 2)ˣ) : Zsqrtd 2) = ((Units.map φ.toMonoidHom u ^ k : ℝˣ) : ℝ)
      rw [← map_zpow]
      rfl
    have : 0 < (w : ℝ) ^ k := zpow_pos (by rw [hw]; exact hupos) k
    linarith
  · have huv : u * v = -1 := Units.ext (by rw [Units.val_mul, hu, hv, h3]; rfl)
    have hv' : v = -1 * u⁻¹ := by
      rw [← huv, mul_comm u v, mul_assoc, mul_inv_cancel, mul_one]
    have hu' : u = -1 * v⁻¹ := by
      have : v * u = -1 := by rw [mul_comm]; exact huv
      rw [← this, mul_comm v u, mul_assoc, mul_inv_cancel, mul_one]
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro x hx
      rcases hx with rfl | rfl
      · exact Subgroup.subset_closure (Set.mem_insert _ _)
      · rw [hu']
        exact Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_insert _ _))
          (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
    · rw [Subgroup.closure_le]
      intro x hx
      rcases hx with rfl | rfl
      · exact Subgroup.subset_closure (Set.mem_insert _ _)
      · rw [hv']
        exact Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_insert _ _))
          (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
