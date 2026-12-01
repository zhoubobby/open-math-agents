import OMAStatements.S_mo_503640
import Mathlib

open OMA.S_mo_503640

theorem OMA.solution : type_of% @OMA.S_mo_503640.main := by
  refine ⟨?_, ?_⟩
  · rintro k V _ _ _ q ⟨v, hv⟩
    ext a
    simp only [Set.mem_univ, iff_true]
    show scalarUnit q a ∈ P q
    set c : k := (a : k) / q v with hc
    have hc0 : c ≠ 0 := div_ne_zero a.ne_zero hv
    have hw : q (c • v) ≠ 0 := by
      rw [QuadraticMap.map_smul]; exact mul_ne_zero (mul_ne_zero hc0 hc0) hv
    set u1 := (CliffordAlgebra.isUnit_ι_of_isUnit (Q := q) (isUnit_iff_ne_zero.mpr hw)).unit with hu1
    set u2 := (CliffordAlgebra.isUnit_ι_of_isUnit (Q := q) (isUnit_iff_ne_zero.mpr hv)).unit with hu2
    have h1 : u1 ∈ P q := Subgroup.subset_closure ⟨c • v, hw, rfl⟩
    have h2 : u2 ∈ P q := Subgroup.subset_closure ⟨v, hv, rfl⟩
    have heq : scalarUnit q a = u1 * u2 := by
      apply Units.ext
      simp only [scalarUnit, Units.coe_map, MonoidHom.coe_coe, Units.val_mul, hu1, hu2,
        IsUnit.unit_spec, map_smul, smul_mul_assoc, CliffordAlgebra.ι_sq_scalar]
      rw [Algebra.smul_def, ← map_mul, hc, div_mul_cancel₀ _ hv]
      rfl
    rw [heq]
    exact mul_mem h1 h2
  · refine ⟨ZMod 3, ZMod 3, inferInstance, inferInstance, inferInstance, 0, ?_, ?_, ?_⟩
    · refine ⟨by rw [ZMod.ringChar_zmod_n]; norm_num, ?_⟩
      decide
    · have hP : P (0 : QuadraticForm (ZMod 3) (ZMod 3)) = ⊥ := by
        rw [P, Subgroup.closure_eq_bot_iff]
        rintro u ⟨v, hv, -⟩
        exact absurd rfl hv
      have key : ∀ a : (ZMod 3)ˣ, a = 1 ∨ a = -1 := by decide
      have hone : scalarUnit (0 : QuadraticForm (ZMod 3) (ZMod 3)) 1 = 1 := map_one _
      intro a
      rcases key a with rfl | rfl
      · left; show scalarUnit _ 1 ∈ P _; rw [hone]; exact one_mem _
      · right; show scalarUnit _ (-(-1)) ∈ P _; rw [neg_neg, hone]; exact one_mem _
    · intro h
      have hm : (-1 : (ZMod 3)ˣ) ∈ kZero (0 : QuadraticForm (ZMod 3) (ZMod 3)) := by
        rw [h]; trivial
      have hP : P (0 : QuadraticForm (ZMod 3) (ZMod 3)) = ⊥ := by
        rw [P, Subgroup.closure_eq_bot_iff]
        rintro u ⟨v, hv, -⟩
        exact absurd rfl hv
      simp only [kZero, Set.mem_setOf_eq, hP, Subgroup.mem_bot] at hm
      have h2 := congrArg (fun u : (CliffordAlgebra (0 : QuadraticForm (ZMod 3) (ZMod 3)))ˣ =>
        ExteriorAlgebra.algebraMapInv (u : ExteriorAlgebra (ZMod 3) (ZMod 3))) hm
      simp [scalarUnit] at h2
      exact absurd h2 (by decide)
