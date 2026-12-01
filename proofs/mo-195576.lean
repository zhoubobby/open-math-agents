import OMAStatements.S_mo_195576
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_195576.main := by
  have hcen : ∀ g ∈ Subgroup.center (GL (Fin 2) (ZMod 3)), Matrix.GeneralLinearGroup.det g = 1 := by
    intro g hg
    obtain ⟨a, ha⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hg
    have hdet : (Matrix.GeneralLinearGroup.det g : ZMod 3) = a * a := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, ← ha, Matrix.det_fin_two]
      simp
    apply Units.ext
    rw [hdet, Units.val_one]
    have hu := (Matrix.GeneralLinearGroup.det g).isUnit
    rw [hdet] at hu
    revert hu
    generalize a = b
    fin_cases b <;> decide
  let φ := QuotientGroup.lift (Subgroup.center (GL (Fin 2) (ZMod 3)))
    (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := ZMod 3)) (fun g hg => hcen g hg)
  intro htop
  have hker := Abelianization.commutator_subset_ker φ
  rw [htop] at hker
  let D : GL (Fin 2) (ZMod 3) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, 2]
    (by rw [Matrix.det_fin_two]; decide)
  have hD : D ∈ (⊤ : Subgroup (GL (Fin 2) (ZMod 3))) := Subgroup.mem_top _
  have h1 := hker (Subgroup.mem_top (QuotientGroup.mk D))
  rw [MonoidHom.mem_ker] at h1
  have h2 : φ (QuotientGroup.mk D) = Matrix.GeneralLinearGroup.det D := QuotientGroup.lift_mk _ _ _
  rw [h2] at h1
  have h3 := congrArg Units.val h1
  rw [Matrix.GeneralLinearGroup.val_det_apply] at h3
  simp [D, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.det_fin_two] at h3
  revert h3
  decide
