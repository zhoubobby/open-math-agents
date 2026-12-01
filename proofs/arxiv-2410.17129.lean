import OMAStatements.S_arxiv_2410_17129
import Mathlib

open OMA.S_arxiv_2410_17129 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_17129.main := by
  intro n _
  have hBS : (PresentedGroup.of 0 : PresentedGroup (relBS n)) ^ n =
      PresentedGroup.of 1 * PresentedGroup.of 0 ^ n * (PresentedGroup.of 1)⁻¹ := by
    have h := PresentedGroup.one_of_mem (rels := relBS n) (Set.mem_singleton _)
    simp only [map_mul, map_pow, map_inv] at h
    exact mul_inv_eq_one.mp h
  have hDA : ((PresentedGroup.of 0 : PresentedGroup (relDA n)) * PresentedGroup.of 1) ^ n =
      (PresentedGroup.of 1 * PresentedGroup.of 0) ^ n := by
    have h := PresentedGroup.one_of_mem (rels := relDA n) (Set.mem_singleton _)
    simp only [map_mul, map_pow, map_inv] at h
    exact mul_inv_eq_one.mp h
  set x : PresentedGroup (relBS n) := PresentedGroup.of 0 with hx
  set t : PresentedGroup (relBS n) := PresentedGroup.of 1 with ht
  set a : PresentedGroup (relDA n) := PresentedGroup.of 0 with ha
  set b : PresentedGroup (relDA n) := PresentedGroup.of 1 with hb
  let φ : PresentedGroup (relDA n) →* PresentedGroup (relBS n) :=
    PresentedGroup.toGroup (f := ![x * t⁻¹, t]) (by
      intro r hr
      rw [relDA, Set.mem_singleton_iff] at hr
      subst hr
      simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [inv_mul_cancel_right, ← mul_assoc, conj_pow, ← hBS, mul_inv_cancel])
  let ψ : PresentedGroup (relBS n) →* PresentedGroup (relDA n) :=
    PresentedGroup.toGroup (f := ![a * b, b]) (by
      intro r hr
      rw [relBS, Set.mem_singleton_iff] at hr
      subst hr
      simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have : b * (a * b) ^ n * b⁻¹ = (b * a) ^ n := by
        rw [← conj_pow]; congr 1; group
      rw [this, hDA, mul_inv_cancel])
  have hφ0 : φ a = x * t⁻¹ := PresentedGroup.toGroup.of _
  have hφ1 : φ b = t := PresentedGroup.toGroup.of _
  have hψ0 : ψ x = a * b := PresentedGroup.toGroup.of _
  have hψ1 : ψ t = b := PresentedGroup.toGroup.of _
  have h1 : ψ.comp φ = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro i
    fin_cases i
    · show ψ (φ a) = a
      rw [hφ0, map_mul, map_inv, hψ0, hψ1, mul_inv_cancel_right]
    · show ψ (φ b) = b
      rw [hφ1, hψ1]
  have h2 : φ.comp ψ = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro i
    fin_cases i
    · show φ (ψ x) = x
      rw [hψ0, map_mul, hφ0, hφ1, inv_mul_cancel_right]
    · show φ (ψ t) = t
      rw [hψ1, hφ1]
  exact ⟨MonoidHom.toMulEquiv φ ψ h1 h2, hφ0, hφ1⟩
