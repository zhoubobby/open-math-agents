import OMAStatements.S_mo_295243
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_295243.main := by
  intro n k A hn _ hrow
  have hdvd : (k : ℤ) ∣ A.det := by
    have h := Matrix.det_updateCol_sum A ⟨0, hn⟩ (fun _ => (1 : ℤ))
    have hcol : (fun r => ∑ i, (fun _ => (1 : ℤ)) i • A r i) = (k : ℤ) • (fun _ => (1 : ℤ)) := by
      funext r
      simp [hrow r]
    rw [hcol, Matrix.det_updateCol_smul] at h
    simp only [one_smul] at h
    exact ⟨_, h.symm⟩
  refine ⟨hdvd, fun hne => ?_⟩
  have := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hdvd)
  exact this
