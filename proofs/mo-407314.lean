import OMAStatements.S_mo_407314
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407314.main) := by
  rintro ⟨N, hN, C, hC, hbound⟩
  let e1 : Fin 2 → ℝ := ![1, 0]
  let e2 : Fin 2 → ℝ := ![0, 1]
  have he1 : e1 ≠ 0 := by
    intro h; have := congrFun h 0; simp [e1] at this
  let x : {x : Fin 2 → ℝ // x ≠ 0} := ⟨e1, he1⟩
  have hfd : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (v η : Fin 2 → ℝ),
      fderiv ℝ (fun z : Fin 2 → ℝ => Matrix.mulVec M z) v η = Matrix.mulVec M η := by
    intro M v η
    have : (fun z : Fin 2 → ℝ => Matrix.mulVec M z) =
        ⇑(LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)) := by
      funext z; rfl
    rw [this, ContinuousLinearMap.fderiv]
    rfl
  have hpos : 0 < N x e1 := by
    rcases (apply_nonneg (N x) e1).lt_or_eq with h | h
    · exact h
    · exact absurd (hN x e1 h.symm) he1
  have key : ∀ t : ℝ, |t| * N x e1 ≤ (C + 1) * N x e2 := by
    intro t
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, t; 0, 1]
    let g : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero M (by simp [M, Matrix.det_fin_two])
    have hgx : x.1 = Matrix.mulVec g.1 x.1 := by
      funext i; fin_cases i <;> simp [x, e1, g, M, Matrix.GeneralLinearGroup.mkOfDetNeZero,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hb := hbound g x x hgx e2
    rw [hfd] at hb
    have hge : Matrix.mulVec g.1 e2 = t • e1 + e2 := by
      funext i; fin_cases i <;> simp [e1, e2, g, M, Matrix.GeneralLinearGroup.mkOfDetNeZero,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hge] at hb
    have htri : N x (t • e1) ≤ N x (t • e1 + e2) + N x e2 := by
      have := map_add_le_add (N x) (t • e1 + e2) (-e2)
      rw [map_neg_eq_map, add_neg_cancel_right] at this
      exact this
    rw [map_smul_eq_mul, Real.norm_eq_abs] at htri
    linarith
  have h1 := key ((C + 1) * N x e2 / N x e1 + 1)
  have hn2 : 0 ≤ N x e2 := apply_nonneg _ _
  have hge0 : 0 ≤ (C + 1) * N x e2 / N x e1 + 1 := by positivity
  rw [abs_of_nonneg hge0, add_mul, div_mul_cancel₀ _ hpos.ne'] at h1
  linarith
