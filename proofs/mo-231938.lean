import OMAStatements.S_mo_231938
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_231938.main := by
  intro n A
  constructor
  · intro hA
    have hoff : ∀ k l : Fin n, k ≠ l → A k l = 0 := by
      intro k l hkl
      let d : Fin n → ℂ := fun j => if j = l then -1 else 1
      have hD : Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin n) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
          Matrix.diagonal_mul_diagonal]
        rw [← Matrix.diagonal_one]
        congr 1
        funext j
        simp only [d, Pi.star_apply]
        split_ifs <;> simp
      have := congrFun (congrFun (hA _ hD) k) l
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at this
      simp only [d, if_pos rfl, if_neg hkl] at this
      linear_combination (-1/2 : ℂ) * this
    have hdiag : ∀ i j : Fin n, A i i = A j j := by
      intro i j
      let P := (Equiv.swap i j).permMatrix ℂ
      have hP : P ∈ Matrix.unitaryGroup (Fin n) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
          Matrix.permMatrix_one]
      have := congrFun (congrFun (hA P hP) i) j
      simp only [P, Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv,
        PEquiv.toMatrix_toPEquiv_mul, Matrix.submatrix_apply, id, Equiv.symm_swap,
        Equiv.swap_apply_right, Equiv.swap_apply_left] at this
      exact this
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      exact ⟨0, by ext i; exact i.elim0⟩
    · refine ⟨A ⟨0, hn⟩ ⟨0, hn⟩, ?_⟩
      ext k l
      rw [Matrix.scalar_apply, Matrix.diagonal_apply]
      split_ifs with h
      · subst h; exact hdiag k _
      · exact hoff k l h
  · rintro ⟨c, rfl⟩ U _
    exact (Matrix.scalar_commute c (fun r => Commute.all c r) U).eq
