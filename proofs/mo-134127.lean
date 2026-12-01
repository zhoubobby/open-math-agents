import OMAStatements.S_mo_134127
import Mathlib

open OMA.S_mo_134127 in
theorem OMA.solution : type_of% @OMA.S_mo_134127.main := by
  have hJv : ∀ x : V, OMA.S_mo_134127.J.mulVec x = ![x 1, x 2, 0] := by
    intro x
    ext i
    fin_cases i <;> simp [OMA.S_mo_134127.J, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [hJv]
    constructor
    · rintro ⟨c, hc⟩
      have e0 := congrFun hc 0
      have e1 := congrFun hc 1
      have e2 := congrFun hc 2
      simp at e0 e1 e2
      by_cases hc0 : c = 0
      · subst hc0; simp at e0 e1; exact ⟨e0, e1⟩
      · have hx2 : x 2 = 0 := e2.resolve_left hc0
        have hx1 : x 1 = 0 := by
          have : c * x 1 = 0 := by rw [← e1, hx2]
          exact (mul_eq_zero.mp this).resolve_left hc0
        exact ⟨hx1, hx2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨0, ?_⟩
      ext i; fin_cases i <;> simp [h1, h2]
  · intro T h1 h2
    have e : ∀ i j, (T * OMA.S_mo_134127.J) i j = (OMA.S_mo_134127.J * T) i j :=
      fun i j => congrFun (congrFun h1 i) j
    have f : ∀ i j, (T * OMA.S_mo_134127.J.conjTranspose) i j =
        (OMA.S_mo_134127.J.conjTranspose * T) i j := fun i j => congrFun (congrFun h2 i) j
    have c10 : T 1 0 = 0 := by
      have h := e 0 0
      simp [OMA.S_mo_134127.J, Matrix.mul_apply, Fin.sum_univ_three] at h
      first | exact h | exact h.symm | linear_combination h | linear_combination -h
    have c20 : T 2 0 = 0 := by
      have h := e 1 0
      simp [OMA.S_mo_134127.J, Matrix.mul_apply, Fin.sum_univ_three] at h
      first | exact h | exact h.symm | linear_combination h | linear_combination -h
    have c11 : T 1 1 = T 0 0 := by
      have h := e 0 1
      simp [OMA.S_mo_134127.J, Matrix.mul_apply, Fin.sum_univ_three] at h
      first | exact h | exact h.symm | linear_combination h | linear_combination -h
    have c22 : T 2 2 = T 1 1 := by
      have h := e 1 2
      simp [OMA.S_mo_134127.J, Matrix.mul_apply, Fin.sum_univ_three] at h
      first | exact h | exact h.symm | linear_combination h | linear_combination -h
    have c01 : T 0 1 = 0 := by
      have h := f 0 0
      simp [OMA.S_mo_134127.J, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.conjTranspose_apply] at h
      first | exact h | exact h.symm | linear_combination h | linear_combination -h
    have c02 : T 0 2 = 0 := by
      have h := f 0 1
      simp [OMA.S_mo_134127.J, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.conjTranspose_apply] at h
      first | exact h | exact h.symm | linear_combination h | linear_combination -h
    have c12 : T 1 2 = T 0 1 := by
      have h := f 1 1
      simp [OMA.S_mo_134127.J, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.conjTranspose_apply] at h
      first | exact h | exact h.symm | linear_combination h | linear_combination -h
    have c21 : T 2 1 = T 1 0 := by
      have h := f 2 0
      simp [OMA.S_mo_134127.J, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.conjTranspose_apply] at h
      first | exact h | exact h.symm | linear_combination h | linear_combination -h
    refine ⟨T 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.one_apply, c10, c20, c01, c02, c12, c21, c11, c22]
  · refine ⟨LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 2), ?_, ?_, ?_⟩
    · constructor
      · intro x hx
        simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply]
        exact hx.2
      · intro h
        have : (Pi.single 1 1 : V) ∈ axis := h (by
          simp [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply, Pi.single_apply])
        simp [axis, Pi.single_apply] at this
    · constructor
      · exact Set.subset_univ _
      · intro h
        have := h (Set.mem_univ (Pi.single 2 1 : V))
        simp [LinearMap.mem_ker, LinearMap.proj_apply] at this
    · intro x _
      simp only [LinearMap.mem_ker, LinearMap.proj_apply]
      rw [hJv]
      simp
