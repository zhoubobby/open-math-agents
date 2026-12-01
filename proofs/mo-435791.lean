import OMAStatements.S_mo_435791
import Mathlib

open OMA.S_mo_435791

theorem OMA.solution : type_of% @OMA.S_mo_435791.main := by
  refine ⟨?_, ?_⟩
  · intro n z hz
    have hzz : entryConj n z * z = 1 := mul_eq_one_comm.mp hz
    have hcc : entryConj n (entryConj n z) = z := by
      ext i j; simp [entryConj]
    let A : Matrix (Fin n) (Fin n) ℂ := 1 + entryConj n z
    let B : Matrix (Fin n) (Fin n) ℂ := Complex.I • (1 - entryConj n z)
    have hA : entryConj n A = A * z := by
      simp only [A, map_add, map_one, hcc, add_mul, one_mul, hzz]
      exact add_comm _ _
    have hB : entryConj n B = B * z := by
      have h1 : entryConj n B = (-Complex.I) • (1 - z) := by
        ext i j
        simp only [B, entryConj, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
          Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, map_mul, map_sub, Complex.conj_I,
          Complex.conj_conj]
        split_ifs <;> simp
      have h2 : B * z = Complex.I • (z - 1) := by
        simp only [B, Matrix.smul_mul, sub_mul, one_mul, hzz]
      rw [h1, h2]
      ext i j
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    have hR : ∀ s : Finset (Fin n), rowCandidate z s = Matrix.of fun i j =>
        if i ∈ s then A i j else B i j := by
      intro s; ext i j; simp [rowCandidate, A, B]
    have hid : ∀ s : Finset (Fin n), entryConj n (rowCandidate z s) = rowCandidate z s * z := by
      intro s
      ext i j
      have eA := congrFun (congrFun hA i) j
      have eB := congrFun (congrFun hB i) j
      rw [hR s]
      simp only [entryConj, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        Matrix.mul_apply] at eA eB ⊢
      split_ifs with hi
      · exact eA
      · exact eB
    -- some row choice is invertible
    have hsum : (2 : ℂ) ^ n = ∑ s : Finset (Fin n),
        (∏ i, (if i ∈ s then (1 : ℂ) else -Complex.I)) * (rowCandidate z s).det := by
      have e2 : A + (-Complex.I) • B = (2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        simp only [A, B, smul_smul]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
        ring_nf
        simp [Complex.I_sq]
        ring
      have hdet : (A + (-Complex.I) • B).det = (2 : ℂ) ^ n := by
        rw [e2, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
      rw [← hdet]
      have key := (Matrix.detRowAlternating (R := ℂ) (n := Fin n)).toMultilinearMap.map_add_univ
        A ((-Complex.I) • B)
      change Matrix.det (A + (-Complex.I) • B) = ∑ s : Finset (Fin n),
        Matrix.det (s.piecewise A ((-Complex.I) • B)) at key
      rw [key]
      refine Finset.sum_congr rfl fun s _ => ?_
      have : s.piecewise A ((-Complex.I) • B) = Matrix.of fun i j =>
          (if i ∈ s then (1 : ℂ) else -Complex.I) * rowCandidate z s i j := by
        ext i j
        rw [hR s]
        by_cases hi : i ∈ s <;> simp [hi, Finset.piecewise]
      rw [this, Matrix.det_mul_column]
    by_contra hcon
    push Not at hcon
    have hall : ∀ s : Finset (Fin n), (rowCandidate z s).det = 0 := by
      intro s
      by_contra hne
      exact hcon s hne (hid s)
    rw [Finset.sum_eq_zero (fun s _ => by rw [hall s, mul_zero])] at hsum
    exact pow_ne_zero n two_ne_zero hsum
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [rowCandidate, entryConj]
