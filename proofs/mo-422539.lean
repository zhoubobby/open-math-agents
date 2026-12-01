import OMAStatements.S_mo_422539
import Mathlib

open MvPolynomial OMA.S_mo_422539

theorem OMA.solution : type_of% @OMA.S_mo_422539.main := by
  intro a
  have p1 : ∀ n, bind₁ (triangular a) (triangular a n) = X n := by
    intro n
    cases n with
    | zero => simp [triangular, bind₁_X_right]
    | succ n => simp [triangular, bind₁_X_right, bind₁_C_right, map_sub, map_mul, map_pow]
  refine ⟨p1, fun n => ?_, fun n => ?_, fun p => ?_⟩
  · cases n with
    | zero =>
      refine ⟨by simp [triangular, totalDegree_X], fun j hj => ?_, ?_⟩
      · simp [triangular, vars_X] at hj; omega
      · simpa [triangular] using isWeightedHomogeneous_X ℂ (fun j : ℕ => j + 1) 0
    | succ n =>
      refine ⟨?_, fun j hj => ?_, ?_⟩
      · simp only [triangular]
        refine le_trans (totalDegree_sub _ _) (max_le ?_ ?_)
        · refine le_trans (totalDegree_mul _ _) ?_
          rw [totalDegree_C, totalDegree_X_pow]; omega
        · rw [totalDegree_X]; omega
      · simp only [triangular] at hj
        classical
        have h1 := vars_sub_subset _ hj
        rw [Finset.mem_union] at h1
        rcases h1 with h | h
        · have h2 := vars_mul _ _ h
          rw [Finset.mem_union, vars_C] at h2
          rcases h2 with h | h
          · simp at h
          · have h3 := vars_pow _ _ h
            rw [vars_X] at h3
            simp at h3; omega
        · rw [vars_X] at h; simp at h; omega
      · simp only [triangular]
        apply IsWeightedHomogeneous.sub
        · apply IsWeightedHomogeneous.C_mul
          have := (isWeightedHomogeneous_X ℂ (fun j : ℕ => j + 1) 0).pow (n + 2)
          have e : (n + 2) • ((0 : ℕ) + 1) = n + 1 + 1 := by
            rw [zero_add, nsmul_one, Nat.cast_id]
          rw [e] at this
          exact this
        · exact isWeightedHomogeneous_X ℂ (fun j : ℕ => j + 1) (n + 1)
  · intro h
    have := congrArg (coeff (Finsupp.single (n + 1) 1)) h
    simp only [triangular, coeff_sub, coeff_C_mul, X_pow_eq_monomial, coeff_monomial, coeff_X,
      if_true] at this
    rw [if_neg] at this
    · norm_num at this
    · intro he
      have := congrArg (fun f => f 0) he
      simp at this
  · show bind₁ (triangular a) (bind₁ (triangular a) p) = p
    rw [bind₁_bind₁]
    have : (fun i => bind₁ (triangular a) (triangular a i)) = X := funext p1
    rw [this, bind₁_X_left]
    rfl
