import OMAStatements.S_arxiv_2202_09920
import Mathlib

open OMA.S_arxiv_2202_09920 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2202_09920.main := by
  have hd2 : ∀ P Q : EuclideanSpace ℝ (Fin 2),
      dist P Q = Real.sqrt ((P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2) := by
    intro P Q
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  have hsq : ∀ P Q : EuclideanSpace ℝ (Fin 2),
      dist P Q ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 := by
    intro P Q
    rw [hd2, Real.sq_sqrt (by positivity)]
  have hS : ∀ A B C D : EuclideanSpace ℝ (Fin 2),
      (A 0 * B 1 - B 0 * A 1) + (B 0 * C 1 - C 0 * B 1) + (C 0 * D 1 - D 0 * C 1)
        + (D 0 * A 1 - A 0 * D 1) = (C 0 - A 0) * (D 1 - B 1) - (C 1 - A 1) * (D 0 - B 0) := by
    intro A B C D; ring
  -- core inequality data
  have core : ∀ (d : ℝ) (A B C D : EuclideanSpace ℝ (Fin 2)), DiamLe A B C D d →
      0 ≤ d ∧ ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) ≤ d ^ 2 ∧
        ((D 0 - B 0) ^ 2 + (D 1 - B 1) ^ 2) ≤ d ^ 2 := by
    intro d A B C D h
    obtain ⟨-, hAC, -, -, hBD, -⟩ := h
    have hd0 : 0 ≤ d := le_trans dist_nonneg hAC
    refine ⟨hd0, ?_, ?_⟩
    · have := hsq C A
      rw [dist_comm] at hAC
      nlinarith [dist_nonneg (x := C) (y := A)]
    · have := hsq D B
      rw [dist_comm] at hBD
      nlinarith [dist_nonneg (x := D) (y := B)]
  refine ⟨?_, ?_, ?_⟩
  · intro d A B C D h
    obtain ⟨hd0, hp, hq⟩ := core d A B C D h
    unfold quadArea
    rw [hS, div_le_div_iff_of_pos_right (by norm_num)]
    set u0 := C 0 - A 0; set u1 := C 1 - A 1; set v0 := D 0 - B 0; set v1 := D 1 - B 1
    have hlag : (u0 * v1 - u1 * v0) ^ 2 ≤ (d ^ 2) ^ 2 := by
      have e : (u0 * v1 - u1 * v0) ^ 2 + (u0 * v0 + u1 * v1) ^ 2 =
          (u0 ^ 2 + u1 ^ 2) * (v0 ^ 2 + v1 ^ 2) := by ring
      have := mul_le_mul hp hq (by positivity) (by positivity)
      nlinarith [sq_nonneg (u0 * v0 + u1 * v1)]
    have := abs_le_of_sq_le_sq hlag (by positivity)
    linarith
  · intro d hd
    have hle : ∀ x : ℝ, x ≤ d ^ 2 → Real.sqrt x ≤ d := by
      intro x h
      rw [show d = Real.sqrt (d ^ 2) from (Real.sqrt_sq hd.le).symm]
      exact Real.sqrt_le_sqrt h
    refine ⟨!₂[d / 2, 0], !₂[0, d / 2], !₂[-(d / 2), 0], !₂[0, -(d / 2)], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [LeftTurn]; simp; nlinarith
    · simp only [LeftTurn]; simp; nlinarith
    · simp only [LeftTurn]; simp; nlinarith
    · simp only [LeftTurn]; simp; nlinarith
    · simp only [DiamLe, hd2]
      refine ⟨hle _ ?_, hle _ ?_, hle _ ?_, hle _ ?_, hle _ ?_, hle _ ?_⟩ <;> simp <;> nlinarith
    · rw [hd2]
      simp
      rw [Real.sqrt_sq hd.le]
    · simp only [quadArea]
      simp
      rw [abs_of_pos (by positivity)]
      ring
  · intro d A B C D h harea
    obtain ⟨hd0, hp, hq⟩ := core d A B C D h
    unfold quadArea at harea
    rw [hS] at harea
    set u0 := C 0 - A 0 with hu0; set u1 := C 1 - A 1 with hu1
    set v0 := D 0 - B 0 with hv0; set v1 := D 1 - B 1 with hv1
    have habs : |u0 * v1 - u1 * v0| = d ^ 2 := by linarith
    have hsq2 : (u0 * v1 - u1 * v0) ^ 2 = (d ^ 2) ^ 2 := by rw [← sq_abs, habs]
    have e : (u0 * v1 - u1 * v0) ^ 2 + (u0 * v0 + u1 * v1) ^ 2 =
        (u0 ^ 2 + u1 ^ 2) * (v0 ^ 2 + v1 ^ 2) := by ring
    have hpq : (u0 ^ 2 + u1 ^ 2) * (v0 ^ 2 + v1 ^ 2) ≤ d ^ 2 * d ^ 2 :=
      mul_le_mul hp hq (by positivity) (by positivity)
    set P := u0 ^ 2 + u1 ^ 2 with hP
    set Q := v0 ^ 2 + v1 ^ 2 with hQ
    set S := u0 * v1 - u1 * v0 with hSdef
    set T := u0 * v0 + u1 * v1 with hT
    have hT2 : T ^ 2 ≤ 0 := by nlinarith only [e, hsq2, hpq]
    have hdot : T = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (le_antisymm hT2 (sq_nonneg _))
    have hPQ : P * Q = d ^ 2 * d ^ 2 := by rw [← e, hdot, hsq2]; ring
    have hP0 : 0 ≤ P := by positivity
    have hQ0 : 0 ≤ Q := by positivity
    have hp' : P = d ^ 2 := by
      rcases eq_or_lt_of_le hd0 with h0 | h0
      · subst h0; simp at hp ⊢; linarith
      · have hdpos : 0 < d ^ 2 := by positivity
        have : d ^ 2 * d ^ 2 ≤ P * d ^ 2 := by
          rw [← hPQ]; exact mul_le_mul_of_nonneg_left hq hP0
        have := le_of_mul_le_mul_right this hdpos
        linarith
    have hq' : Q = d ^ 2 := by
      rcases eq_or_lt_of_le hd0 with h0 | h0
      · subst h0; simp at hq ⊢; linarith
      · have hdpos : 0 < d ^ 2 := by positivity
        have : d ^ 2 * d ^ 2 ≤ d ^ 2 * Q := by
          rw [← hPQ]; exact mul_le_mul_of_nonneg_right hp hQ0
        have := le_of_mul_le_mul_left this hdpos
        linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [dist_comm, hd2, ← hu0, ← hu1, ← hP, hp', Real.sqrt_sq hd0]
    · rw [dist_comm, hd2, ← hv0, ← hv1, ← hQ, hq', Real.sqrt_sq hd0]
    · simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply, RCLike.inner_apply,
        conj_trivial]
      rw [← hu0, ← hu1, ← hv0, ← hv1]
      linarith only [hdot, hT]
