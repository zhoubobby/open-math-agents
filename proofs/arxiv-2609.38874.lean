import OMAStatements.S_arxiv_2609_38874
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_38874.main := by
  have alg : ∀ (r a X D : ℝ), D ≠ 0 → a ≠ 0 → X ≠ 0 → r * a * X / D / a * (D / X) = r := by
    intro r a X D h1 h2 h3
    field_simp
  intro p q X B s r hp hq hX hXs hB hs hsr hrs
  have hs1 : 0 < s + 1 := by linarith
  have hD : 0 < 1 - (s + 1) * X := by
    have := (lt_div_iff₀ hs1).mp hXs
    linarith
  have hD1 : 1 - (s + 1) * X < 1 := by nlinarith
  have hr : 0 < r := by linarith
  have ha : 0 < 1 + B := by linarith
  set D := 1 - (s + 1) * X with hDdef
  set K := r * (1 + B) * X / D with hK
  set L0 := 1 / X - 1 - s with hL0
  set J00 := K * p * (1 + B)⁻¹ * L0 - K * ((1 + B) ^ 2)⁻¹ * (B * q) * L0 - K * (1 + B)⁻¹ - r
    with hJ00
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![J00, -(K * (1 + B)⁻¹ * s); 1, -1]
  have hpt0 : (![1, 1] : Fin 2 → ℝ) 0 = 1 := rfl
  have hpt1 : (![1, 1] : Fin 2 → ℝ) 1 = 1 := rfl
  have htr : J.trace = -(1 / ((1 + B) * (1 - (s + 1) * X))) *
        (B * q * r * (1 - (s + 1) * X) +
          r * (1 + B) * ((1 / r + 1 - p) * (1 - (s + 1) * X) + X)) := by
    simp only [J, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
    have hL0X : L0 = D / X := by
      rw [hL0, hDdef]; field_simp; ring
    rw [hJ00, hL0X, hK, ← hDdef]
    have hD' : D ≠ 0 := hD.ne'
    have hX' : X ≠ 0 := hX.ne'
    have hr' : r ≠ 0 := hr.ne'
    have ha' : 1 + B ≠ 0 := ha.ne'
    field_simp
    ring
  have hdet : J.det = r / ((1 + B) * (1 - (s + 1) * X)) *
        (B * q * (1 - (s + 1) * X) + (B + 1) * (1 - p * (1 - (s + 1) * X))) := by
    rw [Matrix.det_fin_two]
    simp only [J, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
    have hL0X : L0 = D / X := by
      rw [hL0, hDdef]; field_simp; ring
    rw [hJ00, hL0X, hK, ← hDdef]
    have hD' : D ≠ 0 := hD.ne'
    have hX' : X ≠ 0 := hX.ne'
    have hr' : r ≠ 0 := hr.ne'
    have ha' : 1 + B ≠ 0 := ha.ne'
    field_simp
    ring
  refine ⟨?_, J, ?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i
    · simp [OMA.S_arxiv_2609_38874.field]
      have hD' : 1 - (s + 1) * X ≠ 0 := by rw [← hDdef]; exact hD.ne'
      have hX' : X ≠ 0 := hX.ne'
      have ha' : 1 + B ≠ 0 := ha.ne'
      have e1 : X⁻¹ - 1 - s = (1 - (s + 1) * X) / X := by field_simp; ring
      have e : r * (1 + B) * X / (1 - (s + 1) * X) / (1 + B) * (X⁻¹ - 1 - s) = r := by
        rw [e1]
        exact alg _ _ _ _ hD' ha' hX'
      linarith [e]
    · simp [OMA.S_arxiv_2609_38874.field]
  · have hx : HasFDerivAt (fun v : Fin 2 → ℝ => v 0) (ContinuousLinearMap.proj 0) ![1, 1] :=
      hasFDerivAt_apply (𝕜 := ℝ) 0 _
    have hy : HasFDerivAt (fun v : Fin 2 → ℝ => v 1) (ContinuousLinearMap.proj 1) ![1, 1] :=
      hasFDerivAt_apply (𝕜 := ℝ) 1 _
    have hP := hx.rpow_const (p := p) (Or.inl (by simp))
    have hQ := hx.rpow_const (p := q) (Or.inl (by simp))
    have hden := (hQ.const_mul B).const_add 1
    have hne : (fun v : Fin 2 → ℝ => 1 + B * v 0 ^ q) ![1, 1] ≠ 0 := by
      simp; linarith
    have hinv := (hasDerivAt_inv hne).comp_hasFDerivAt (![1, 1] : Fin 2 → ℝ) hden
    have hlin := ((hasFDerivAt_const (1 / X) (![1, 1] : Fin 2 → ℝ)).sub hx).sub (hy.const_mul s)
    have h0 := (((hP.const_mul K).mul hinv).mul hlin).sub (hx.const_mul r)
    have h1 := hx.sub hy
    apply hasFDerivAt_pi''
    intro i
    fin_cases i
    · have hf : (fun v : Fin 2 → ℝ => OMA.S_arxiv_2609_38874.field p q X B s r v 0) =
          fun v => K * v 0 ^ p * (1 + B * v 0 ^ q)⁻¹ * (1 / X - v 0 - s * v 1) - r * v 0 := by
        funext v
        simp only [OMA.S_arxiv_2609_38874.field, Matrix.cons_val_zero]
        rw [hK, hDdef]
        ring
      simp only [Fin.zero_eta, Fin.isValue]
      rw [hf]
      clear hf htr hdet alg hpt0 hpt1 hXs hsr hrs hs1 hp hq hB hs hX hr ha hD hD1 h1 hP hQ hden hne hinv hlin hx hy
      convert h0 using 1
      all_goals try (funext v; simp [Function.comp_def]; done)
      all_goals try (ext w; simp [J, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hJ00, hL0]; ring; done)
    · have hf : (fun v : Fin 2 → ℝ => OMA.S_arxiv_2609_38874.field p q X B s r v 1) =
          fun v => v 0 - v 1 := by
        funext v
        simp [OMA.S_arxiv_2609_38874.field]
      simp only [Fin.mk_one, Fin.isValue]
      rw [hf]
      convert h1 using 1
      all_goals try (funext v; simp [Function.comp_def]; done)
      all_goals try (ext w; simp [J, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; done)
      all_goals try (ext w; simp [J, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring; done)
  · exact htr
  · exact hdet
  · intro hp1
    have hBq : 0 ≤ B * q * r * D := by positivity
    have hin : 0 < B * q * r * D + r * (1 + B) * ((1 / r + 1 - p) * D + X) := by
      have h1 : 0 < 1 / r := by positivity
      have h2 : 0 < (1 / r + 1 - p) * D := mul_pos (by linarith) hD
      have h3 : 0 < r * (1 + B) * ((1 / r + 1 - p) * D + X) := by positivity
      linarith
    have htneg : J.trace < 0 := by
      rw [htr, neg_mul]
      exact neg_neg_of_pos (mul_pos (by positivity) hin)
    have hdpos : 0 < J.det := by
      rw [hdet]
      have hpD : p * D < 1 := by nlinarith
      have : 0 < B * q * D + (B + 1) * (1 - p * D) := by
        have : 0 ≤ B * q * D := by positivity
        have : 0 < (B + 1) * (1 - p * D) := mul_pos (by linarith) (by linarith)
        linarith
      positivity
    refine ⟨htneg, hdpos, ?_⟩
    intro μ hμ
    have hre := congrArg Complex.re hμ
    have him := congrArg Complex.im hμ
    simp [sq, Complex.mul_re, Complex.mul_im] at hre him
    by_contra hcon
    push Not at hcon
    have hb : μ.im * (2 * μ.re - J.trace) = 0 := by linear_combination him
    have hpos2 : 0 < 2 * μ.re - J.trace := by linarith
    have hb0 : μ.im = 0 := by
      rcases mul_eq_zero.mp hb with h | h
      · exact h
      · linarith
    rw [hb0] at hre
    nlinarith
