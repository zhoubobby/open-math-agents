import OMAStatements.S_arxiv_1901_04855
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_04855.main := by
  intro δ hδ hδ1
  let bm : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2 - δ / 2, 1 / 2, by linarith, by linarith⟩
  let bp : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, 1 / 2 + δ, by norm_num, by linarith⟩
  have hbd : ∀ (f : ℝ → ℝ), (∀ n : ℕ, ContDiff ℝ n f) → HasCompactSupport f →
      ∀ j : ℕ, ∃ B : ℝ, ∀ x, |iteratedDeriv j f x| ≤ B := by
    intro f hf hs j
    have hc : Continuous (iteratedFDeriv ℝ j f) := (hf j).continuous_iteratedFDeriv le_rfl
    have hs' : HasCompactSupport (iteratedFDeriv ℝ j f) := hs.iteratedFDeriv j
    obtain ⟨B, hB⟩ := hc.bounded_above_of_compact_support hs'
    refine ⟨B, fun x => ?_⟩
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hB x
  refine ⟨bp, bm, fun n => bp.contDiff, fun n => bm.contDiff, bp.hasCompactSupport,
    bm.hasCompactSupport, hbd bp (fun n => bp.contDiff) bp.hasCompactSupport,
    hbd bm (fun n => bm.contDiff) bm.hasCompactSupport, fun x => ⟨?_, ?_, ?_, ?_⟩⟩
  · by_cases hx : x ∈ Set.Icc δ (1 - δ)
    · rw [Set.indicator_of_mem hx]
      apply le_of_eq
      symm
      apply bm.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      obtain ⟨h1, h2⟩ := hx
      show _ ∧ _
      constructor <;> simp only [bm] <;> linarith
    · rw [Set.indicator_of_notMem hx]
      exact bm.nonneg
  · by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      exact bm.le_one
    · rw [Set.indicator_of_notMem hx]
      apply le_of_eq
      apply bm.zero_of_le_dist
      rw [Real.dist_eq]
      simp only [Set.mem_Icc, not_and_or, not_le] at hx
      show 1 / 2 ≤ _
      rcases hx with h | h
      · rw [abs_of_neg (by linarith)]
        linarith
      · rw [abs_of_pos (by linarith)]
        linarith
  · by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      apply le_of_eq
      symm
      apply bp.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      obtain ⟨h1, h2⟩ := hx
      show _ ∧ _
      constructor <;> simp only [bp] <;> linarith
    · rw [Set.indicator_of_notMem hx]
      exact bp.nonneg
  · by_cases hx : x ∈ Set.Icc (-δ) (1 + δ)
    · rw [Set.indicator_of_mem hx]
      exact bp.le_one
    · rw [Set.indicator_of_notMem hx]
      apply le_of_eq
      apply bp.zero_of_le_dist
      rw [Real.dist_eq]
      simp only [Set.mem_Icc, not_and_or, not_le] at hx
      show 1 / 2 + δ ≤ _
      rcases hx with h | h
      · rw [abs_of_neg (by linarith)]
        linarith
      · rw [abs_of_pos (by linarith)]
        linarith
