import OMAStatements.S_mo_286824
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_286824.main := by
  refine ⟨fun x y => by simp, ?_⟩
  have hset : ∀ μ : ℝ, {y : ℝ | y ∈ Set.Icc 0 1 ∧ ∃ x ∈ Set.Icc (0 : ℝ) 1, x + y = μ} =
      Set.Icc (max 0 (μ - 1)) (min 1 μ) := by
    intro μ
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, x, ⟨hx0, hx1⟩, hxy⟩
      refine ⟨⟨h0, by linarith⟩, h1, by linarith⟩
    · rintro ⟨⟨h0, h1⟩, h2, h3⟩
      exact ⟨⟨h0, h2⟩, μ - y, ⟨by linarith, by linarith⟩, by ring⟩
  have hloc : ∀ μ ∈ Set.Ioo (0 : ℝ) 2, OMA.S_mo_286824.sliceDensity μ = 1 - |μ - 1| := by
    intro μ hμ
    obtain ⟨h0, h2⟩ := hμ
    unfold OMA.S_mo_286824.sliceDensity
    rw [hset]
    rcases le_total μ 1 with h | h
    · rw [max_eq_left (by linarith), min_eq_right h, MeasureTheory.Measure.real,
        Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), abs_of_nonpos (by linarith)]
      try ring
    · rw [max_eq_right (by linarith), min_eq_left h, MeasureTheory.Measure.real,
        Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), abs_of_nonneg (by linarith)]
      try ring
  intro hd
  have hev : (fun μ => 1 - OMA.S_mo_286824.sliceDensity μ) =ᶠ[𝓝 (1 : ℝ)] fun μ => |μ - 1| := by
    filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num)]
      with μ hμ
    rw [hloc μ hμ]; ring
  have h1 : DifferentiableAt ℝ (fun μ : ℝ => |μ - 1|) 1 :=
    ((differentiableAt_const 1).sub hd).congr_of_eventuallyEq hev.symm
  have h2 : DifferentiableAt ℝ (fun x : ℝ => |x + 1 - 1|) 0 := by
    have h1' : DifferentiableAt ℝ (fun μ : ℝ => |μ - 1|) ((fun x : ℝ => x + 1) 0) := by
      simpa using h1
    exact h1'.comp (0 : ℝ) ((differentiableAt_id).add_const (1 : ℝ))
  apply not_differentiableAt_abs_zero
  simpa using h2
