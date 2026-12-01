import OMAStatements.S_arxiv_2502_16673
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_16673.main := by
  intro ψ γ hψ hlim hmono ζ
  have hab : γ (ζ - 1) ≤ γ (ζ + 1) := hmono (by linarith)
  have h1 : ∀ᶠ η in 𝓝[≠] (0 : ℝ), ψ (γ (ζ - 1)) η < ζ :=
    hlim (ζ - 1) (Iio_mem_nhds (by linarith))
  have h2 : ∀ᶠ η in 𝓝[≠] (0 : ℝ), ζ < ψ (γ (ζ + 1)) η :=
    hlim (ζ + 1) (Ioi_mem_nhds (by linarith))
  have h12 := h1.and h2
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h12
  obtain ⟨ε, hε, hP⟩ := h12
  let ηs : ℕ → ℝ := fun t => ε / ((t + 2 : ℕ) : ℝ)
  have hηpos : ∀ t, 0 < ηs t := fun t => by positivity
  have hηlt : ∀ t, ηs t < ε := by
    intro t
    show ε / ((t + 2 : ℕ) : ℝ) < ε
    rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℝ) < ((t + 2 : ℕ) : ℝ) := by norm_cast; omega
    nlinarith
  have hex : ∀ t : ℕ, ∃ c ∈ Set.Icc (γ (ζ - 1)) (γ (ζ + 1)), ψ c (ηs t) = ζ := by
    intro t
    have hη0 : ηs t ≠ 0 := (hηpos t).ne'
    have hd : dist (ηs t) 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (hηpos t)]; exact hηlt t
    obtain ⟨ha, hb⟩ := hP hd hη0
    have hcont : ContinuousOn (fun g => ψ g (ηs t)) (Set.Icc (γ (ζ - 1)) (γ (ζ + 1))) := by
      have := hψ.comp (s := Set.Icc (γ (ζ - 1)) (γ (ζ + 1)))
        (Continuous.continuousOn (continuous_id.prodMk continuous_const))
        (fun g _ => (⟨Set.mem_univ g, hη0⟩ : (id g, ηs t) ∈ Set.univ ×ˢ ({0}ᶜ : Set ℝ)))
      exact this
    have := intermediate_value_Icc hab hcont ⟨ha.le, hb.le⟩
    obtain ⟨c, hc, hcz⟩ := this
    exact ⟨c, hc, hcz⟩
  choose γs hγs hγz using hex
  refine ⟨γs, ηs, ⟨|γ (ζ - 1)| + |γ (ζ + 1)|, fun t => ?_⟩, fun t => (hηpos t).ne', ?_, hγz⟩
  · obtain ⟨hl, hu⟩ := hγs t
    rw [abs_le]
    constructor <;> cases abs_cases (γ (ζ - 1)) <;> cases abs_cases (γ (ζ + 1)) <;> linarith
  · exact (tendsto_const_div_atTop_nhds_zero_nat ε).comp (tendsto_add_atTop_nat 2)
