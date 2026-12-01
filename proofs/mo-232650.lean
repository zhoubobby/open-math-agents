import OMAStatements.S_mo_232650
import Mathlib

open OMA.S_mo_232650 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_232650.main := by
  -- points (t, r/2) with t real tend to (0, r/2) as t tends to 0 from the right
  have hlim : ∀ r : ℝ, Tendsto (fun t : ℝ => (((t : ℂ), ((r / 2 : ℝ) : ℂ)) : ℂ × ℂ)) (𝓝[>] 0)
      (𝓝 ((0 : ℂ), ((r / 2 : ℝ) : ℂ))) := by
    intro r
    have h1 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    exact h1.prodMk_nhds tendsto_const_nhds
  have hball : ∀ r : ℝ, 0 < r → ∀ t : ℝ, 0 < t → t < r / 2 →
      (((t : ℂ), ((r / 2 : ℝ) : ℂ)) : ℂ × ℂ) ∈ Metric.ball (0 : ℂ × ℂ) r := by
    intro r hr t ht htr
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    rw [max_lt_iff, abs_of_pos ht, abs_of_pos (by linarith)]
    constructor <;> linarith
  have hS : ∀ t : ℝ, 0 < t → ∀ y : ℂ, ((t : ℂ), y) ∈ S := by
    intro t ht y
    left
    show (t : ℂ) ≠ 0
    exact_mod_cast ht.ne'
  have hnS : ∀ r : ℝ, 0 < r → ((0 : ℂ), ((r / 2 : ℝ) : ℂ)) ∉ S := by
    intro r hr h
    rcases h with h | h
    · exact h rfl
    · have h' : ((r / 2 : ℝ) : ℂ) = 0 := h
      have := Complex.ofReal_eq_zero.mp h'
      linarith
  have h0 : ((0 : ℂ), (0 : ℂ)) ∈ S := Or.inr rfl
  refine ⟨?_, ?_⟩
  · rintro ⟨U, Z, hU, hZ, hSUZ⟩
    have h0U : ((0 : ℂ), (0 : ℂ)) ∈ U := (hSUZ ▸ h0).1
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU _ h0U
    have h00 : ((0 : ℂ), (0 : ℂ)) = (0 : ℂ × ℂ) := rfl
    rw [h00] at hrU
    have hmemZ : ((0 : ℂ), ((r / 2 : ℝ) : ℂ)) ∈ Z := by
      apply hZ.mem_of_tendsto (hlim r)
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hSUZ ▸ hS t ht _).2
    have hmemU : ((0 : ℂ), ((r / 2 : ℝ) : ℂ)) ∈ U := by
      apply hrU
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
      simp only [norm_zero, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (by linarith)]
      rw [max_lt_iff]
      constructor <;> linarith
    exact hnS r hr (hSUZ ▸ ⟨hmemU, hmemZ⟩)
  · intro hlc
    obtain ⟨K, hK, -, hKc⟩ := local_compact_nhds (x := (⟨((0 : ℂ), (0 : ℂ)), h0⟩ : S))
      (n := Set.univ) Filter.univ_mem
    rw [mem_nhds_subtype] at hK
    obtain ⟨V, hV, hVK⟩ := hK
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
    have h00 : ((0 : ℂ), (0 : ℂ)) = (0 : ℂ × ℂ) := rfl
    simp only [h00] at hrV
    have hcl : IsClosed (Subtype.val '' K) := (hKc.image continuous_subtype_val).isClosed
    have hmem : ((0 : ℂ), ((r / 2 : ℝ) : ℂ)) ∈ Subtype.val '' K := by
      apply hcl.mem_of_tendsto (hlim r)
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < r / 2 :=
        nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
      filter_upwards [self_mem_nhdsWithin, hev] with t ht htr
      exact ⟨⟨_, hS t ht _⟩, hVK (hrV (hball r hr t ht htr)), rfl⟩
    obtain ⟨k, -, hk⟩ := hmem
    exact hnS r hr (hk ▸ k.2)
