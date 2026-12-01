import OMAStatements.S_mo_263670
import Mathlib

open Filter Topology Finset in
theorem OMA.solution : type_of% @OMA.S_mo_263670.main := by
  intro n u
  have split : ∀ (c h : ℝ), h ≠ 0 → h * Real.log (∑ j, Real.exp (u j / h)) =
      c + h * Real.log (∑ j, Real.exp ((u j - c) / h)) := by
    intro c h hh
    have e : ∑ j, Real.exp (u j / h) = Real.exp (c / h) * ∑ j, Real.exp ((u j - c) / h) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    have hS : 0 < ∑ j, Real.exp ((u j - c) / h) := sum_pos (fun j _ => Real.exp_pos _) univ_nonempty
    rw [e, Real.log_mul (Real.exp_pos _).ne' hS.ne', Real.log_exp]
    field_simp
  set M := univ.sup' univ_nonempty u with hM
  set m := univ.inf' univ_nonempty u with hm
  -- bounds on the normalized sums
  have bounds : ∀ (c h : ℝ), (∃ k, u k = c) → (∀ j, (u j - c) / h ≤ 0) →
      0 ≤ Real.log (∑ j, Real.exp ((u j - c) / h)) ∧
      Real.log (∑ j, Real.exp ((u j - c) / h)) ≤ Real.log (n + 1) := by
    intro c h ⟨k, hk⟩ hle
    have hS1 : 1 ≤ ∑ j, Real.exp ((u j - c) / h) := by
      have := single_le_sum (f := fun j => Real.exp ((u j - c) / h))
        (fun j _ => (Real.exp_pos _).le) (mem_univ k)
      simp only [hk, sub_self, zero_div, Real.exp_zero] at this
      exact this
    have hS2 : ∑ j, Real.exp ((u j - c) / h) ≤ n + 1 := by
      calc ∑ j, Real.exp ((u j - c) / h) ≤ ∑ _j : Fin (n + 1), (1 : ℝ) :=
            sum_le_sum (fun j _ => Real.exp_le_one_iff.mpr (hle j))
        _ = n + 1 := by simp
    exact ⟨Real.log_nonneg hS1, Real.log_le_log (by linarith) hS2⟩
  obtain ⟨kM, _, hkM⟩ := exists_mem_eq_sup' univ_nonempty u
  obtain ⟨km, _, hkm⟩ := exists_mem_eq_inf' univ_nonempty u
  have hleM : ∀ j, u j ≤ M := fun j => le_sup' u (mem_univ j)
  have hgem : ∀ j, m ≤ u j := fun j => inf'_le u (mem_univ j)
  refine ⟨fun h hh => split M h hh.ne', fun h hh => split m h hh.ne, ?_, ?_⟩
  · have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), h * Real.log (∑ j, Real.exp (u j / h)) =
        M + h * Real.log (∑ j, Real.exp ((u j - M) / h)) := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      exact split M h (ne_of_gt hh)
    apply Tendsto.congr' (EventuallyEq.symm hev)
    rw [show 𝓝 M = 𝓝 (M + 0) by rw [add_zero]]
    apply tendsto_const_nhds.add
    have hup : Tendsto (fun h : ℝ => h * Real.log (n + 1)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun h : ℝ => h * Real.log (n + 1)) (𝓝 0) (𝓝 (0 * Real.log (n + 1))) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    apply squeeze_zero' _ _ hup
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hh' : (0 : ℝ) < h := hh
      have := (bounds M h ⟨kM, hkM.symm⟩ (fun j => div_nonpos_of_nonpos_of_nonneg
        (by linarith [hleM j]) hh'.le)).1
      positivity
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hh' : (0 : ℝ) < h := hh
      have := (bounds M h ⟨kM, hkM.symm⟩ (fun j => div_nonpos_of_nonpos_of_nonneg
        (by linarith [hleM j]) hh'.le)).2
      exact mul_le_mul_of_nonneg_left this hh'.le
  · have hev : ∀ᶠ h in 𝓝[<] (0 : ℝ), h * Real.log (∑ j, Real.exp (u j / h)) =
        m + h * Real.log (∑ j, Real.exp ((u j - m) / h)) := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      exact split m h (ne_of_lt hh)
    apply Tendsto.congr' (EventuallyEq.symm hev)
    rw [show 𝓝 m = 𝓝 (m + 0) by rw [add_zero]]
    apply tendsto_const_nhds.add
    have hup : Tendsto (fun h : ℝ => -h * Real.log (n + 1)) (𝓝[<] 0) (𝓝 0) := by
      have : Tendsto (fun h : ℝ => -h * Real.log (n + 1)) (𝓝 0) (𝓝 (-0 * Real.log (n + 1))) :=
        ((continuous_neg).mul continuous_const).tendsto 0
      rw [neg_zero, zero_mul] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    apply squeeze_zero_norm' _ hup
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : h < 0 := hh
    have hb := bounds m h ⟨km, hkm.symm⟩ (fun j => div_nonpos_of_nonneg_of_nonpos
        (by linarith [hgem j]) hh'.le)
    rw [Real.norm_eq_abs, abs_mul, abs_of_neg hh', abs_of_nonneg hb.1]
    exact mul_le_mul_of_nonneg_left hb.2 (by linarith)
