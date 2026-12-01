import OMAStatements.S_mo_103625
import Mathlib

open Filter Topology OMA.S_mo_103625 in
theorem OMA.solution : type_of% @OMA.S_mo_103625.main := by
  have hbound : ∀ (n : ℤ) (u c : ℝ), c ≠ 0 → |u - c| < |c| / 2 →
      |u * (2 : ℝ) ^ n - c| < |c| / 2 → -1 ≤ n ∧ n ≤ 1 := by
    intro n u c hc h1 h2
    have hC : 0 < |c| := abs_pos.mpr hc
    have hp : (0 : ℝ) < 2 ^ n := zpow_pos (by norm_num) n
    have a1 := abs_sub_abs_le_abs_sub u c
    have a2 := abs_sub_abs_le_abs_sub c u
    have a3 := abs_sub_abs_le_abs_sub (u * 2 ^ n) c
    have a4 := abs_sub_abs_le_abs_sub c (u * 2 ^ n)
    rw [abs_sub_comm] at a2 a4
    rw [abs_mul, abs_of_pos hp] at a3 a4
    constructor
    · by_contra hn
      push_neg at hn
      have : (2 : ℝ) ^ n ≤ 2 ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      norm_num at this
      nlinarith [abs_nonneg u]
    · by_contra hn
      push_neg at hn
      have : (2 : ℝ) ^ (2 : ℤ) ≤ 2 ^ n := zpow_le_zpow_right₀ (by norm_num) (by omega)
      norm_num at this
      nlinarith [abs_nonneg u]
  constructor
  · rintro ⟨a, b⟩ hp
    by_cases ha : a ≠ 0
    · refine ⟨{z | |z.1 - a| < |a| / 2}, IsOpen.mem_nhds (isOpen_lt
        (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const)
        (by simp only [Set.mem_setOf_eq, sub_self, abs_zero]; positivity), ?_⟩
      apply (Set.finite_Icc (-1 : ℤ) 1).subset
      rintro n ⟨z, hz, _, hFz⟩
      simp only [Set.mem_setOf_eq, F] at hz hFz
      rw [div_eq_mul_inv, ← zpow_neg] at hFz
      have := hbound (-n) z.1 a ha hz hFz
      exact ⟨by omega, by omega⟩
    · push_neg at ha
      have hb : b ≠ 0 := by
        intro hb; apply hp; rw [ha, hb]; rfl
      refine ⟨{z | |z.2 - b| < |b| / 2}, IsOpen.mem_nhds (isOpen_lt
        (continuous_abs.comp (continuous_snd.sub continuous_const)) continuous_const)
        (by simp only [Set.mem_setOf_eq, sub_self, abs_zero]; positivity), ?_⟩
      apply (Set.finite_Icc (-1 : ℤ) 1).subset
      rintro n ⟨z, hz, _, hFz⟩
      simp only [Set.mem_setOf_eq, F] at hz hFz
      rw [mul_comm] at hFz
      exact hbound n z.2 b hb hz hFz
  · refine ⟨(1, 0), (0, 1), by simp, by simp, fun U hU V hV => ?_⟩
    have hgeo : Tendsto (fun k : ℕ => (2 : ℝ) ^ (-(k : ℤ))) atTop (𝓝 0) := by
      have : (fun k : ℕ => (2 : ℝ) ^ (-(k : ℤ))) = fun k : ℕ => ((1 : ℝ) / 2) ^ k := by
        funext k; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      rw [this]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hz : Tendsto (fun k : ℕ => ((1 : ℝ), (2 : ℝ) ^ (-(k : ℤ)))) atTop (𝓝 (1, 0)) :=
      tendsto_const_nhds.prodMk_nhds hgeo
    have hFk : ∀ k : ℕ, F k ((1 : ℝ), (2 : ℝ) ^ (-(k : ℤ))) = ((2 : ℝ) ^ (-(k : ℤ)), 1) := by
      intro k
      simp only [F, Prod.mk.injEq]
      constructor
      · rw [zpow_neg, one_div]
      · rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ (by norm_num))]
    have hF : Tendsto (fun k : ℕ => F k ((1 : ℝ), (2 : ℝ) ^ (-(k : ℤ)))) atTop (𝓝 (0, 1)) := by
      simp only [hFk]
      exact hgeo.prodMk_nhds tendsto_const_nhds
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hz.eventually hU).and (hF.eventually hV))
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨((max N (a.toNat + 1) : ℕ) : ℤ), ⟨((1 : ℝ), (2 : ℝ) ^ (-((max N (a.toNat + 1) : ℕ) : ℤ))),
      (hN _ (le_max_left _ _)).1, by simp, (hN _ (le_max_left _ _)).2⟩, ?_⟩
    have := Int.self_le_toNat a
    omega
