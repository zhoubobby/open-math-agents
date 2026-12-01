import OMAStatements.S_mo_436138
import Mathlib

open OMA.S_mo_436138 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_436138.main := by
  rintro ⟨a, b⟩ hmin ⟨c, d⟩
  have hp0 : ∀ x y, 0 ≤ p x y := fun x y => by unfold p; positivity
  -- restrictions to lines through (a, b)
  have hx : IsLocalMin (fun t : ℝ => p (a + t) b) 0 := by
    have hc : ContinuousAt (fun t : ℝ => ((a + t, b) : ℝ × ℝ)) 0 := by fun_prop
    have hm' : IsLocalMin (fun w : ℝ × ℝ => p w.1 w.2) ((fun t : ℝ => ((a + t, b) : ℝ × ℝ)) 0) := by
      simpa using hmin
    have := IsLocalMin.comp_continuous (g := fun t : ℝ => ((a + t, b) : ℝ × ℝ)) (b := 0) hm' hc
    simpa [Function.comp_def] using this
  have hy : IsLocalMin (fun t : ℝ => p a (b + t)) 0 := by
    have hc : ContinuousAt (fun t : ℝ => ((a, b + t) : ℝ × ℝ)) 0 := by fun_prop
    have hm' : IsLocalMin (fun w : ℝ × ℝ => p w.1 w.2) ((fun t : ℝ => ((a, b + t) : ℝ × ℝ)) 0) := by
      simpa using hmin
    have := IsLocalMin.comp_continuous (g := fun t : ℝ => ((a, b + t) : ℝ × ℝ)) (b := 0) hm' hc
    simpa [Function.comp_def] using this
  have dx : HasDerivAt (fun t : ℝ => p (a + t) b) (4 * a * (a ^ 2 - 1) + 8 * a * b ^ 2) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => a + t) 1 0 := (hasDerivAt_id 0).const_add a
    have h := ((((h1.pow 2).sub_const 1).pow 2).add (((h1.pow 2).const_mul 4).mul_const (b ^ 2))).add_const (b ^ 4)
    have e : (fun t : ℝ => p (a + t) b) =
        fun t => ((a + t) ^ 2 - 1) ^ 2 + 4 * (a + t) ^ 2 * b ^ 2 + b ^ 4 := by
      funext t; simp [p]
    rw [e]
    exact h.congr_deriv (by simp; ring)
  have dy : HasDerivAt (fun t : ℝ => p a (b + t)) (8 * a ^ 2 * b + 4 * b ^ 3) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => b + t) 1 0 := (hasDerivAt_id 0).const_add b
    have h := (((h1.pow 2).const_mul (4 * a ^ 2)).add (h1.pow 4)).const_add ((a ^ 2 - 1) ^ 2)
    have e : (fun t : ℝ => p a (b + t)) =
        fun t => (a ^ 2 - 1) ^ 2 + (4 * a ^ 2 * (b + t) ^ 2 + (b + t) ^ 4) := by
      funext t; simp [p]; ring
    rw [e]
    exact h.congr_deriv (by simp; ring)
  have ex := hx.hasDerivAt_eq_zero dx
  have ey := hy.hasDerivAt_eq_zero dy
  have hb : b = 0 := by
    by_contra hb
    have : 0 < 2 * a ^ 2 + b ^ 2 := by positivity
    have : b * (2 * a ^ 2 + b ^ 2) = 0 := by linear_combination ey / 4
    rcases mul_eq_zero.mp this with h | h
    · exact hb h
    · linarith
  subst hb
  have ha : a * (a ^ 2 - 1) = 0 := by linear_combination ex / 4
  rcases mul_eq_zero.mp ha with h | h
  · -- (0,0) is not a local minimum
    subst h
    exfalso
    have hl : IsLocalMin (fun t : ℝ => p (0 + t) 0) 0 := hx
    rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hl
    obtain ⟨ε, hε, hball⟩ := hl
    set t := min (ε / 2) (1 / 2) with ht
    have ht0 : 0 < t := lt_min (by linarith) (by norm_num)
    have ht1 : t ≤ 1 / 2 := min_le_right _ _
    have htε : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have := hball (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htε)
    simp only [p, zero_add] at this
    norm_num at this
    have h2 : 0 < t ^ 2 := by positivity
    have h3 : t ^ 2 ≤ 1 / 4 := by nlinarith
    rw [abs_of_neg (by linarith : t ^ 2 - 1 < 0)] at this
    linarith
  · have : p a 0 = 0 := by
      unfold p
      have : a ^ 2 = 1 := by linarith
      rw [this]; ring
    rw [this]
    exact hp0 c d
