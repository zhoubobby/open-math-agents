import OMAStatements.S_mo_261818
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_261818.main := by
  intro x hx
  set φ := (1 + Real.sqrt 5) / 2 with hφ
  have hφgold : φ = Real.goldenRatio := rfl
  have hφpos : 1 < φ := by rw [hφgold]; exact Real.one_lt_goldenRatio
  have hφeq : φ = 1 + 1 / φ := by
    have h2 : φ ^ 2 = φ + 1 := by rw [hφgold]; exact Real.goldenRatio_sq
    field_simp
    nlinarith
  set y : ℕ → ℝ := fun n => (fun y : ℝ => 1 + 1 / y)^[n] x with hy
  have hrec : ∀ n, y (n + 1) = 1 + 1 / y n := by
    intro n; simp only [hy]; rw [Function.iterate_succ_apply']
  have hpos : ∀ n, 0 < y n := by
    intro n
    induction n with
    | zero => simpa [hy] using hx
    | succ n ih => rw [hrec]; positivity
  have hge1 : ∀ n, 1 ≤ y (n + 1) := by
    intro n; rw [hrec]; have := hpos n; have : 0 < 1 / y n := by positivity
    linarith
  have herr : ∀ n, |y (n + 2) - φ| ≤ |y (n + 1) - φ| * (1 / φ) := by
    intro n
    have hp1 := hpos (n + 1)
    have hg := hge1 n
    have e : y (n + 2) - φ = (φ - y (n + 1)) / (y (n + 1) * φ) := by
      rw [hrec (n + 1)]
      conv_lhs => rw [hφeq]
      field_simp
      ring
    rw [e, abs_div, abs_sub_comm, abs_of_pos (by positivity : 0 < y (n + 1) * φ)]
    rw [div_le_iff₀ (by positivity)]
    have : 0 ≤ |y (n + 1) - φ| := abs_nonneg _
    have : 0 < 1 / φ := by positivity
    have h3 : |y (n + 1) - φ| * (1 / φ) * (y (n + 1) * φ) = |y (n + 1) - φ| * y (n + 1) := by
      field_simp
    rw [h3]
    nlinarith
  have hgeo : ∀ n, |y (n + 1) - φ| ≤ |y 1 - φ| * (1 / φ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc |y (n + 1 + 1) - φ| ≤ |y (n + 1) - φ| * (1 / φ) := herr n
        _ ≤ |y 1 - φ| * (1 / φ) ^ n * (1 / φ) := by
            apply mul_le_mul_of_nonneg_right ih (by positivity)
        _ = |y 1 - φ| * (1 / φ) ^ (n + 1) := by ring
  have hlim : Tendsto (fun n => |y 1 - φ| * (1 / φ) ^ n) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / φ) (by positivity)
      (by rw [div_lt_one (by linarith)]; exact hφpos)
    simpa using this.const_mul (|y 1 - φ|)
  rw [← tendsto_add_atTop_iff_nat 1]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
  rw [Real.norm_eq_abs]
  exact hgeo n
