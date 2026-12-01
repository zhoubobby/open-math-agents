import OMAStatements.S_arxiv_2306_01537
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_01537.main := by
  intro n p α hp hp1 hpα hα1
  have hq : 0 < 1 - p := by linarith
  have h1α : 0 < 1 - α := by linarith
  have hαpos : 0 < α := by linarith
  set r := (1 - α) * p / (α * (1 - p)) with hr
  set t := α * (1 - p) / ((1 - α) * p) with ht
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by
    rw [hr, div_lt_one (by positivity)]
    nlinarith
  have ht0 : 0 < t := by positivity
  have hrt : r * t = 1 := by
    rw [hr, ht]; field_simp
  have hterm : ∀ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => α * (n : ℝ) < (k : ℝ)),
      (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) ≤
        r ^ (α * (n : ℝ)) * ((p * t) ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ)) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    have hge : 1 ≤ r ^ (α * (n : ℝ)) * t ^ k := by
      have ht' : t = r⁻¹ := by
        field_simp
        linarith [hrt]
      rw [ht', inv_pow, ← Real.rpow_natCast r k, ← div_eq_mul_inv, ← Real.rpow_sub hr0]
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1.le (by linarith [hk.2])
    have hnn : 0 ≤ (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by positivity
    calc (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)
        ≤ (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * (r ^ (α * (n : ℝ)) * t ^ k) :=
          le_mul_of_one_le_right hnn hge
      _ = r ^ (α * (n : ℝ)) * ((p * t) ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ)) := by
          rw [mul_pow]; ring
  calc ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => α * (n : ℝ) < (k : ℝ)),
        (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)
      ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => α * (n : ℝ) < (k : ℝ)),
          r ^ (α * (n : ℝ)) * ((p * t) ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ)) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ k ∈ Finset.range (n + 1),
          r ^ (α * (n : ℝ)) * ((p * t) ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro k _ _
        have : 0 < r ^ (α * (n : ℝ)) := Real.rpow_pos_of_pos hr0 _
        positivity
    _ = r ^ (α * (n : ℝ)) * (p * t + (1 - p)) ^ n := by
        rw [← Finset.mul_sum, add_pow]
    _ = r ^ (α * (n : ℝ)) * ((1 - p) + p * t) ^ n := by ring
