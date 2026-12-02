import OMAStatements.S_oeis_a201227
import Mathlib

open Filter Topology OMA.S_oeis_a201227 in
theorem OMA.solution : type_of% @OMA.S_oeis_a201227.main := by
  set s := Real.sqrt 5 with hs
  have hs2 : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < s := by positivity
  set l : ℝ := 9 + 4 * s with hl
  set μ : ℝ := 9 - 4 * s with hμ
  have hlμ : l * μ = 1 := by rw [hl, hμ]; nlinarith
  have hl3 : l ^ 3 = 19 * l ^ 2 - 19 * l + 1 := by rw [hl]; nlinarith
  have hμ3 : μ ^ 3 = 19 * μ ^ 2 - 19 * μ + 1 := by rw [hμ]; nlinarith
  set α : ℝ := 6750 + 3375 * s
  set β : ℝ := 6750 - 3375 * s
  have P : ∀ n, (a (n + 1) : ℝ) = α * l ^ (n + 1) + β * μ ^ (n + 1) - 37125 ∧
      (a (n + 2) : ℝ) = α * l ^ (n + 2) + β * μ ^ (n + 2) - 37125 ∧
      (a (n + 3) : ℝ) = α * l ^ (n + 3) + β * μ ^ (n + 3) - 37125 := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · simp only [a]; push_cast; rw [hl, hμ]; nlinarith
      · simp only [a]; push_cast; rw [hl, hμ]; nlinarith
      · simp only [a]; push_cast; rw [hl, hμ]; nlinarith
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨h2, h3, ?_⟩
      have e : a (n + 1 + 3) = 19 * a (n + 3) - 19 * a (n + 2) + a (n + 1) := rfl
      rw [e]; push_cast; rw [h1, h2, h3]
      have : ∀ x : ℝ, x ^ 3 = 19 * x ^ 2 - 19 * x + 1 →
          x ^ (n + 1 + 3) = 19 * x ^ (n + 3) - 19 * x ^ (n + 2) + x ^ (n + 1) := by
        intro x hx
        have e1 : x ^ (n + 1 + 3) = x ^ (n + 1) * x ^ 3 := by rw [← pow_add]
        have e2 : x ^ (n + 3) = x ^ (n + 1) * x ^ 2 := by rw [← pow_add]
        have e3 : x ^ (n + 2) = x ^ (n + 1) * x := by rw [← pow_succ]
        rw [e1, e2, e3, hx]; ring
      rw [this l hl3, this μ hμ3]
      ring
  have hlpos : 1 < l := by rw [hl]; linarith
  have hα : 0 < α := by positivity
  set t : ℕ → ℝ := fun n => (l⁻¹) ^ n
  have ht : Tendsto t atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hlpos)
  have hμinv : μ = l⁻¹ := eq_inv_of_mul_eq_one_right hlμ
  have key : ∀ n, 1 ≤ n → (a (n + 1) : ℝ) / (a n : ℝ) =
      (α * l + β * μ * t n ^ 2 - 37125 * t n) / (α + β * t n ^ 2 - 37125 * t n) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    show (a (m + 2) : ℝ) / a (m + 1) = _
    rw [(P m).1, (P m).2.1, hμinv]
    have hln : l ^ (m + 1) ≠ 0 := pow_ne_zero _ (by linarith)
    have hp : (l⁻¹) ^ (m + 1) * l ^ (m + 1) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (by linarith), one_pow]
    rw [← div_div_div_cancel_right₀ hln]
    simp only [t]
    congr 1
    · rw [div_eq_iff hln]
      linear_combination (37125 - β * (l⁻¹) ^ (m + 2)) * hp
    · rw [div_eq_iff hln]
      linear_combination (37125 - β * (l⁻¹) ^ (m + 1)) * hp
  have hlim : Tendsto (fun n => (α * l + β * μ * t n ^ 2 - 37125 * t n) /
      (α + β * t n ^ 2 - 37125 * t n)) atTop (𝓝 ((α * l + β * μ * 0 ^ 2 - 37125 * 0) /
        (α + β * 0 ^ 2 - 37125 * 0))) := by
    apply Tendsto.div
    · exact ((tendsto_const_nhds.add ((ht.pow 2).const_mul _)).sub (ht.const_mul _))
    · exact ((tendsto_const_nhds.add ((ht.pow 2).const_mul _)).sub (ht.const_mul _))
    · simp; exact hα.ne'
  have hval : (α * l + β * μ * 0 ^ 2 - 37125 * 0) / (α + β * 0 ^ 2 - 37125 * 0) = 9 + 4 * s := by
    rw [show (α * l + β * μ * 0 ^ 2 - 37125 * 0) = α * l by ring,
      show (α + β * 0 ^ 2 - 37125 * 0) = α by ring, mul_div_cancel_left₀ _ hα.ne']
  rw [hval] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (key n hn).symm
