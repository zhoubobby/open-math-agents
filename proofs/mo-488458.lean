import OMAStatements.S_mo_488458
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_488458.main := by
  intro f hf
  have hdiff : ∀ k : ℕ, Differentiable ℝ (iteratedDeriv k f) := fun k =>
    hf.differentiable_iteratedDeriv k (by
      exact_mod_cast (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top k)))
  let g : ℕ → ℝ → ℝ := fun n x => ∑ k ∈ Finset.range (n + 1),
    (Nat.stirlingSecond n k : ℝ) * x ^ k * iteratedDeriv k f x
  have hderiv : ∀ n x, deriv (g n) x = ∑ k ∈ Finset.range (n + 1),
      (Nat.stirlingSecond n k : ℝ) * ((k : ℝ) * x ^ (k - 1) * iteratedDeriv k f x +
        x ^ k * iteratedDeriv (k + 1) f x) := by
    intro n x
    apply HasDerivAt.deriv
    apply HasDerivAt.fun_sum
    intro k _
    have h1 : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
      rw [iteratedDeriv_succ]
      exact (hdiff k x).hasDerivAt
    have h2 := ((hasDerivAt_pow k x).mul h1).const_mul (Nat.stirlingSecond n k : ℝ)
    have e : (fun t : ℝ => (Nat.stirlingSecond n k : ℝ) * t ^ k * iteratedDeriv k f t) =
        fun t => (Nat.stirlingSecond n k : ℝ) * (t ^ k * iteratedDeriv k f t) := by
      funext t; ring
    have h3 : HasDerivAt (fun t : ℝ => (Nat.stirlingSecond n k : ℝ) * t ^ k * iteratedDeriv k f t)
        ((Nat.stirlingSecond n k : ℝ) * ((k : ℝ) * x ^ (k - 1) * iteratedDeriv k f x +
          x ^ k * iteratedDeriv (k + 1) f x)) x := by
      rw [e]
      exact h2.congr_deriv (by ring)
    exact h3
  have key : ∀ n, ((fun g : ℝ → ℝ => fun t : ℝ => t * deriv g t)^[n] f) = g n := by
    intro n
    induction n with
    | zero =>
      funext x
      simp [g, Nat.stirlingSecond_zero]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      funext x
      rw [hderiv n x]
      simp only [g]
      rw [Finset.sum_range_succ' _ (n + 1)]
      simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, add_zero,
        Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul]
      rw [Finset.mul_sum]
      have hA : ∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) * (Nat.stirlingSecond n (k + 1) : ℝ) *
            x ^ (k + 1) * iteratedDeriv (k + 1) f x =
          ∑ k ∈ Finset.range (n + 1), x * ((Nat.stirlingSecond n k : ℝ) * ((k : ℝ) * x ^ (k - 1) *
            iteratedDeriv k f x)) := by
        rw [Finset.sum_range_succ, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n),
          Finset.sum_range_succ' (fun k => x * ((Nat.stirlingSecond n k : ℝ) * ((k : ℝ) * x ^ (k - 1) *
            iteratedDeriv k f x)))]
        simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel]
        apply Finset.sum_congr rfl
        intro k _
        push_cast
        ring
      rw [← sub_eq_zero]
      have hB : ∑ k ∈ Finset.range (n + 1), x * ((Nat.stirlingSecond n k : ℝ) *
          ((k : ℝ) * x ^ (k - 1) * iteratedDeriv k f x + x ^ k * iteratedDeriv (k + 1) f x)) =
          ∑ k ∈ Finset.range (n + 1), x * ((Nat.stirlingSecond n k : ℝ) * ((k : ℝ) * x ^ (k - 1) *
            iteratedDeriv k f x)) +
          ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : ℝ) * x ^ (k + 1) *
            iteratedDeriv (k + 1) f x := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [hB, ← hA, ← Finset.sum_add_distrib, sub_eq_zero]
      apply Finset.sum_congr rfl
      intro k _
      push_cast
      ring
  intro n x
  rw [key n]
