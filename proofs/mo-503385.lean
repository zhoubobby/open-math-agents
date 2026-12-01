import OMAStatements.S_mo_503385
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_503385.main := by
  intro 𝕜 _ E _ _ x l hweak hnorm
  have hin : Tendsto (fun n => RCLike.re (inner 𝕜 l (x n))) atTop (𝓝 (RCLike.re (inner 𝕜 l l))) := by
    have := hweak (innerSL 𝕜 l)
    simp only [innerSL_apply_apply] at this
    exact (RCLike.continuous_re.tendsto _).comp this
  have hsq : Tendsto (fun n => ‖x n - l‖ ^ 2) atTop (𝓝 0) := by
    have e : ∀ n, ‖x n - l‖ ^ 2 = ‖x n‖ ^ 2 - 2 * RCLike.re (inner 𝕜 l (x n)) + ‖l‖ ^ 2 := by
      intro n
      rw [@norm_sub_sq 𝕜, inner_re_symm]
    simp_rw [e]
    have hll : RCLike.re (inner 𝕜 l l) = ‖l‖ ^ 2 := by
      rw [inner_self_eq_norm_sq]
    have := ((hnorm.pow 2).sub (hin.const_mul 2)).add_const (‖l‖ ^ 2)
    rw [hll] at this
    convert this using 2
    ring
  have := hsq.sqrt
  simp only [Real.sqrt_zero] at this
  convert this using 2 with n
  rw [Real.sqrt_sq (norm_nonneg _)]
