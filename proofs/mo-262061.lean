import OMAStatements.S_mo_262061
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_262061.main := by
  have hz7 : ∀ w : ZMod 7, w ^ 2 ≠ 5 := by decide
  intro _
  have nosq : ∀ y : ℚ_[7], y ^ 2 ≠ 5 := by
    intro y hy
    have hn : ‖y‖ ^ 2 ≤ 1 := by
      rw [← norm_pow, hy]
      have := Padic.norm_int_le_one (p := 7) 5
      simpa using this
    have hy1 : ‖y‖ ≤ 1 := by nlinarith [norm_nonneg y]
    let z : ℤ_[7] := ⟨y, hy1⟩
    have hz : z ^ 2 = 5 := by
      apply Subtype.ext
      show y ^ 2 = ((5 : ℤ_[7]) : ℚ_[7])
      rw [hy]; push_cast; rfl
    have := congrArg PadicInt.toZMod hz
    rw [map_pow, map_ofNat] at this
    exact hz7 _ this
  have hpoly : ∀ x : ℚ_[7], x ^ 2 - 3 * x + 1 ≠ 0 := by
    intro x hx
    apply nosq (2 * x - 3)
    linear_combination 4 * hx
  refine ⟨hpoly, ?_⟩
  rintro ⟨x, v, hv, hmv⟩
  have e0 := congrFun hmv 0
  have e1 := congrFun hmv 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
  have hv1 : v 1 = (x - 2) * v 0 := by linear_combination e0
  have hv0 : v 0 * (x ^ 2 - 3 * x + 1) = 0 := by
    rw [hv1] at e1; linear_combination -e1
  rcases mul_eq_zero.mp hv0 with h | h
  · apply hv
    funext i; fin_cases i
    · exact h
    · simp [hv1, h]
  · exact hpoly x h
