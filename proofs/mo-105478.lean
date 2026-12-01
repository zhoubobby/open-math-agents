import OMAStatements.S_mo_105478
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_105478.main) := by
  intro h
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x y =>
    ![x 0 * y 0 - x 1 * y 1, -(x 0 * y 1 + x 1 * y 0)]
  let m : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    LinearMap.mk₂ ℝ f
      (fun x x' y => by funext i; fin_cases i <;> simp [f] <;> ring)
      (fun c x y => by funext i; fin_cases i <;> simp [f] <;> ring)
      (fun x y y' => by funext i; fin_cases i <;> simp [f] <;> ring)
      (fun c x y => by funext i; fin_cases i <;> simp [f] <;> ring)
  have hm : ∀ x y, m x y = f x y := fun x y => rfl
  have hcomm : ∀ x y, m x y = m y x := by
    intro x y; rw [hm, hm]; funext i; fin_cases i <;> simp [f] <;> ring
  have hzero : ∀ x y, m x y = 0 → x = 0 ∨ y = 0 := by
    intro x y hxy
    rw [hm] at hxy
    have h0 := congrFun hxy 0
    have h1 := congrFun hxy 1
    simp [f] at h0 h1
    have key : (x 0 ^ 2 + x 1 ^ 2) * (y 0 ^ 2 + y 1 ^ 2) = 0 := by
      have e : (x 0 ^ 2 + x 1 ^ 2) * (y 0 ^ 2 + y 1 ^ 2) =
          (x 0 * y 0 - x 1 * y 1) ^ 2 + (x 0 * y 1 + x 1 * y 0) ^ 2 := by ring
      rw [e, h0]
      have : x 0 * y 1 + x 1 * y 0 = 0 := by linarith
      rw [this]; ring
    rcases mul_eq_zero.mp key with hx | hy
    · left
      have a0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have a1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      funext i; fin_cases i <;> simp [a0, a1]
    · right
      have a0 : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
      have a1 : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
      funext i; fin_cases i <;> simp [a0, a1]
  obtain ⟨hassoc, _⟩ := h 2 m hcomm hzero
  have := congrFun (hassoc ![0, 1] ![0, 1] ![1, 0]) 0
  simp [hm, f] at this
  norm_num at this
