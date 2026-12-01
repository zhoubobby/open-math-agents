import OMAStatements.S_arxiv_2404_13717
import Mathlib

open OMA.S_arxiv_2404_13717 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2404_13717.main := by
  intro η
  refine ⟨⟨fun x => ?_, fun x => ?_⟩, fun x => ?_, ⟨fun x => ?_, ?_, ?_, ?_⟩⟩
  · ext i; fin_cases i <;> simp [R]
  · ext i; fin_cases i <;> simp [R, F] <;> ring
  · have p : ∀ i : Fin 4, HasFDerivAt (fun y : Fin 4 → ℝ => y i)
        (ContinuousLinearMap.proj i : (Fin 4 → ℝ) →L[ℝ] ℝ) x :=
      fun i => hasFDerivAt_apply i x
    have hd := (((((p 0).pow 2).const_mul (1 / 2 : ℝ)).sub
      (((p 0).pow 3).const_mul (1 / 3 : ℝ))).sub (((p 1).pow 2).const_mul (η / 2))).add
      ((p 1).mul (p 3)) |>.sub (((p 2).pow 2).const_mul (1 / 2 : ℝ))
    have hd' : HasFDerivAt (H η) _ x := hd
    rw [hd'.fderiv]
    simp [F]
    ring
  · constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      have h3 := congrFun h 3
      simp [F] at h0 h1 h2 h3
      rw [h1] at h3
      have hx : x 0 * (x 0 - 1) = 0 := by linear_combination h3
      rcases mul_eq_zero.mp hx with h | h
      · left; ext i; fin_cases i <;> simp [h, h0, h1, h2]
      · right; ext i; fin_cases i <;> simp [h0, h1, h2]; linarith
    · rintro (rfl | rfl) <;> (ext i; fin_cases i <;> simp [F]) <;> norm_num
  · simp [H]
  · simp [H]; norm_num
  · simp [H]; norm_num
