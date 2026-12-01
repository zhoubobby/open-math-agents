import OMAStatements.S_mo_370503
import Mathlib

open Complex in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370503.main) := by
  intro H
  have h0 := H 2 1 (Or.inl rfl) 1 0
  have hx : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hin : HasDerivAt (fun x : ℝ => I * ((2 : ℝ) : ℂ) * ((x : ℂ) ^ 3 / 3 + ((1 : ℝ) : ℂ) * x))
      (I * ((2 : ℝ) : ℂ) * (((3 : ℕ) : ℂ) * ((0 : ℝ) : ℂ) ^ 2 * 1 / 3 + ((1 : ℝ) : ℂ) * 1)) 0 := by
    have h3 := (hx.pow 3).div_const 3
    have h1 := hx.const_mul ((1 : ℝ) : ℂ)
    exact (h3.add h1).const_mul _
  have hf : HasDerivAt (OMA.S_mo_370503.f 2 1 1)
      (1 * (cexp (I * ((2 : ℝ) : ℂ) * (((0 : ℝ) : ℂ) ^ 3 / 3 + ((1 : ℝ) : ℂ) * ((0 : ℝ) : ℂ))) *
        (I * ((2 : ℝ) : ℂ) * (((3 : ℕ) : ℂ) * ((0 : ℝ) : ℂ) ^ 2 * 1 / 3 + ((1 : ℝ) : ℂ) * 1)))) 0 := by
    have := hin.cexp.const_mul (1 : ℂ)
    exact this
  rw [hf.deriv] at h0
  simp [OMA.S_mo_370503.f] at h0
  have hre := congrArg Complex.re h0
  simp at hre
  norm_num at hre
