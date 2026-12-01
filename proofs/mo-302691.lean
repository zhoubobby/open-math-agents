import OMAStatements.S_mo_302691
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_302691.main := by
  rintro G _ δ hpos ⟨g0, hg0⟩
  have hlog : Real.log (δ g0) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (hpos g0) hg0
  have hlogC : (Real.log (δ g0) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c * (Real.log (δ g0) : ℂ) = Real.pi * Complex.I :=
    ⟨Real.pi * Complex.I / Real.log (δ g0), by field_simp⟩
  refine ⟨{ toFun := fun g => Complex.exp (c * (Real.log (δ g) : ℂ))
            map_one' := by simp
            map_mul' := fun a b => by
              rw [map_mul, Real.log_mul (hpos a).ne' (hpos b).ne', Complex.ofReal_add, mul_add,
                Complex.exp_add] }, g0, ?_⟩
  show Complex.exp (c * (Real.log (δ g0) : ℂ)) = -1
  rw [hc, Complex.exp_pi_mul_I]
