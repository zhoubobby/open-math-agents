import OMAStatements.S_mo_287826
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_287826.main := by
  intro n a b θ C hC x
  have hCC : ∀ v, C.mulVec (C⁻¹.mulVec v) = v := by
    intro v; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hC, Matrix.one_mulVec]
  have hCC' : ∀ v, C⁻¹.mulVec (C.mulVec v) = v := by
    intro v; rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hC, Matrix.one_mulVec]
  set α := θ ⬝ᵥ C⁻¹.mulVec a with hα
  set β := θ ⬝ᵥ C⁻¹.mulVec b with hβ
  have hlin : ∀ s : ℝ, θ ⬝ᵥ C⁻¹.mulVec (a - s • b) = α - s * β := by
    intro s
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  constructor
  · intro h
    have hx : x = C⁻¹.mulVec (a - Real.exp (θ ⬝ᵥ x) • b) := by
      have : C.mulVec x = a - Real.exp (θ ⬝ᵥ x) • b := by
        have := congrArg (fun v => v + C.mulVec x) h
        simpa using this.symm
      rw [← this, hCC']
    set t := θ ⬝ᵥ x with ht
    have htt : t = α - Real.exp t * β := by
      rw [ht]; conv_lhs => rw [hx]
      rw [← ht, hlin]
    refine ⟨α - t, ?_, ?_⟩
    · have hw : α - t = Real.exp t * β := by linarith
      rw [hw, show Real.exp α = Real.exp (α - t) * Real.exp t by rw [← Real.exp_add]; ring_nf]
      rw [hw]
      ring
    · rw [show α - (α - t) = t by ring]
      exact hx
  · rintro ⟨w, hw, hx⟩
    have hw' : w = β * Real.exp (α - w) := by
      rw [Real.exp_sub]
      field_simp
      linarith [hw]
    have htx : θ ⬝ᵥ x = α - w := by
      rw [hx, hlin]
      rw [hw'] at *
      linarith [hw']
    rw [htx]
    have : C.mulVec x = a - Real.exp (α - w) • b := by rw [hx, hCC]
    rw [this]
    simp
