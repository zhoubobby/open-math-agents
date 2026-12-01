import OMAStatements.S_mo_469818
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_469818.main := by
  have unit_l : ∀ {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ), U ∈ unitaryGroup (Fin n) ℂ →
      Uᴴ * U = 1 := by
    intro n U hU
    have := Matrix.mem_unitaryGroup_iff'.mp hU
    simpa [Matrix.star_eq_conjTranspose] using this
  have unit_r : ∀ {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ), U ∈ unitaryGroup (Fin n) ℂ →
      U * Uᴴ = 1 := by
    intro n U hU
    have := Matrix.mem_unitaryGroup_iff.mp hU
    simpa [Matrix.star_eq_conjTranspose] using this
  constructor
  · intro n hn P hP U₁ hU₁ U₂ hU₂ hsum
    have hdet : ∀ U : Matrix (Fin n) (Fin n) ℂ, U ∈ unitaryGroup (Fin n) ℂ →
        (Uᴴ * P * U).det = P.det := by
      intro U hU
      rw [det_mul, det_mul, mul_comm (det Uᴴ), mul_assoc, ← det_mul, unit_l U hU, det_one,
        mul_one]
    have h1 : U₁ᴴ * P * U₁ = -(U₂ᴴ * P * U₂) := eq_neg_of_add_eq_zero_left hsum
    have h2 := congrArg det h1
    rw [hdet U₁ hU₁, det_neg, hdet U₂ hU₂, Fintype.card_fin, hn.neg_one_pow, neg_one_mul] at h2
    apply hP
    have : (2 : ℂ) * P.det = 0 := by linear_combination h2
    simpa using this
  · intro U₁ hU₁ U₂ hU₂ h
    set X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    set Z : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    have hXZ : X * Z = !![0, -1; 1, 0] := by
      simp only [X, Z, Matrix.mul_fin_two]; norm_num
    have hX := h X (by simp [X])
    have hZ := h Z (by simp [Z])
    have hY := h (X * Z) (by rw [hXZ]; simp)
    have cmul : ∀ (U : Matrix (Fin 2) (Fin 2) ℂ), U ∈ unitaryGroup (Fin 2) ℂ →
        Uᴴ * (X * Z) * U = (Uᴴ * X * U) * (Uᴴ * Z * U) := by
      intro U hU
      calc Uᴴ * (X * Z) * U = Uᴴ * X * (U * Uᴴ) * Z * U := by
            rw [unit_r U hU]; simp [Matrix.mul_assoc]
        _ = (Uᴴ * X * U) * (Uᴴ * Z * U) := by simp [Matrix.mul_assoc]
    have eX : U₁ᴴ * X * U₁ = -(U₂ᴴ * X * U₂) := eq_neg_of_add_eq_zero_left hX
    have eZ : U₁ᴴ * Z * U₁ = -(U₂ᴴ * Z * U₂) := eq_neg_of_add_eq_zero_left hZ
    have e1 : U₁ᴴ * (X * Z) * U₁ = U₂ᴴ * (X * Z) * U₂ := by
      rw [cmul U₁ hU₁, cmul U₂ hU₂, eX, eZ, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    have e2 : U₁ᴴ * (X * Z) * U₁ = 0 := by
      have := hY
      rw [← e1] at this
      have h2 : (2 : ℂ) • (U₁ᴴ * (X * Z) * U₁) = 0 := by rw [two_smul]; exact this
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have e3 : X * Z = 0 := by
      have := congrArg (fun M => U₁ * M * U₁ᴴ) e2
      simp only [Matrix.mul_zero, Matrix.zero_mul] at this
      rw [← this]
      simp only [← Matrix.mul_assoc, unit_r U₁ hU₁, Matrix.one_mul]
      rw [Matrix.mul_assoc, unit_r U₁ hU₁, Matrix.mul_one]
    rw [hXZ] at e3
    have := congrFun (congrFun e3 0) 1
    simp at this
