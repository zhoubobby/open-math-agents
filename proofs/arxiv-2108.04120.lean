import OMAStatements.S_arxiv_2108_04120
import Mathlib

open scoped ComplexOrder Matrix in
open Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2108_04120.main) := by
  intro hmain
  let L : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, 1]
  have hE : ∀ w : ℂ, OMA.S_arxiv_2108_04120.e (w • L) =
      diagonal ![1, Complex.exp (2 * Real.pi * Complex.I * w)] := by
    intro w
    unfold OMA.S_arxiv_2108_04120.e
    have hs : (2 * (Real.pi : ℂ) * Complex.I) • (w • L) =
        diagonal ![0, 2 * Real.pi * Complex.I * w] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [L, Matrix.diagonal] <;> ring
    rw [hs, Matrix.exp_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
  have hBu : IsUnit B := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp [B]
  have hpos : (Bᴴ * B).PosDef :=
    Matrix.PosDef.conjTranspose_mul_self B (Matrix.mulVec_injective_iff_isUnit.mpr hBu)
  have hρT : ((1 : Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.GeneralLinearGroup (Fin 2) ℂ)
      OMA.S_arxiv_2108_04120.T : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by simp
  have heL : OMA.S_arxiv_2108_04120.e L = 1 := by
    have := hE 1
    rw [one_smul] at this
    rw [this]
    have h2 : Complex.exp (2 * Real.pi * Complex.I * 1) = 1 := by
      rw [mul_one]; exact Complex.exp_two_pi_mul_I
    rw [h2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  have hmem : Bᴴ * B ∈ OMA.S_arxiv_2108_04120.Pos
      (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.GeneralLinearGroup (Fin 2) ℂ) := by
    refine ⟨hpos, ?_⟩
    simp
  have hL1 : L.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L, Matrix.diagonal]
  have hL2 : ∀ i j, (L i j).im = 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [L, Matrix.diagonal]
  have hL3 : L.IsDiag := Matrix.isDiag_diagonal _
  have key := hmain 2 1 L hL1 hL2 hL3 (by rw [hρT]; exact Matrix.isDiag_one)
    (by rw [hρT, heL]) (Bᴴ * B) hmem (1 / 2)
  rw [show -((1 / 2 : ℂ) • L) = (-(1 / 2 : ℂ)) • L by rw [neg_smul], hE, hE] at key
  have hm : Complex.exp (2 * Real.pi * Complex.I * (1 / 2)) = -1 := by
    rw [show (2 * Real.pi * Complex.I * (1 / 2) : ℂ) = Real.pi * Complex.I by ring]
    exact Complex.exp_pi_mul_I
  have hm' : Complex.exp (2 * Real.pi * Complex.I * (-(1 / 2))) = -1 := by
    rw [show (2 * Real.pi * Complex.I * (-(1 / 2)) : ℂ) = -(Real.pi * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [hm, hm'] at key
  have h01 := congrFun (congrFun key 0) 1
  simp [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal] at h01
  norm_num at h01
