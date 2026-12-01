import OMAStatements.S_mo_444674
import Mathlib

open OMA.S_mo_444674
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_444674.main := by
  intro z₀ hz
  let P : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 2, -1]
  let Q : Matrix (Fin 2) (Fin 2) ℂ := !![1/3, 1/3; 2/3, -1/3]
  have hPQ : P * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hQP : Q * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  let U : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := ⟨P, Q, hPQ, hQP⟩
  have hexp : ∀ t : ℂ, NormedSpace.exp (t • systemMatrix) =
      P * Matrix.diagonal ![Complex.exp (2 * t), Complex.exp (-t)] * Q := by
    intro t
    have h1 : t • systemMatrix =
        (U : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal ![2 * t, -t] *
          ((U⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) := by
      show _ = P * _ * Q
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, Q, systemMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal, Matrix.vecMul, dotProduct] <;> ring_nf
    have hv : NormedSpace.exp ![2 * t, -t] = ![Complex.exp (2 * t), Complex.exp (-t)] := by
      funext i
      rw [Pi.coe_exp]
      fin_cases i <;> simp [Complex.exp_eq_exp_ℂ]
    rw [h1, Matrix.exp_units_conj, Matrix.exp_diagonal, hv]
    rfl
  set a : ℂ := (z₀ 0 + z₀ 1) / 3 with ha
  set b : ℂ := (2 * z₀ 0 - z₀ 1) / 3 with hb
  have hf : ∀ t : ℂ, NormedSpace.exp (t • systemMatrix) *ᵥ z₀ =
      ![Complex.exp (2 * t) * a + Complex.exp (-t) * b,
        2 * Complex.exp (2 * t) * a - Complex.exp (-t) * b] := by
    intro t
    rw [hexp]
    ext i; fin_cases i <;>
      simp [P, Q, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.vecMul_diagonal, Matrix.mulVec_diagonal, Matrix.vecMul, ha, hb] <;> ring_nf
  have hc0 : cubic z₀ = 27 * a * b ^ 2 := by simp only [cubic, ha, hb]; ring
  ext z
  simp only [Set.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro ⟨t, rfl⟩
    rw [hf, hc0]
    have e1 : Complex.exp (-t) ^ 2 * Complex.exp (2 * t) = 1 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]; ring_nf; simp
    simp only [cubic, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    linear_combination (27 * a * b ^ 2) * e1
  · intro hzc
    set a' : ℂ := (z 0 + z 1) / 3 with ha'
    set b' : ℂ := (2 * z 0 - z 1) / 3 with hb'
    have hc1 : cubic z = 27 * a' * b' ^ 2 := by simp only [cubic, ha', hb']; ring
    have hab : a * b ^ 2 ≠ 0 := by
      intro h; apply hz; rw [hc0]; linear_combination 27 * h
    have hb0 : b ≠ 0 := by intro h; apply hab; rw [h]; ring
    have hrel : a' * b' ^ 2 = a * b ^ 2 := by
      have := hzc; rw [hc1, hc0] at this; linear_combination this / 27
    have hb'0 : b' ≠ 0 := by intro h; apply hab; rw [← hrel, h]; ring
    have hq : b' / b ≠ 0 := div_ne_zero hb'0 hb0
    set L := Complex.log (b' / b) with hL
    have eL : Complex.exp L = b' / b := Complex.exp_log hq
    refine ⟨-L, ?_⟩
    rw [hf]
    have e1 : Complex.exp (-(-L)) = b' / b := by rw [neg_neg, eL]
    have e2 : Complex.exp (2 * -L) * (b' / b) ^ 2 = 1 := by
      rw [← eL, ← Complex.exp_nat_mul, ← Complex.exp_add]
      ring_nf
      try simp
    have ka : Complex.exp (2 * -L) * a = a' := by
      have hb2 : b' ^ 2 ≠ 0 := pow_ne_zero 2 hb'0
      have hh : (b' / b) ^ 2 * b ^ 2 = b' ^ 2 := by field_simp
      have : Complex.exp (2 * -L) * b' ^ 2 = b ^ 2 := by
        linear_combination b ^ 2 * e2 - Complex.exp (2 * -L) * hh
      apply mul_right_cancel₀ hb2
      linear_combination a * this - hrel
    rw [ka, e1, div_mul_cancel₀ b' hb0]
    ext i; fin_cases i
    · show a' + b' = z 0
      rw [ha', hb']; ring
    · show 2 * Complex.exp (2 * -L) * a - b' = z 1
      rw [mul_assoc, ka, ha', hb']; ring
