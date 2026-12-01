import OMAStatements.S_mo_468427
import Mathlib

open ArithmeticFunction LSeries

theorem OMA.solution : type_of% @OMA.S_mo_468427.main := by
  intro s hs
  have hs1 : 1 < s.re := by linarith
  have hs2 : 1 < (s - 1).re := by simp; linarith
  set F : ArithmeticFunction ℂ := ↑(ArithmeticFunction.zeta : ArithmeticFunction ℕ) with hF
  set G : ArithmeticFunction ℂ := ↑(pow 1 : ArithmeticFunction ℕ) with hG
  have e1 : (↑(ArithmeticFunction.sigma 1 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) = F * G := by
    rw [hF, hG, ← natCoe_mul, zeta_mul_pow_eq_sigma]
  have hFfun : (fun n => F n) = (fun n => ((ArithmeticFunction.zeta n : ℕ) : ℂ)) := by
    funext n; rw [hF, natCoe_apply]
  have hGfun : ∀ n, G n = (n : ℂ) := by
    intro n; rw [hG, natCoe_apply, pow_apply]
    split_ifs with h <;> simp_all
  have hFs : LSeriesSummable (fun n => F n) s := by
    rw [hFfun]; exact LSeriesSummable_zeta_iff.mpr hs1
  have hGs : LSeriesSummable (fun n => G n) s := by
    apply LSeriesSummable_of_le_const_mul_rpow (x := 2) (by simpa using (show (2:ℝ) < s.re by linarith))
    refine ⟨1, fun n hn => ?_⟩
    rw [hGfun, Complex.norm_natCast, one_mul]
    norm_num
  have hFL : LSeries (fun n => F n) s = riemannZeta s := by
    rw [hFfun]; exact LSeries_zeta_eq_riemannZeta hs1
  have hGL : LSeries (fun n => G n) s = riemannZeta (s - 1) := by
    rw [← LSeries_one_eq_riemannZeta hs2]
    unfold LSeries
    congr 1
    funext n
    rw [term_def, term_def]
    split_ifs with h
    · rfl
    · rw [hGfun, Pi.one_apply]
      have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h
      rw [Complex.cpow_sub _ _ hn, Complex.cpow_one]
      field_simp
  have hmul := LSeries_mul' hFs hGs
  rw [← e1, hFL, hGL] at hmul
  rw [← hmul]
  unfold LSeries
  congr 1
  funext m
  rw [term_def]
  split_ifs with h
  · subst h; simp
  · rw [natCoe_apply]
