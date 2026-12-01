import OMAStatements.S_mo_472713
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_472713.main := by
  intro K _ _ p hp hdeg
  have h3 : (3 : K) ≠ 0 := three_ne_zero
  have hp6 : p.coeff 6 = 1 := by rw [← hdeg]; exact hp.coeff_natDegree
  have hpN : ∀ N, 6 < N → p.coeff N = 0 := fun N h => coeff_eq_zero_of_natDegree_lt (hdeg ▸ h)
  let G : K → K → K[X] := fun a b => C 1 * X ^ 2 + C a * X + C b
  have hG3 : ∀ a b, (G a b) ^ 3 = C 1 * X ^ 6 + C (3 * a) * X ^ 5 + C (3 * a ^ 2 + 3 * b) * X ^ 4 +
      C (a ^ 3 + 6 * a * b) * X ^ 3 + C (3 * a ^ 2 * b + 3 * b ^ 2) * X ^ 2 +
      C (3 * a * b ^ 2) * X + C (b ^ 3) := by
    intro a b
    simp only [G, map_add, map_mul, map_pow, map_ofNat, map_one]
    ring
  have hc : ∀ a b N, (G a b ^ 3).coeff N =
      (if N = 6 then 1 else 0) + (if N = 5 then 3 * a else 0) + (if N = 4 then 3 * a ^ 2 + 3 * b else 0) +
      (if N = 3 then a ^ 3 + 6 * a * b else 0) + (if N = 2 then 3 * a ^ 2 * b + 3 * b ^ 2 else 0) +
      (if N = 1 then 3 * a * b ^ 2 else 0) + (if N = 0 then b ^ 3 else 0) := by
    intro a b N
    rw [hG3]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, mul_ite, mul_one, mul_zero]
    congr 1
    · congr 1
      split_ifs <;> simp_all
  have key : ∀ a b, (p - G a b ^ 3).natDegree ≤ 3 ↔
      (3 * a = p.coeff 5 ∧ 3 * a ^ 2 + 3 * b = p.coeff 4) := by
    intro a b
    rw [natDegree_le_iff_coeff_eq_zero]
    constructor
    · intro h
      have h5 := h 5 (by norm_num)
      have h4 := h 4 (by norm_num)
      rw [coeff_sub, hc] at h5 h4
      simp at h5 h4
      exact ⟨(sub_eq_zero.mp h5).symm, (sub_eq_zero.mp h4).symm⟩
    · rintro ⟨h5, h4⟩ N hN
      rw [coeff_sub, hc]
      rcases (show N = 4 ∨ N = 5 ∨ N = 6 ∨ 6 < N by omega) with rfl | rfl | rfl | h
      · simp [h4]
      · simp [h5]
      · simp [hp6]
      · rw [hpN N h]
        have : N ≠ 6 ∧ N ≠ 5 ∧ N ≠ 4 ∧ N ≠ 3 ∧ N ≠ 2 ∧ N ≠ 1 ∧ N ≠ 0 := by omega
        simp [this]
  have hGm : ∀ a b, (G a b).Monic ∧ (G a b).natDegree = 2 := by
    intro a b
    exact ⟨leadingCoeff_quadratic one_ne_zero, natDegree_quadratic one_ne_zero⟩
  have hrep : ∀ g : K[X], g.Monic → g.natDegree = 2 → g = G (g.coeff 1) (g.coeff 0) := by
    intro g hg hg2
    have h2 : g.coeff 2 = 1 := by rw [← hg2]; exact hg.coeff_natDegree
    conv_lhs => rw [as_sum_range' g 3 (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, h2, G]
    rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
    simp only [pow_zero, mul_one, pow_one]
    ring
  set a := p.coeff 5 / 3
  set b := (p.coeff 4 - 3 * a ^ 2) / 3
  refine ⟨G a b, ⟨(hGm a b).1, (hGm a b).2, (key a b).mpr ⟨?_, ?_⟩⟩, ?_⟩
  · simp only [a]
    field_simp
  · simp only [b]
    field_simp
    ring
  · rintro g ⟨hg, hg2, hgd⟩
    rw [hrep g hg hg2] at hgd ⊢
    obtain ⟨e5, e4⟩ := (key _ _).mp hgd
    have ha : g.coeff 1 = a := by
      simp only [a]
      field_simp
      linear_combination e5
    have hb : g.coeff 0 = b := by
      simp only [b]
      rw [← ha]
      field_simp
      linear_combination e4
    rw [ha, hb]
