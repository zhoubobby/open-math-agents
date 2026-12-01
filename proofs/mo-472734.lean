import OMAStatements.S_mo_472734
import Mathlib

open NumberField NumberField.InfinitePlace Module in
theorem OMA.solution : type_of% @OMA.S_mo_472734.main := by
  have hfact : ∀ m : ℕ, 1 ≤ m → (m.factorial : ℝ) * 2 ^ (m - 1) ≤ (m : ℝ) ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
      have hbern : 2 * (m : ℝ) ^ m ≤ ((m : ℝ) + 1) ^ m := by
        have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / m by
          have : (0 : ℝ) ≤ 1 / m := by positivity
          linarith) m
        have h2 : (1 + 1 / (m : ℝ)) ^ m * (m : ℝ) ^ m = ((m : ℝ) + 1) ^ m := by
          rw [← mul_pow]; congr 1; field_simp
        have h3 : (m : ℝ) * (1 / m) = 1 := by field_simp
        rw [h3] at h1
        nlinarith [pow_pos hm0 m]
      rw [Nat.factorial_succ, show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ]
      push_cast
      calc ((m : ℝ) + 1) * (m.factorial : ℝ) * (2 ^ (m - 1) * 2)
          = ((m : ℝ) + 1) * 2 * ((m.factorial : ℝ) * 2 ^ (m - 1)) := by ring
        _ ≤ ((m : ℝ) + 1) * 2 * (m : ℝ) ^ m := by gcongr
        _ ≤ ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ m := by nlinarith
        _ = ((m : ℝ) + 1) ^ (m + 1) := by ring
  intro K _ _
  have hd := abs_discr_ge' K
  have hr := card_add_two_mul_card_eq_rank K
  set n := finrank ℚ K with hn
  set r := nrComplexPlaces K
  have hn1 : 1 ≤ n := Module.finrank_pos
  have hpi0 : 0 < Real.pi / 4 := by positivity
  have hpi1 : Real.pi / 4 ≤ 1 := by linarith [Real.pi_le_four]
  have hpi3 : (3 : ℝ) / 4 ≤ Real.pi / 4 := by linarith [Real.pi_gt_three]
  set a : ℝ := (n : ℝ) ^ n / (n.factorial : ℝ) with ha
  set q : ℝ := (Real.pi / 4) ^ ((n : ℝ) / 2) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hpi0 _
  have hq2 : q ^ 2 = (Real.pi / 4) ^ n := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hpi0.le]
    norm_num
  have ha0 : 0 < a := by positivity
  have hR : (n : ℝ) ^ (2 * n) / ((4 / Real.pi) ^ (2 * r) * (n.factorial : ℝ) ^ 2) =
      a ^ 2 * (Real.pi / 4) ^ (2 * r) := by
    have hXY : (4 / Real.pi) ^ (2 * r) * (Real.pi / 4) ^ (2 * r) = 1 := by
      rw [← mul_pow, div_mul_div_comm, mul_comm 4 Real.pi, div_self (by positivity), one_pow]
    generalize (4 / Real.pi) ^ (2 * r) = X at hXY ⊢
    generalize (Real.pi / 4) ^ (2 * r) = Y at hXY ⊢
    have hX : X ≠ 0 := by rintro rfl; simp at hXY
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [ha, div_pow, ← pow_mul, mul_comm n 2]
    field_simp
    linear_combination (-1 : ℝ) * hXY
  have hd' : (n : ℝ) ^ (2 * n) / ((4 / Real.pi) ^ (2 * r) * (n.factorial : ℝ) ^ 2) ≤
      |((discr K : ℤ) : ℝ)| := by rw [← Int.cast_abs]; exact hd
  have hlow : a ^ 2 * q ^ 2 ≤ |((discr K : ℤ) : ℝ)| := by
    refine le_trans ?_ hd'
    rw [hR, hq2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hpi0.le hpi1 (by omega)) (by positivity)
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · have hn_eq : n = 1 := by omega
    have ha1 : a = 1 := by rw [ha, hn_eq]; norm_num
    have hq1 : q ≤ 1 := Real.rpow_le_one hpi0.le hpi1 (by positivity)
    have hdisc : (1 : ℝ) ≤ |((discr K : ℤ) : ℝ)| := by
      have := Int.one_le_abs (discr_ne_zero K)
      rw [← Int.cast_abs]; exact_mod_cast this
    show a * q ≤ _
    rw [ha1, one_mul]
    linarith
  · have ha2 : (2 : ℝ) ^ (n - 1) ≤ a := by
      rw [ha, le_div_iff₀ (by positivity), mul_comm]; exact hfact n hn1
    have hsq : 1 ≤ (a * q) ^ 2 := by
      rw [mul_pow, hq2]
      have e1 : ((2 : ℝ) ^ (n - 1)) ^ 2 * ((3 : ℝ) / 4) ^ n ≤ a ^ 2 * (Real.pi / 4) ^ n := by
        apply mul_le_mul (pow_le_pow_left₀ (by positivity) ha2 2)
          (pow_le_pow_left₀ (by norm_num) hpi3 n) (by positivity) (by positivity)
      have e2gen : ∀ m : ℕ, 1 ≤ m → ((2 : ℝ) ^ (m - 1)) ^ 2 * ((3 : ℝ) / 4) ^ m = (3 : ℝ) ^ m / 4 := by
        intro m hm
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [Nat.add_sub_cancel, ← pow_mul, div_pow, pow_succ (4 : ℝ), show (4 : ℝ) ^ k = 2 ^ (k * 2) by
          rw [pow_mul']; norm_num]
        field_simp
      have e2 := e2gen n hn1
      have e3 : (9 : ℝ) ≤ 3 ^ n := by
        calc (9 : ℝ) = 3 ^ 2 := by norm_num
          _ ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) h2
      nlinarith
    have haq : 1 ≤ a * q := by nlinarith [mul_pos ha0 hq0]
    show a * q ≤ _
    calc a * q ≤ (a * q) ^ 2 := by nlinarith
      _ = a ^ 2 * q ^ 2 := by ring
      _ ≤ _ := hlow
