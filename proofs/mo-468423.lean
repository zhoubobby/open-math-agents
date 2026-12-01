import OMAStatements.S_mo_468423
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_468423.main := by
  intro F G _ _ e hmul hsub
  have he1 : e 1 = 1 := by
    obtain ⟨z, hz⟩ := e.surjective 1
    have := hmul 1 z
    rw [one_mul, hz, mul_one] at this
    exact this.symm
  have he0 : e 0 = 0 := by
    have := hsub 1
    rwa [sub_self, he1, sub_self] at this
  have hne : ∀ x, x ≠ 0 → e x ≠ 0 := by
    intro x hx h
    rw [← he0] at h
    exact hx (e.injective h)
  have hinv : ∀ x, x ≠ 0 → e x⁻¹ = (e x)⁻¹ := by
    intro x hx
    apply eq_inv_of_mul_eq_one_right
    rw [← hmul, mul_inv_cancel₀ hx, he1]
  have hneg1 : e (-1) = -1 := by
    have hsq : e (-1) * e (-1) = 1 := by rw [← hmul, neg_one_mul, neg_neg, he1]
    have hfac : (e (-1) - 1) * (e (-1) + 1) = 0 := by
      rw [sub_mul, mul_add, mul_add, hsq]; noncomm_ring
    rcases mul_eq_zero.mp hfac with h | h
    · have h1 : e (-1) = 1 := sub_eq_zero.mp h
      have hF : (-1 : F) = 1 := e.injective (h1.trans he1.symm)
      obtain ⟨z, hz⟩ := e.surjective (-1)
      have hzz : z * z = 1 := by
        apply e.injective
        rw [hmul, hz, he1]; noncomm_ring
      have h2 : (2 : F) = 0 := by
        have : (1 : F) + 1 = 0 := by nth_rewrite 1 [← hF]; exact neg_add_cancel 1
        rw [← this]; norm_num
      have hz1 : z = 1 := by
        have : (z - 1) * (z - 1) = 0 := by
          have e2 : (z - 1) * (z - 1) = z * z - 2 * z + 1 := by noncomm_ring
          rw [e2, hzz, h2, zero_mul, sub_zero]
          have : (1 : F) + 1 = 0 := by rw [← h2]; norm_num
          exact this
        exact sub_eq_zero.mp (mul_self_eq_zero.mp this)
      rw [h1, ← hz, hz1, he1]
    · exact eq_neg_of_add_eq_zero_left h
  intro x y
  by_cases hx : x = 0
  · rw [hx, zero_add, he0, zero_add]
  have hdecomp : x + y = x * (1 - (-1) * (x⁻¹ * y)) := by
    rw [neg_one_mul, sub_neg_eq_add, mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
  rw [hdecomp, hmul, hsub, hmul, hmul, hneg1, hinv x hx]
  have hex := hne x hx
  rw [mul_sub, mul_one, neg_one_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ hex, one_mul,
    sub_neg_eq_add]
