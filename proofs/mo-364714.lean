import OMAStatements.S_mo_364714
import Mathlib

open OMA.S_mo_364714

theorem OMA.solution : type_of% @OMA.S_mo_364714.main := by
  intro e he
  have hne : ∀ i, ({t : ℝ | dotProduct (e i) ![1, t, t ^ 2] = 0}).Finite := by
    intro i
    let p : Polynomial ℝ := Polynomial.C (e i 0) + Polynomial.C (e i 1) * Polynomial.X +
      Polynomial.C (e i 2) * Polynomial.X ^ 2
    have hp : p ≠ 0 := by
      intro hp0
      have c0 : p.coeff 0 = 0 := by rw [hp0]; simp
      have c1 : p.coeff 1 = 0 := by rw [hp0]; simp
      have c2 : p.coeff 2 = 0 := by rw [hp0]; simp
      simp [p, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow] at c0 c1 c2
      have := he i
      simp [dotProduct, Fin.sum_univ_three, c0, c1, c2] at this
    apply (p.roots.toFinset.finite_toSet).subset
    intro t ht
    simp only [Set.mem_setOf_eq] at ht
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    rw [Polynomial.mem_roots hp]
    simp only [p, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    simpa [dotProduct, Fin.sum_univ_three] using ht
  obtain ⟨t, ht⟩ := ((hne 0).union ((hne 1).union (hne 2))).exists_notMem
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or] at ht
  set w : Fin 3 → ℝ := ![1, t, t ^ 2] with hwdef
  have hw : ∀ i, dotProduct (e i) w ≠ 0 := by
    intro i; fin_cases i
    · exact ht.1
    · exact ht.2.1
    · exact ht.2.2
  have hpos : 0 < dotProduct w w := by
    simp [w, dotProduct, Fin.sum_univ_three]; nlinarith [sq_nonneg t, sq_nonneg (t ^ 2), sq_nonneg (t * t)]
  set r := (Real.sqrt (dotProduct w w))⁻¹ with hr
  have hr0 : r ≠ 0 := by
    rw [hr]; exact inv_ne_zero (Real.sqrt_pos.mpr hpos).ne'
  set u := r • w with hu
  have huu : dotProduct u u = 1 := by
    rw [hu, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hr,
      ← mul_inv, ← sq, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have heu : ∀ i, dotProduct (e i) u ≠ 0 := by
    intro i
    rw [hu, dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hr0 (hw i)
  refine ⟨fun _ => 0, (0, u, 0), (0, -u, 0), ?_, ?_, ?_⟩
  · intro h
    have h2 : u = -u := (Prod.mk.inj (Prod.mk.inj h).2).1
    have h3 : u = 0 := by
      have : (2 : ℝ) • u = 0 := by rw [two_smul]; nth_rewrite 2 [h2]; simp
      exact (smul_eq_zero.mp this).resolve_left (by norm_num)
    rw [h3] at huu; simp at huu
  · refine ⟨by simp, huu, fun i => ⟨heu i, by simp⟩⟩
  · refine ⟨by simp, by simpa using huu, fun i => ⟨by simpa using heu i, by simp⟩⟩
