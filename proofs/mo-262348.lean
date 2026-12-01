import OMAStatements.S_mo_262348
import Mathlib

open OMA.S_mo_262348 in
theorem OMA.solution : type_of% @OMA.S_mo_262348.main := by
  have inf : ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℂ, IsPseudoReflection g →
      ∀ n : ℕ, 0 < n → g ^ n ≠ 1 := by
    rintro g ⟨hg1, v, hv0, hv⟩ n hn hgn
    set M : Matrix (Fin 2) (Fin 2) ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) with hM
    have hdet : M.det = 1 := g.2
    have hsing : (M - 1).det = 0 := by
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      exact ⟨v, hv0, by rw [Matrix.sub_mulVec, hv, Matrix.one_mulVec, sub_self]⟩
    have hMeta : M = !![M 0 0, M 0 1; M 1 0, M 1 1] := Matrix.eta_fin_two M
    set a := M 0 0
    set b := M 0 1
    set c := M 1 0
    set d := M 1 1
    rw [hMeta, Matrix.det_fin_two_of] at hdet
    have hN : M - 1 = !![a - 1, b; c, d - 1] := by
      rw [hMeta]; ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hN, Matrix.det_fin_two_of] at hsing
    have htr : a + d - 2 = 0 := by linear_combination hdet - hsing
    have hbc : b * c - (a - 1) * (d - 1) = 0 := by linear_combination -hsing
    have hN2 : (M - 1) * (M - 1) = 0 := by
      rw [hN, Matrix.mul_fin_two]
      ext i j; fin_cases i <;> fin_cases j <;> simp
      · linear_combination hbc + (a - 1) * htr
      · linear_combination b * htr
      · linear_combination c * htr
      · linear_combination hbc + (d - 1) * htr
    set N := M - 1 with hNdef
    have hMN : M = 1 + N := by rw [hNdef]; abel
    have hpow : ∀ m : ℕ, M ^ m = 1 + (m : ℂ) • N := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ih, hMN, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, hN2,
          smul_zero, add_zero]
        push_cast
        rw [add_smul, one_smul]
        abel
    have hMn : M ^ n = 1 := by
      have := congrArg (fun h : Matrix.SpecialLinearGroup (Fin 2) ℂ => (h : Matrix (Fin 2) (Fin 2) ℂ)) hgn
      simpa [hM] using this
    rw [hpow n] at hMn
    have hz : (n : ℂ) • N = 0 := by
      have := congrArg (fun X => X - 1) hMn
      simpa using this
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hM1 : N = 0 := (smul_eq_zero.mp hz).resolve_left hn0
    apply hg1
    apply Subtype.ext
    rw [← hM]
    rw [hMN, hM1, add_zero]; rfl
  intro G hfin hne ⟨S, hS, hcl⟩
  have hSne : S.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    apply hne
    rw [← hcl, hempty, Subgroup.closure_empty]
  obtain ⟨s, hs⟩ := hSne
  have hsG : s ∈ G := hcl ▸ Subgroup.subset_closure hs
  let t : G := ⟨s, hsG⟩
  have hfo : IsOfFinOrder t := isOfFinOrder_of_finite t
  have hpos := hfo.orderOf_pos
  have hpow : t ^ orderOf t = 1 := pow_orderOf_eq_one t
  have : s ^ orderOf t = 1 := by
    have := congrArg Subtype.val hpow
    simpa [t] using this
  exact inf s (hS s hs) _ hpos this
