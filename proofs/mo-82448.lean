import OMAStatements.S_mo_82448
import Mathlib

open OMA.S_mo_82448 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_82448.main := by
  refine ⟨?_, ?_⟩
  · intro s t hs ht
    simp only [f, φ]
    field_simp
    ring
  · rintro h hh ⟨g, hg⟩
    let h' := eval₂ C (fun i => -X i) h
    have he : ∀ x : Fin 2 → ℂ, eval x h' = eval (fun i => -x i) h := by
      intro x
      have := eval₂_comp_left (eval x) C (fun i => -X i) h
      rw [show (eval x).comp C = RingHom.id ℂ from RingHom.ext fun a => eval_C a] at this
      rw [show eval x h' = (eval x) (eval₂ C (fun i => -X i) h) from rfl, this]
      simp only [Function.comp_def, map_neg, eval_X]
      rfl
    have hh' : h' ≠ 0 := by
      intro h0
      apply hh
      apply MvPolynomial.funext
      intro x
      have := he (fun i => -x i)
      simp only [neg_neg] at this
      rw [← this, h0, map_zero, map_zero]
    let q := h * h' * X 0 * X 1
    have hq : q ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hh hh') (X_ne_zero _)) (X_ne_zero _)
    obtain ⟨x, hx⟩ : ∃ x : Fin 2 → ℂ, eval x q ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hq (MvPolynomial.funext fun x => by rw [hc x, map_zero])
    simp only [q, map_mul, eval_X, he] at hx
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := mul_ne_zero_iff.mp hx |>.imp_left mul_ne_zero_iff.mp
      |>.imp_left (fun p => p.imp_left mul_ne_zero_iff.mp)
    have hx' : ![x 0, x 1] = x := by ext i; fin_cases i <;> rfl
    have hn : ![-x 0, -x 1] = fun i => -x i := by ext i; fin_cases i <;> rfl
    have e1 := hg (x 0) (x 1) h3 h4 (by rwa [hx'])
    have e2 := hg (-x 0) (-x 1) (neg_ne_zero.mpr h3) (neg_ne_zero.mpr h4) (by rwa [hn])
    have hφ : φ (-x 0) (-x 1) = φ (x 0) (x 1) := by
      simp only [φ, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
    rw [hφ, e1, Prod.mk.injEq] at e2
    exact h3 (by linear_combination e2.1 / 2)
