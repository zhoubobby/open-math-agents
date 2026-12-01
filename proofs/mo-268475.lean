import OMAStatements.S_mo_268475
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_268475.main := by
  intro k _ _ _
  refine ⟨LinearMap.proj 1, ?_, ?_⟩
  · intro h
    have := LinearMap.congr_fun h (fun _ => (1 : k))
    simp at this
  · intro g f f' h
    have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
    have hdet := g.prop
    rw [Matrix.det_fin_two] at hdet
    have e1 := h ![1, 1]
    have e2 := h ![1, 0]
    have e3 := h ![0, 1]
    simp only [OMA.S_mo_268475.quad, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.transpose_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons] at e1 e2 e3
    simp only [LinearMap.coe_proj, Function.eval]
    set a := (g : Matrix (Fin 2) (Fin 2) k) 0 0
    set b := (g : Matrix (Fin 2) (Fin 2) k) 0 1
    set c := (g : Matrix (Fin 2) (Fin 2) k) 1 0
    set d := (g : Matrix (Fin 2) (Fin 2) k) 1 1
    linear_combination e1 - e2 - e3 + (f 0 * a * c + f 2 * b * d + f 1 * b * c) * h2
      + f 1 * hdet
