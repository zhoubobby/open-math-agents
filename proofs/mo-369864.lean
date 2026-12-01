import OMAStatements.S_mo_369864
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_369864.main := by
  intro V φ η hV hφ hη hφ' hη'
  let F : ℝ → ℝ := fun s => Real.cos (φ s) * Real.exp (-V (η s))
  have hF : ∀ s, HasDerivAt F 0 s := by
    intro s
    have h1 : HasDerivAt (fun s => Real.cos (φ s)) (-Real.sin (φ s) * deriv φ s) s :=
      ((hφ s).hasDerivAt).cos
    have h2 : HasDerivAt (fun s => V (η s)) (deriv V (η s) * deriv η s) s :=
      ((hV (η s)).hasDerivAt).comp s (hη s).hasDerivAt
    have h3 : HasDerivAt (fun s => Real.exp (-V (η s)))
        (Real.exp (-V (η s)) * (-(deriv V (η s) * deriv η s))) s := h2.neg.exp
    have h4 := h1.mul h3
    refine h4.congr_deriv ?_
    rw [hφ' s, hη' s]
    ring
  have hdiff : Differentiable ℝ F := fun s => (hF s).differentiableAt
  intro s t
  exact is_const_of_deriv_eq_zero hdiff (fun s => (hF s).deriv) s t
