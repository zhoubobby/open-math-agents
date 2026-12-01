import OMAStatements.S_mo_375812
import Mathlib

open Complex in
theorem OMA.solution : type_of% @OMA.S_mo_375812.main := by
  let h : ℂ → ℂ := fun z => (z.re : ℂ) + ((2 * Real.arctan z.im : ℝ) : ℂ) * I
  have hab : ∀ a b : ℝ, ((a : ℂ) + (b : ℂ) * I).re = a ∧ ((a : ℂ) + (b : ℂ) * I).im = b := by
    intro a b
    simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im]
    constructor <;> ring
  have hre : ∀ z, (h z).re = z.re := fun z => (hab _ _).1
  have him : ∀ z, (h z).im = 2 * Real.arctan z.im := fun z => (hab _ _).2
  have himb : ∀ z, (h z).im ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    intro z
    rw [him]
    have := Real.arctan_lt_pi_div_two z.im
    have := Real.neg_pi_div_two_lt_arctan z.im
    constructor <;> linarith
  have harg : ∀ z, arg (exp (h z)) = (h z).im := by
    intro z
    rw [arg_exp, toIocMod_eq_self]
    exact himb z
  have hhc : Continuous h := by fun_prop
  have hmod : ∀ z, toIocMod Real.two_pi_pos (-Real.pi) (h z).im = (h z).im := by
    intro z; rw [toIocMod_eq_self]; exact himb z
  have hrange : Set.range (fun z => exp (h z)) = slitPlane := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      rw [exp_mem_slitPlane, hmod z, him]
      have := Real.arctan_lt_pi_div_two z.im
      linarith
    · intro hy
      rw [mem_slitPlane_iff_arg] at hy
      obtain ⟨hpi, hy0⟩ := hy
      have ha1 := neg_pi_lt_arg y
      have ha2 : arg y < Real.pi := lt_of_le_of_ne (arg_le_pi y) hpi
      refine ⟨(Real.log ‖y‖ : ℂ) + (Real.tan (arg y / 2) : ℂ) * I, ?_⟩
      have hh : h ((Real.log ‖y‖ : ℂ) + (Real.tan (arg y / 2) : ℂ) * I) = log y := by
        apply Complex.ext
        · rw [hre, log_re, (hab _ _).1]
        · rw [him, log_im, (hab _ _).2]
          rw [Real.arctan_tan (by linarith) (by linarith)]
          ring
      simp only
      rw [hh, exp_log hy0]
  have hdense : Dense slitPlane := by
    intro x
    by_cases hx : x ∈ slitPlane
    · exact subset_closure hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    rw [mem_slitPlane_iff] at hx
    simp only [not_or, not_lt, not_not] at hx
    refine ⟨x + ((ε / 2 : ℝ) : ℂ) * I, ?_, ?_⟩
    · rw [mem_slitPlane_iff]; right; simp [hx.2]; linarith
    · rw [dist_eq]; simp [abs_of_pos hε]; linarith
  refine ⟨fun z => exp (h z), continuous_exp.comp hhc, ?_, ?_, hrange, ?_⟩
  · intro z w hzw
    simp only at hzw
    have h1 := congrArg (fun u => ‖u‖) hzw
    simp only [norm_exp, hre] at h1
    have h2 := congrArg arg hzw
    simp only [harg, him] at h2
    have e1 : z.re = w.re := Real.exp_injective h1
    have e2 : z.im = w.im := Real.arctan_injective (by linarith)
    exact Complex.ext e1 e2
  · rw [DenseRange, hrange]; exact hdense
  · intro hp
    have hcl : IsClosed (Set.range (fun z => exp (h z))) := by
      have := hp.isClosedMap _ isClosed_univ
      rwa [Set.image_univ] at this
    rw [hrange] at hcl
    have huniv := hdense.closure_eq
    rw [hcl.closure_eq] at huniv
    have h0 : (0 : ℂ) ∈ slitPlane := by rw [huniv]; trivial
    rw [mem_slitPlane_iff] at h0
    simp at h0
