import OMAStatements.S_mo_419454
import Mathlib

open OMA.S_mo_419454 in
theorem OMA.solution : type_of% @OMA.S_mo_419454.main := by
  have hn : Zsqrtd.norm (⟨2, 3⟩ : GaussianInt) = 13 := by
    simp [Zsqrtd.norm]
  refine ⟨?_, hn, ?_⟩
  · have : (⟨2, 3⟩ : GaussianInt) - 1 = ⟨1, 3⟩ := by
      ext <;> simp
    rw [this]
    exact Ideal.subset_span (Set.mem_singleton _)
  · rw [hn, Zsqrtd.norm_one]
    intro h
    rw [I, Ideal.mem_span_singleton] at h
    obtain ⟨w, hw⟩ := h
    have e : ((13 : ℤ) : GaussianInt) - ((1 : ℤ) : GaussianInt) = ((12 : ℤ) : GaussianInt) := by
      push_cast
      ring
    rw [e] at hw
    have := congrArg Zsqrtd.norm hw
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_intCast] at this
    have h10 : Zsqrtd.norm (⟨1, 3⟩ : GaussianInt) = 10 := by simp [Zsqrtd.norm]
    rw [h10] at this
    omega
