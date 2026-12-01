import OMAStatements.S_mo_369165
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_369165.main := by
  rintro ⟨g, hg⟩
  obtain ⟨hint, hval⟩ := hg 0 (fun _ => 1) MemLp.zero (fun x => rfl) (memLp_const 1)
  simp only [Pi.zero_apply, zero_add, mul_one] at hint hval
  have hz : g =ᵐ[volume] 0 := by
    refine hint.ae_eq_zero_of_forall_setIntegral_eq_zero (fun s hs hμ => ?_)
    obtain ⟨_, hv⟩ := hg (s.indicator fun _ => 1) 0
      (memLp_indicator_const 2 hs 1 (Or.inr hμ.ne)) (fun x => rfl) MemLp.zero
    have e : (fun x => g x * (s.indicator (fun _ => (1:ℝ)) x + (0 : ℝ → ℝ) x)) = s.indicator g := by
      funext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [e, integral_indicator hs] at hv
    simpa using hv
  rw [integral_congr_ae hz] at hval
  simp at hval
