import OMAStatements.S_mo_327206
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_327206.main := by
  intro X _ μ _ S f hf hS hf01
  let h : X → ℝ := fun x => 2 * f x - 1
  have hhm : AEStronglyMeasurable h μ :=
    ((Lp.aestronglyMeasurable f).const_mul 2).sub aestronglyMeasurable_const
  have hint : ∀ g ∈ S, Integrable (fun x => g x * h x) μ := by
    intro g hg
    refine Integrable.of_bound ((Lp.aestronglyMeasurable g).mul hhm) 1 ?_
    filter_upwards [hS g hg, hf01] with x hgx hfx
    obtain ⟨h0, h1⟩ := hgx
    rcases hfx with hfx | hfx <;>
      simp only [h, hfx, Real.norm_eq_abs, abs_mul] <;> norm_num <;>
      rw [abs_le] <;> constructor <;> linarith
  refine ⟨h, Integrable.of_bound hhm 1 ?_, ?_⟩
  · filter_upwards [hf01] with x hfx
    rcases hfx with hfx | hfx <;> simp [h, hfx] <;> norm_num
  intro g hg hne
  rw [← sub_pos, ← integral_sub (hint f hf) (hint g hg)]
  have hnn : (0 : X → ℝ) ≤ᵐ[μ] fun x => f x * h x - g x * h x := by
    filter_upwards [hS g hg, hf01] with x hgx hfx
    obtain ⟨h0, h1⟩ := hgx
    rcases hfx with hfx | hfx <;> simp only [h, hfx, Pi.zero_apply] <;> linarith
  apply lt_of_le_of_ne (integral_nonneg_of_ae hnn)
  intro h0
  apply hne
  rw [eq_comm, integral_eq_zero_iff_of_nonneg_ae hnn ((hint f hf).sub (hint g hg))] at h0
  apply Lp.ext
  filter_upwards [h0, hS g hg, hf01] with x hx hgx hfx
  simp only [h, Pi.zero_apply] at hx
  rcases hfx with hfx | hfx <;> rw [hfx] at hx ⊢ <;> linarith
