import OMAStatements.S_mo_143830
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_143830.main := by
  constructor
  · -- norm one elements have even sqrt 2 coefficient
    have hmod : ∀ a b : ZMod 4, a ^ 2 - 2 * b ^ 2 = 1 → b = 0 ∨ b = 2 := by decide
    have heven : ∀ z : ℤ√2, Zsqrtd.norm z = 1 → Even z.im := by
      intro z hz
      rw [Zsqrtd.norm_def] at hz
      have h4 := congrArg (fun t : ℤ => (t : ZMod 4)) hz
      push_cast at h4
      have := hmod (z.re : ZMod 4) (z.im : ZMod 4) (by linear_combination h4)
      rcases this with h | h
      · have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd z.im 4).mp h
        obtain ⟨c, hc⟩ := h'
        exact ⟨2 * c, by push_cast at hc; linarith⟩
      · have h2 : ((z.im - 2 : ℤ) : ZMod 4) = 0 := by push_cast; rw [h]; rfl
        obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp h2
        exact ⟨2 * c + 1, by push_cast at hc; linarith⟩
    let S : Subring (ℤ√2) :=
      { carrier := {z | Even z.im}
        mul_mem' := by
          intro x y hx hy
          simp only [Set.mem_setOf_eq, Zsqrtd.im_mul] at *
          exact (hy.mul_left _).add (hx.mul_right _)
        one_mem' := by simp
        add_mem' := by
          intro x y hx hy
          simp only [Set.mem_setOf_eq, Zsqrtd.im_add] at *
          exact hx.add hy
        zero_mem' := by simp
        neg_mem' := by
          intro x hx
          simp only [Set.mem_setOf_eq, Zsqrtd.im_neg] at *
          exact hx.neg }
    intro htop
    have hle : Subring.closure {z : ℤ√2 | Zsqrtd.norm z = 1} ≤ S := by
      rw [Subring.closure_le]
      intro z hz
      exact heven z hz
    have hmem : (⟨0, 1⟩ : ℤ√2) ∈ S := hle (htop ▸ Subring.mem_top _)
    have h1 : Even (1 : ℤ) := hmem
    exact Int.not_even_one h1
  · rw [eq_top_iff]
    intro z _
    have hu : (⟨2, 1⟩ : ℤ√3) ∈ Subring.closure {z : ℤ√3 | Zsqrtd.norm z = 1} :=
      Subring.subset_closure (by simp [Zsqrtd.norm_def])
    have hz : z = ((z.re - 2 * z.im : ℤ) : ℤ√3) + (z.im : ℤ√3) * ⟨2, 1⟩ := by
      ext <;> simp <;> ring
    rw [hz]
    exact Subring.add_mem _ (intCast_mem _ _)
      (Subring.mul_mem _ (intCast_mem _ _) hu)
