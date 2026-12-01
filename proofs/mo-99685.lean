import OMAStatements.S_mo_99685
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_99685.main := by
  intro X _
  rw [preconnectedSpace_iff_clopen]
  constructor
  · intro h e he
    have hv : ∀ x, e x = 0 ∨ e x = 1 := by
      intro x
      have := congrArg (fun f : C(X, ℝ) => f x) he
      simp only [ContinuousMap.mul_apply] at this
      have h2 : e x * (e x - 1) = 0 := by linear_combination this
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact Or.inl h3
      · exact Or.inr (by linarith)
    set s := {x | e x = 1} with hs
    have hcl : IsClosed s := isClosed_eq e.continuous continuous_const
    have hop : IsOpen s := by
      have : s = e ⁻¹' Set.Ioi (1 / 2) := by
        ext x
        simp only [hs, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
        rcases hv x with h0 | h1
        · rw [h0]; norm_num
        · rw [h1]; norm_num
      rw [this]
      exact isOpen_lt continuous_const e.continuous
    rcases h s ⟨hcl, hop⟩ with h0 | h1
    · left
      ext x
      rcases hv x with hx | hx
      · exact hx
      · have : x ∈ s := hx
        rw [h0] at this
        exact absurd this (Set.notMem_empty x)
    · right
      ext x
      have : x ∈ s := by rw [h1]; exact Set.mem_univ x
      exact this
  · intro h s hs
    classical
    let e : C(X, ℝ) := ⟨fun x => if x ∈ s then 1 else 0, by
      have hb := (continuous_boolIndicator_iff_isClopen s).mpr hs
      have hc : Continuous (fun b : Bool => if b = true then (1 : ℝ) else 0) :=
        continuous_of_discreteTopology
      convert hc.comp hb using 1
      funext x
      simp [Set.boolIndicator]⟩
    have hee : e * e = e := by
      ext x
      simp only [ContinuousMap.mul_apply, e, ContinuousMap.coe_mk]
      split_ifs <;> norm_num
    rcases h e hee with h0 | h1
    · left
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have := congrArg (fun f : C(X, ℝ) => f x) h0
      simp [e, hx] at this
    · right
      ext x
      simp only [Set.mem_univ, iff_true]
      by_contra hx
      have := congrArg (fun f : C(X, ℝ) => f x) h1
      simp [e, hx] at this
