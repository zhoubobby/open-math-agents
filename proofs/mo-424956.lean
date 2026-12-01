import OMAStatements.S_mo_424956
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_424956.main := by
  intro ε hε hε2 n l u hlu h
  let F : Fin (n + 1) → ℝ → ℝ := fun t x => if ((t : ℕ) : ℝ) ≤ x then 1 else 0
  have hF : ∀ t, ∃ k, ∀ x, l k x ≤ F t x ∧ F t x ≤ u k x := by
    intro t
    apply h (F t)
    · intro a b hab
      simp only [F]
      split_ifs with h1 h2 <;> norm_num
      exact absurd (le_trans h1 hab) h2
    · intro x
      by_cases hx : ((t : ℕ) : ℝ) ≤ x
      · apply tendsto_const_nhds.congr'
        filter_upwards [self_mem_nhdsWithin] with y hy
        have : ((t : ℕ) : ℝ) ≤ y := le_trans hx hy
        simp [F, hx, this]
      · push Not at hx
        apply tendsto_const_nhds.congr'
        filter_upwards [Ico_mem_nhdsGE hx] with y hy
        have : ¬ ((t : ℕ) : ℝ) ≤ y := not_le.mpr hy.2
        simp [F, not_le.mpr hx, this]
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_lt_atBot ((t : ℕ) : ℝ)] with y hy
      simp [F, not_le.mpr hy]
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ((t : ℕ) : ℝ)] with y hy
      simp [F, hy]
  choose k hk using hF
  obtain ⟨s, t, hst, hkst⟩ := Fintype.exists_ne_map_eq_of_card_lt k (by simp)
  have key : ∀ a b : Fin (n + 1), k a = k b → (a : ℕ) < b → False := by
    intro a b hab hlt
    have hlt' : ((a : ℕ) : ℝ) < ((b : ℕ) : ℝ) := by exact_mod_cast hlt
    have h1 := (hk a ((a : ℕ) : ℝ)).2
    have h2 := (hk b ((a : ℕ) : ℝ)).1
    simp only [F, le_refl, if_true, if_neg (not_le.mpr hlt')] at h1 h2
    rw [hab] at h1
    have := hlu (k b) ((a : ℕ) : ℝ)
    have := le_abs_self (u (k b) ((a : ℕ) : ℝ) - l (k b) ((a : ℕ) : ℝ))
    linarith
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hst) with h' | h'
  · exact key s t hkst h'
  · exact key t s hkst.symm h'
