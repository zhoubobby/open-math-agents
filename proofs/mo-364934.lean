import OMAStatements.S_mo_364934
import Mathlib

open Filter OMA.S_mo_364934 in
theorem OMA.solution : type_of% @OMA.S_mo_364934.main := by
  intro u hu
  have hpt : ∀ x y : ℕ → ℕ, point u x = point u y ↔ ∀ᶠ n in (u : Filter ℕ), x n = y n := by
    intro x y
    constructor
    · intro h; exact Quotient.exact h
    · intro h; exact Quotient.sound h
  have hd0 : ∀ {α : Type} (s t : α), s = t → discreteDist s t = 0 := by
    intro α s t h; simp [discreteDist, h]
  have hd1 : ∀ {α : Type} (s t : α), s ≠ t → discreteDist s t = 1 := by
    intro α s t h; simp [discreteDist, h]
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    by_cases h : point u x = point u y
    · rw [hd0 _ _ h]
      apply tendsto_const_nhds.congr'
      exact ((hpt x y).mp h).mono fun n hn => (hd0 _ _ hn).symm
    · rw [hd1 _ _ h]
      apply tendsto_const_nhds.congr'
      have : ∀ᶠ n in (u : Filter ℕ), x n ≠ y n := by
        apply Ultrafilter.eventually_not.mpr
        intro h'
        exact h ((hpt x y).mpr h')
      exact this.mono fun n hn => (hd1 _ _ hn).symm
  · intro a b
    by_cases hab : a = b
    · rw [hab, hd0 _ _ rfl, hd0 _ _ rfl]
    · rw [hd1 _ _ hab, hd1]
      intro h
      have := (hpt _ _).mp h
      exact hab (Filter.eventually_const.mp this)
  · refine ⟨point u id, fun a => hd1 _ _ ?_⟩
    intro h
    have h1 := (hpt _ _).mp h
    have h2 : ∀ᶠ n in (u : Filter ℕ), n ≠ a := by
      apply hu
      simp [Filter.mem_cofinite]
    obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
    exact hn2 hn1
