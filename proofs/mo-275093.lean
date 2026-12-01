import OMAStatements.S_mo_275093
import Mathlib

open OMA.S_mo_275093 in
theorem OMA.solution : type_of% @OMA.S_mo_275093.main := by
  intro V G hcol u w
  obtain ⟨c⟩ := hcol
  have fin2 : ∀ a b d : Fin 2, a ≠ b → ((a = d) ↔ ¬ (b = d)) := by decide
  have key : ∀ (x y : V) (p : G.Walk x y),
      walkSign (fun _ _ => -1) p = if c x = c y then 1 else -1 := by
    intro x y p
    induction p with
    | nil => simp [walkSign]
    | @cons a b d h p ih =>
      simp only [walkSign]
      rw [ih]
      have hab : c a ≠ c b := c.valid h
      by_cases hbd : c b = c d
      · have had : ¬ c a = c d := by
          intro had; exact (fin2 _ _ (c d) hab).mp had hbd
        simp [hbd, had]
      · have had : c a = c d := (fin2 _ _ (c d) hab).mpr hbd
        simp [hbd, had]
  rw [key]
  simp
