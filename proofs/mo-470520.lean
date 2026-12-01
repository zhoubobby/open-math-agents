import OMAStatements.S_mo_470520
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_470520.main) := by
  intro h
  let f : Bool × Bool → ℝ := fun p => if p = (false, false) then 0 else 1
  have hmono : Monotone f := by
    intro a b hab
    by_cases ha : a = (false, false)
    · simp only [f, ha, if_true]; split_ifs <;> norm_num
    · have hb : b ≠ (false, false) := by
        rintro rfl; exact ha (le_bot_iff.mp hab)
      simp only [f, ha, hb, if_false, le_refl]
  have htop : f ⊤ = 1 := by
    show (if (⊤ : Bool × Bool) = (false, false) then (0 : ℝ) else 1) = 1
    rw [if_neg (by decide)]
  obtain ⟨μ, hμ, _, hf⟩ := h (Bool × Bool) f hmono
    (fun p => by simp only [f]; split_ifs <;> norm_num)
    (fun p => by simp only [f]; split_ifs <;> norm_num) htop
  have s0 : (Finset.univ.filter (fun q : Bool × Bool => q ≤ (false, false))) = {(false, false)} := by
    decide
  have s1 : (Finset.univ.filter (fun q : Bool × Bool => q ≤ (true, false))) =
      {(false, false), (true, false)} := by decide
  have s2 : (Finset.univ.filter (fun q : Bool × Bool => q ≤ (false, true))) =
      {(false, false), (false, true)} := by decide
  have s3 : (Finset.univ.filter (fun q : Bool × Bool => q ≤ (true, true))) =
      {(false, false), (true, false), (false, true), (true, true)} := by decide
  have e0 := hf (false, false)
  have e1 := hf (true, false)
  have e2 := hf (false, true)
  have e3 := hf (true, true)
  rw [s0] at e0
  rw [s1] at e1
  rw [s2] at e2
  rw [s3] at e3
  simp [f, Finset.sum_insert, Finset.sum_pair] at e0 e1 e2 e3
  linarith [hμ (true, true)]
