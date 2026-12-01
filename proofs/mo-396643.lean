import OMAStatements.S_mo_396643
import Mathlib

open OMA.S_mo_396643 in
theorem OMA.solution : type_of% @OMA.S_mo_396643.main := by
  have gl : ∀ a b : ℕ, 0 < a → 0 < b → ((Nat.gcd a b : ℕ) : ℝ) ≤ a := by
    intro a b ha _; exact_mod_cast Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)
  have gr : ∀ a b : ℕ, 0 < a → 0 < b → ((Nat.gcd a b : ℕ) : ℝ) ≤ b := by
    intro a b _ hb; exact_mod_cast Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)
  have gp : ∀ a b : ℕ, 0 < a → 0 < b → (0 : ℝ) < (Nat.gcd a b : ℕ) := by
    intro a b ha _; exact_mod_cast Nat.gcd_pos_of_pos_left b ha
  have gaa : ∀ a : ℕ, Nat.gcd a a = a := fun a => Nat.gcd_self a
  have gmul : ∀ a b c : ℕ, Nat.gcd (a * c) (b * c) = Nat.gcd a b * c :=
    fun a b c => Nat.gcd_mul_right a c b
  constructor
  · refine ⟨fun a b ha hb => ?_, fun a b ha hb => ?_, fun a b ha hb => ?_, fun a b ha hb => ?_,
      fun a ha => ?_, fun a b c ha hb hc => ?_⟩
    · unfold k1; positivity
    · unfold k1; rw [Nat.gcd_comm, add_comm]
    · unfold k1
      rw [gaa]
      have hapos : (0 : ℝ) < a := by exact_mod_cast ha
      have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [gl a b ha hb, gr a b ha hb]
    · unfold k1
      rw [gaa]
      have hapos : (0 : ℝ) < a := by exact_mod_cast ha
      have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
      rw [div_eq_div_iff (by positivity) (by positivity)]
      constructor
      · intro h
        have h1 := gl a b ha hb
        have h2 := gr a b ha hb
        have : ((Nat.gcd a b : ℕ) : ℝ) = a := by nlinarith
        have : ((Nat.gcd a b : ℕ) : ℝ) = b := by nlinarith
        exact_mod_cast (by linarith : (a : ℝ) = b)
      · rintro rfl; rw [gaa]
    · unfold k1; rw [gaa]
      have hapos : (0 : ℝ) < a := by exact_mod_cast ha
      first | (field_simp; ring) | field_simp
    · unfold k1; rw [gmul]; push_cast
      have hc' : (0 : ℝ) < c := by exact_mod_cast hc
      have hapos : (0 : ℝ) < a := by exact_mod_cast ha
      have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
      first | (field_simp; ring) | field_simp
  · refine ⟨fun a b ha hb => ?_, fun a b ha hb => ?_, fun a b ha hb => ?_, fun a b ha hb => ?_,
      fun a ha => ?_, fun a b c ha hb hc => ?_⟩
    · unfold k2; positivity
    · unfold k2; rw [Nat.gcd_comm, mul_comm]
    · unfold k2
      rw [gaa]
      have hapos : (0 : ℝ) < a := by exact_mod_cast ha
      have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 := gl a b ha hb
      have h2 := gr a b ha hb
      have h0 := gp a b ha hb
      have : ((Nat.gcd a b : ℕ) : ℝ) ^ 2 ≤ a * b := by nlinarith
      nlinarith
    · unfold k2
      rw [gaa]
      have hapos : (0 : ℝ) < a := by exact_mod_cast ha
      have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
      rw [div_eq_div_iff (by positivity) (by positivity)]
      constructor
      · intro h
        have h1 := gl a b ha hb
        have h2 := gr a b ha hb
        have h0 := gp a b ha hb
        have hsq : ((Nat.gcd a b : ℕ) : ℝ) ^ 2 = a * b := by
          have : (a : ℝ) ^ 2 * (((Nat.gcd a b : ℕ) : ℝ) ^ 2 - a * b) = 0 := by nlinarith
          rcases mul_eq_zero.mp this with h' | h'
          · nlinarith
          · linarith
        have ha' : ((Nat.gcd a b : ℕ) : ℝ) = a := by nlinarith
        have hb' : ((Nat.gcd a b : ℕ) : ℝ) = b := by nlinarith
        exact_mod_cast (by linarith : (a : ℝ) = b)
      · rintro rfl; rw [gaa]
    · unfold k2; rw [gaa]
      have hapos : (0 : ℝ) < a := by exact_mod_cast ha
      field_simp
    · unfold k2; rw [gmul]; push_cast
      have hc' : (0 : ℝ) < c := by exact_mod_cast hc
      have hapos : (0 : ℝ) < a := by exact_mod_cast ha
      have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
      field_simp
