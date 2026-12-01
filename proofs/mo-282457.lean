import OMAStatements.S_mo_282457
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_282457.main := by
  intro a b c r p hp ha h6 hdisc
  have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h2a : ¬ (p : ℤ) ∣ 2 * a := by
    intro h
    apply h6
    have := dvd_mul_of_dvd_right h 3
    rwa [show (3 : ℤ) * (2 * a) = 6 * a by ring] at this
  obtain ⟨u, v, huv⟩ := hP.coprime_iff_not_dvd.mpr h2a
  have hk : 2 * a * (-(a * r + b) * v) + b + a * r = (a * r + b) * u * p := by
    linear_combination -(a * r + b) * huv
  have hf : (p : ℤ) ∣ a * (-(a * r + b) * v) ^ 2 + b * (-(a * r + b) * v) + c := by
    set n := -(a * r + b) * v
    have h4 : (p : ℤ) ∣ (2 * a) * (2 * (a * n ^ 2 + b * n + c)) := by
      have e : (2 * a) * (2 * (a * n ^ 2 + b * n + c)) =
          (2 * a * n + b - a * r) * (2 * a * n + b + a * r) + (a ^ 2 * r ^ 2 - (b ^ 2 - 4 * a * c)) := by
        ring
      rw [e]
      refine dvd_add (dvd_mul_of_dvd_right ?_ _) hdisc
      rw [hk]; exact dvd_mul_left _ _
    rcases hP.dvd_or_dvd h4 with h | h
    · exact absurd h h2a
    · rcases hP.dvd_or_dvd h with h' | h'
      · exfalso; apply h6
        have := dvd_mul_of_dvd_left h' (3 * a)
        rwa [show (2 : ℤ) * (3 * a) = 6 * a by ring] at this
      · exact h'
  refine ⟨-(a * r + b) * v, hf, ?_⟩
  have e : a * (-(a * r + b) * v + r) ^ 2 + b * (-(a * r + b) * v + r) + c =
      (a * (-(a * r + b) * v) ^ 2 + b * (-(a * r + b) * v) + c) +
        r * (2 * a * (-(a * r + b) * v) + b + a * r) := by ring
  rw [e, hk]
  exact dvd_add hf (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
