import OMAStatements.S_mo_161931
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_161931.main := by
  intro q _ hq
  have hne : ∀ m : ℕ, 0 < m → m < q → ((m : ℕ) : ZMod q) ≠ 0 := by
    intro m hm hmq h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hm h) (by omega)
  have h2 : (2 : ZMod q) ≠ 0 := by exact_mod_cast hne 2 (by norm_num) (by omega)
  have h3 : (3 : ZMod q) ≠ 0 := by exact_mod_cast hne 3 (by norm_num) (by omega)
  set h := -(2 : ZMod q)⁻¹ with hh
  have hb : Finset.univ.filter (fun x : ZMod q => x ≠ 0) = Finset.univ.erase 0 :=
    Finset.filter_ne' _ _
  have hm2 : (-2 : ZMod q) ≠ 0 := neg_ne_zero.mpr h2
  have hh0 : h ≠ 0 := by rw [hh]; exact neg_ne_zero.mpr (inv_ne_zero h2)
  have hh2 : h + 2 ≠ 0 := by
    rw [hh]; intro e
    apply h3
    have : (2 : ZMod q) * (-(2 : ZMod q)⁻¹ + 2) = 0 := by rw [e, mul_zero]
    rw [mul_add, mul_neg, mul_inv_cancel₀ h2] at this
    linear_combination this
  have hpred1 : ∀ x : ZMod q, (x + 2 ≠ 0) ↔ x ≠ -2 := by
    intro x; rw [Ne, add_eq_zero_iff_eq_neg]
  have hpred2 : ∀ x : ZMod q, (2 * x + 1 ≠ 0) ↔ x ≠ h := by
    intro x; rw [Ne, Ne, hh]
    constructor
    · intro hx e; apply hx; rw [e, mul_neg, mul_inv_cancel₀ h2]; ring
    · intro hx e; apply hx
      have : x = (2 : ZMod q)⁻¹ * (2 * x) := by rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
      rw [this, show 2 * x = -1 by linear_combination e]; ring
  have htw : (Finset.univ.erase (0 : ZMod q)).filter (fun x => x + 2 ≠ 0) =
      (Finset.univ.erase 0).erase (-2) := by
    rw [Finset.filter_congr (fun x _ => hpred1 x), Finset.filter_ne']
  have hge : (Finset.univ.erase (0 : ZMod q)).filter (fun x => 2 * x + 1 ≠ 0) =
      (Finset.univ.erase 0).erase h := by
    rw [Finset.filter_congr (fun x _ => hpred2 x), Finset.filter_ne']
  have hbo : ((Finset.univ.erase (0 : ZMod q)).erase (-2)).filter (fun x => 2 * x + 1 ≠ 0) =
      ((Finset.univ.erase 0).erase (-2)).erase h := by
    rw [Finset.filter_congr (fun x _ => hpred2 x), Finset.filter_ne']
  have hc0 : (Finset.univ.erase (0 : ZMod q)).card = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hc1 : ((Finset.univ.erase (0 : ZMod q)).erase (-2)).card = q - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hm2, Finset.mem_univ _⟩), hc0]; omega
  have hc2 : ((Finset.univ.erase (0 : ZMod q)).erase h).card = q - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hh0, Finset.mem_univ _⟩), hc0]; omega
  have hc3 : (((Finset.univ.erase (0 : ZMod q)).erase (-2)).erase h).card = q - 3 := by
    have hmem : h ∈ (Finset.univ.erase (0 : ZMod q)).erase (-2) := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨hh0, Finset.mem_univ _⟩⟩
      intro e; apply hh2; rw [e]; ring
    rw [Finset.card_erase_of_mem hmem, hc1]; omega
  simp only [hb, htw, hge, hbo, hc0, hc1, hc2, hc3]
  have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hq2 : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
  have hq3 : ((q - 3 : ℕ) : ℝ) = (q : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hq1, hq2, hq3]
  have hq5 : (5 : ℝ) ≤ q := by exact_mod_cast hq
  have a1 : (q : ℝ) - 1 ≠ 0 := by linarith
  have a2 : (q : ℝ) - 2 ≠ 0 := by linarith
  constructor
  · field_simp; ring
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
