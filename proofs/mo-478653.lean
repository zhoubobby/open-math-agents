import OMAStatements.S_mo_478653
import Mathlib

open OMA.S_mo_478653 QuadraticMap

theorem OMA.solution : type_of% @OMA.S_mo_478653.main := by
  intro n S q
  classical
  set Q := q.comp S.subtype with hQdef
  have hs : ∀ a b : ZMod 2, sign (a + b) = sign a * sign b := by decide
  have hs2 : ∀ a : ZMod 2, sign a * sign a = 1 := by decide
  have hs1 : sign 1 = -1 := by decide
  have hs0 : sign 0 = 1 := by decide
  have hne : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  unfold quadraticSum radicalSum
  set inst : Fintype S := Fintype.ofFinite S
  have hQ : ∀ x z : S, sign (Q (x + z)) = sign (Q x) * sign (Q z) * sign (polar Q x z) := by
    intro x z; rw [QuadraticMap.map_add (⇑Q) x z, hs, hs]
  have horth : ∀ z : S, ∑ x : S, sign (polar Q x z) =
      if ∀ y : S, Q.polarBilin z y = 0 then (Fintype.card S : ℤ) else 0 := by
    intro z
    split_ifs with hz
    · have : ∀ x : S, polar Q x z = 0 := by
        intro x; rw [polar_comm]; have := hz x; rwa [polarBilin_apply_apply] at this
      simp only [this, hs0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    · push Not at hz
      obtain ⟨y0, hy0⟩ := hz
      rw [polarBilin_apply_apply, polar_comm] at hy0
      have h1 : polar Q y0 z = 1 := hne _ hy0
      have hT : ∑ x : S, sign (polar Q x z) = -∑ x : S, sign (polar Q x z) := by
        conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight y0)]
        simp only [Equiv.coe_addRight, polar_add_left, hs, h1, hs1, mul_neg, mul_one,
          Finset.sum_neg_distrib]
      linarith
  rw [_root_.sq, Finset.sum_mul_sum]
  have step : ∀ x : S, ∑ y : S, sign (Q x) * sign (Q y) =
      ∑ z : S, sign (Q z) * sign (polar Q x z) := by
    intro x
    rw [← Equiv.sum_comp (Equiv.addLeft x)]
    apply Finset.sum_congr rfl
    intro z _
    simp only [Equiv.coe_addLeft]
    rw [hQ x z]
    have := hs2 (Q x)
    calc sign (Q x) * (sign (Q x) * sign (Q z) * sign (polar Q x z))
        = (sign (Q x) * sign (Q x)) * (sign (Q z) * sign (polar Q x z)) := by ring
      _ = sign (Q z) * sign (polar Q x z) := by rw [this, one_mul]
  rw [Finset.sum_congr rfl (fun x _ => step x), Finset.sum_comm]
  simp only [← Finset.mul_sum, horth, mul_ite, mul_zero]
  rw [Finset.mul_sum, Nat.card_eq_fintype_card]
  apply Finset.sum_congr rfl
  intro z _
  split_ifs <;> ring
