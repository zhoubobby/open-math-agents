import OMAStatements.S_mo_320049
import Mathlib

open OMA.S_mo_320049 in
theorem OMA.solution : type_of% @OMA.S_mo_320049.main := by
  intro R _ τ hinv hinj
  have inj : ∀ a b : R, a + a = b + b → a = b := fun a b h => hinj h
  constructor
  · rintro ⟨heven, hodd⟩ x y
    have ha : τ (x + τ x) = x + τ x := by rw [map_add, hinv, add_comm]
    have hb : τ (x - τ x) = -(x - τ x) := by rw [map_sub, hinv, neg_sub]
    have hc : τ (y + τ y) = y + τ y := by rw [map_add, hinv, add_comm]
    have hd : τ (y - τ y) = -(y - τ y) := by rw [map_sub, hinv, neg_sub]
    set a := x + τ x
    set b := x - τ x
    set c := y + τ y
    set d := y - τ y
    have h1 : a * c = c * a := heven a c ha
    have h2 : a * d = d * a := heven a d ha
    have h3 : b * c = c * b := (heven c b hc).symm
    have h4 : d * b = -(b * d) := by rw [hodd b d hb hd, neg_neg]
    have hx : x + x = a + b := by simp only [a, b]; abel
    have hy : y + y = c + d := by simp only [c, d]; abel
    have key : (x + x) * (y + y) - (y + y) * (x + x) = b * d + b * d := by
      rw [hx, hy]
      calc (a + b) * (c + d) - (c + d) * (a + b)
          = (a * c - c * a) + (a * d - d * a) + (b * c - c * b) + (b * d - d * b) := by
            noncomm_ring
        _ = b * d + b * d := by rw [h1, h2, h3, h4]; abel
    apply inj
    rw [← key]
    noncomm_ring
  · intro h
    constructor
    · intro x y hx
      have := h x y
      rw [hx, sub_self, zero_mul] at this
      have h0 : x * y - y * x = 0 := inj _ _ (by rw [this]; simp)
      exact sub_eq_zero.mp h0
    · intro x y hx hy
      have := h x y
      rw [hx, hy, sub_neg_eq_add, sub_neg_eq_add] at this
      have e : (x * y + y * x) + (x * y + y * x) =
          (x + x) * (y + y) - ((x * y - y * x) + (x * y - y * x)) := by noncomm_ring
      rw [this, sub_self] at e
      have h0 : x * y + y * x = 0 := inj _ _ (by rw [e]; simp)
      exact eq_neg_of_add_eq_zero_left h0
