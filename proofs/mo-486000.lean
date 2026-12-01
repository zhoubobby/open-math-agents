import OMAStatements.S_mo_486000
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_486000.main := by
  intro p hp hp5 h
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, y, z, hxyz, heq⟩ := h p hp (by omega)
  have hx : x ≠ 0 := fun h0 => hxyz (by rw [h0]; ring)
  have hy : y ≠ 0 := fun h0 => hxyz (by rw [h0]; ring)
  have hz : z ≠ 0 := fun h0 => hxyz (by rw [h0]; ring)
  rw [ZMod.pow_card_sub_one_eq_one hx, ZMod.pow_card_sub_one_eq_one hy,
    ZMod.pow_card_sub_one_eq_one hz] at heq
  have : (1 : ZMod p) = 0 := by linear_combination heq
  exact one_ne_zero this
