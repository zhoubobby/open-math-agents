import OMAStatements.S_mo_57962
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_57962.main := by
  intro a b c d ha hb hc hd
  set s := Real.sqrt (b * c / (d * a)) with hsdef
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = b * c / (d * a) := Real.sq_sqrt (by positivity)
  have hs2' : s ^ 2 * (d * a) = b * c := by rw [hs2]; field_simp
  refine ⟨?_, ?_⟩
  · set x := 1 / (2 * (1 + s)) with hxdef
    have hx : 0 < x := by positivity
    have hxs : x * (1 + s) = 1 / 2 := by rw [hxdef]; field_simp
    have ea : 1 * (x / a) * a = x := by field_simp
    have eb : 1 * (x * s / b) * b = x * s := by field_simp
    have ec : s * a / c * (x / a) * c = x * s := by field_simp
    have ed : s * a / c * (x * s / b) * d = x := by
      have : s * a / c * (x * s / b) * d = x * (s ^ 2 * (d * a)) / (b * c) := by
        field_simp
      rw [this, hs2']
      field_simp
    refine ⟨1, s * a / c, x / a, x * s / b, one_pos, by positivity, by positivity,
      by positivity, ?_, ?_, ?_, ?_⟩
    · rw [ea, eb]; linarith
    · rw [ec, ed]; linarith
    · rw [ea, ec]; linarith
    · rw [eb, ed]; linarith
  · intro l m α β hl hm hα hβ ⟨h1, h2, h3, h4⟩
    have hy : l * β * b = m * α * c := by linarith
    have hx : l * α * a = m * β * d := by linarith
    have hxpos : 0 < l * α * a := by positivity
    have hypos : 0 < l * β * b := by positivity
    have hsq : (l * β * b) ^ 2 * (d * a) = (l * α * a) ^ 2 * (b * c) := by
      have e1 : (l * β * b) ^ 2 * (d * a) = (l * β * b) * (m * α * c) * (d * a) := by
        rw [hy]; ring
      have e2 : (l * α * a) ^ 2 * (b * c) = (l * α * a) * (m * β * d) * (b * c) := by
        rw [hx]; ring
      rw [e1, e2]; ring
    have hys : l * β * b = l * α * a * s := by
      have h0 : (l * β * b - l * α * a * s) * (l * β * b + l * α * a * s) * (d * a) = 0 := by
        have : (l * α * a * s) ^ 2 * (d * a) = (l * α * a) ^ 2 * (b * c) := by
          rw [mul_pow, mul_assoc, hs2']
        nlinarith [this, hsq]
      have hpos : 0 < l * β * b + l * α * a * s := by positivity
      have hda : 0 < d * a := by positivity
      rcases mul_eq_zero.mp h0 with h | h
      · rcases mul_eq_zero.mp h with h' | h'
        · linarith
        · linarith
      · linarith
    refine ⟨?_, hy, hx⟩
    rw [eq_div_iff (by positivity)]
    linarith [h1, hys]
