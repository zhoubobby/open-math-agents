import OMAStatements.S_mo_214586
import Mathlib

open OMA.S_mo_214586 in
theorem OMA.solution : type_of% @OMA.S_mo_214586.main := by
  intro a z hD hz
  set Ra : ℚ := (139968 : ℚ) + (-1119744 : ℚ) * a + (3359232 : ℚ) * a ^ 2 + (-5225472 : ℚ) * a ^ 3 + (4245696 : ℚ) * a ^ 4 + (-5116608 : ℚ) * a ^ 6 + (7791552 : ℚ) * a ^ 7 + (-6823440 : ℚ) * a ^ 8 + (3994272 : ℚ) * a ^ 9 + (-1623888 : ℚ) * a ^ 10 + (462672 : ℚ) * a ^ 11 + (-91476 : ℚ) * a ^ 12 + (12096 : ℚ) * a ^ 13 + (-972 : ℚ) * a ^ 14 + (36 : ℚ) * a ^ 15 with hRa
  have key : Q (N a / D a) * D a ^ 4 = Ra ^ 2 * Q a := by
    have hD4 : D a ^ 4 ≠ 0 := pow_ne_zero 4 hD
    unfold Q
    rw [div_pow, div_pow, div_pow]
    field_simp
    unfold N D
    rw [hRa]
    ring
  refine ⟨Ra * z / D a ^ 2, ?_⟩
  rw [div_pow, mul_pow, hz, ← pow_mul]
  rw [eq_comm, eq_div_iff (pow_ne_zero _ hD)]
  linear_combination key
