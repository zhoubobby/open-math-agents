import OMAStatements.S_mo_293371
import Mathlib

open Filter Topology OMA.S_mo_293371 in
theorem OMA.solution : type_of% @OMA.S_mo_293371.main := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hs2le : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
  have hs2ge : 1 ≤ Real.sqrt 2 := by nlinarith
  have hs5 : 2 ≤ Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hinv : ∀ y, Real.sqrt 2 ≤ y → Real.sqrt 2 ≤ f y := by
    intro y hy
    unfold f
    split_ifs with hy2
    · exact Real.sqrt_le_sqrt hy2
    · push_neg at hy2
      rw [le_div_iff₀ (by linarith)]
      nlinarith
  have hx : ∀ n, Real.sqrt 2 ≤ x n := by
    intro n
    induction n with
    | zero =>
      simp only [x, Function.iterate_zero, id]
      linarith
    | succ n ih =>
      simp only [x, Function.iterate_succ_apply'] at ih ⊢
      exact hinv _ ih
  refine ⟨fun n _ => hx n, ?_, ?_⟩
  · intro h; linarith [hx 11]
  · intro h
    have := (tendsto_order.1 h).2 (Real.sqrt 2) hs2
    obtain ⟨N, hN⟩ := eventually_atTop.mp this
    linarith [hN N le_rfl, hx N]
