import OMAStatements.S_mo_456203
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_456203.main := by
  intro p hp hp2 hsq
  have hp2' : p ≠ 2 := by
    rintro rfl; exact absurd hp2 (by decide)
  haveI := Fact.mk hp
  haveI := Fact.mk hp2
  have h3 : p % 4 = 3 := by
    by_contra h
    exact hsq (ZMod.exists_sq_eq_neg_one_iff.mpr h)
  refine ⟨ZMod.exists_sq_eq_neg_one_iff.mpr (by omega), ?_⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h1 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h1
    have := Nat.le_of_dvd (by norm_num) h1
    have := hp.two_le
    omega
  have hden : ∀ t : ZMod p, 1 + t ^ 2 ≠ 0 := by
    intro t h0
    exact hsq ⟨t, by linear_combination -h0⟩
  let S := {ab : ZMod p × ZMod p // ab.1 ^ 2 + ab.2 ^ 2 = 1}
  let f : Option (ZMod p) → S := fun o =>
    match o with
    | none => ⟨(-1, 0), by ring⟩
    | some t => ⟨((1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)), by
        have := hden t
        field_simp
        ring⟩
  have hxne : ∀ t : ZMod p, (1 - t ^ 2) / (1 + t ^ 2) ≠ -1 := by
    intro t h
    have := hden t
    field_simp at h
    apply htwo
    linear_combination h
  classical
  let g : S → Option (ZMod p) := fun s =>
    if s.1.1 = -1 then none else some (s.1.2 / (s.1.1 + 1))
  have hgf : ∀ o, g (f o) = o := by
    intro o
    rcases o with _ | t
    · simp [g, f]
    · simp only [g, f, if_neg (hxne t)]
      congr 1
      have h1 := hden t
      have h2 : (1 - t ^ 2) / (1 + t ^ 2) + 1 ≠ 0 := by
        intro h; apply hxne t; linear_combination h
      rw [div_eq_iff h2]
      field_simp
      ring
  have hfg : ∀ s, f (g s) = s := by
    rintro ⟨⟨x, y⟩, hxy⟩
    by_cases hx : x = -1
    · have hy : y = 0 := by
        rw [hx] at hxy
        have : y ^ 2 = 0 := by linear_combination hxy
        exact pow_eq_zero_iff (by norm_num) |>.mp this
      simp only [g, hx, if_true, f]
      subst hx; subst hy; rfl
    · simp only [g, if_neg hx, f]
      have hx1 : x + 1 ≠ 0 := by intro h; apply hx; linear_combination h
      set t := y / (x + 1) with htdef
      have hd := hden t
      have ht : t * (x + 1) = y := div_mul_cancel₀ y hx1
      apply Subtype.ext
      simp only [Prod.mk.injEq]
      constructor
      · rw [div_eq_iff hd]
        apply mul_left_cancel₀ hx1
        linear_combination -hxy - (t * (x + 1) + y) * ht
      · rw [div_eq_iff hd]
        apply mul_left_cancel₀ (pow_ne_zero 2 hx1)
        linear_combination (-y) * hxy + (2 * (x + 1) - y * (t * (x + 1) + y)) * ht
  have e : S ≃ Option (ZMod p) := ⟨g, f, hfg, hgf⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, ZMod.card]
