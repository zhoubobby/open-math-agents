import OMAStatements.S_arxiv_2603_13802
import Mathlib

/-- In the field `K = F[t]/(g)` the class `δ` of `D` satisfies `27 δ² = -4`, so `ω = (-1 + 9δ/2)/2` is a root of
`x² + x + 1` different from `1`: an element of order `3`. Hence `3 ∣ |K| - 1 = q^deg g - 1`, and with `q ≡ 2 (mod 3)`
this forces `deg g` to be even. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2603_13802.main := by
  intro p hp hp5 F _ _ _ hq D hD g hg hdvd
  have : Fact (Irreducible g) := ⟨hg⟩
  have hg0 : g ≠ 0 := hg.ne_zero
  have : Module.Finite F (AdjoinRoot g) := (AdjoinRoot.powerBasis hg0).finite
  have : Finite (AdjoinRoot g) := Module.finite_of_finite F
  have : Fintype (AdjoinRoot g) := Fintype.ofFinite _
  have : CharP (AdjoinRoot g) p :=
    charP_of_injective_algebraMap (algebraMap F (AdjoinRoot g)).injective p
  have h2 : (2 : AdjoinRoot g) ≠ 0 := by
    intro h
    have hc : ((2 : ℕ) : AdjoinRoot g) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (AdjoinRoot g) p] at hc
    have := Nat.le_of_dvd (by norm_num) hc
    omega
  have h3 : (3 : AdjoinRoot g) ≠ 0 := by
    intro h
    have hc : ((3 : ℕ) : AdjoinRoot g) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (AdjoinRoot g) p] at hc
    have := Nat.le_of_dvd (by norm_num) hc
    omega
  obtain ⟨δ, hδ⟩ : ∃ δ : AdjoinRoot g, δ = AdjoinRoot.mk g D := ⟨_, rfl⟩
  have h0 : (4 : AdjoinRoot g) + 27 * δ ^ 2 = 0 := by
    have h := AdjoinRoot.mk_eq_zero.mpr hdvd
    have e4 : AdjoinRoot.mk g (4 : Polynomial F) = 4 := by
      simpa using map_natCast (AdjoinRoot.mk g) 4
    have e27 : AdjoinRoot.mk g (27 : Polynomial F) = 27 := by
      simpa using map_natCast (AdjoinRoot.mk g) 27
    rw [map_add, map_mul, map_pow, e4, e27] at h
    rw [hδ]
    exact h
  obtain ⟨ω, hω⟩ : ∃ ω : AdjoinRoot g, ω = (-1 + 9 * δ / 2) / 2 := ⟨_, rfl⟩
  have ht : 4 * ω + 2 = 9 * δ := by
    rw [hω]
    field_simp
    ring
  have h16 : (16 : AdjoinRoot g) * (ω ^ 2 + ω + 1) = 0 := by
    linear_combination (3 : AdjoinRoot g) * h0 + (4 * ω + 2 + 9 * δ) * ht
  have h16ne : (16 : AdjoinRoot g) ≠ 0 := by
    have e : (16 : AdjoinRoot g) = 2 ^ 4 := by norm_num
    rw [e]
    exact pow_ne_zero 4 h2
  have hω2 : ω ^ 2 + ω + 1 = 0 := (mul_eq_zero.mp h16).resolve_left h16ne
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω2
  have hω1 : ω ≠ 1 := by
    intro h1
    rw [h1] at hω2
    apply h3
    linear_combination hω2
  have hω0 : ω ≠ 0 := by
    intro h
    rw [h] at hω3
    norm_num at hω3
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hord : orderOf ω = 3 := orderOf_eq_prime hω3 hω1
  have hdvd3 : 3 ∣ Fintype.card (AdjoinRoot g) - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one ω hω0)
  have hcard : Fintype.card (AdjoinRoot g) = Fintype.card F ^ g.natDegree := by
    rw [Module.card_eq_pow_finrank (K := F) (V := AdjoinRoot g), (AdjoinRoot.powerBasis hg0).finrank,
      AdjoinRoot.powerBasis_dim]
  rw [hcard] at hdvd3
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨m, hm⟩ := hodd
  have h4 : ∀ j : ℕ, 4 ^ j % 3 = 1 := by
    intro j
    induction j with
    | zero => rfl
    | succ k ih => rw [pow_succ]; omega
  have hmod : Fintype.card F ^ g.natDegree % 3 = 2 := by
    rw [Nat.pow_mod, hq, hm, pow_succ, pow_mul]
    have h4m := h4 m
    norm_num at h4m ⊢
    omega
  have hpos : 0 < Fintype.card F ^ g.natDegree := pow_pos Fintype.card_pos _
  omega
