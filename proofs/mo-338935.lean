import OMAStatements.S_mo_338935
import Mathlib

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_338935.main := by
  intro p hp f
  set d : ℕ := ⌈Real.sqrt (2 * p)⌉₊ - 1 with hd
  have hs0 : 0 ≤ Real.sqrt (2 * p) := Real.sqrt_nonneg _
  have hceil_pos : 1 ≤ ⌈Real.sqrt (2 * p)⌉₊ := by
    rw [Nat.one_le_ceil_iff]
    apply Real.sqrt_pos.mpr
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
    linarith
  have hd1 : ((d + 1 : ℕ) : ℝ) = ⌈Real.sqrt (2 * p)⌉₊ := by
    rw [hd, Nat.sub_add_cancel hceil_pos]
  have hdlt : (d : ℝ) < Real.sqrt (2 * p) := by
    have h1 := Nat.ceil_lt_add_one hs0
    have : (d : ℝ) = (⌈Real.sqrt (2 * p)⌉₊ : ℝ) - 1 := by
      rw [← hd1]; push_cast; ring
    linarith
  have hbig : 2 * p < (d + 1) * (d + 2) := by
    have h1 : Real.sqrt (2 * p) ≤ ((d + 1 : ℕ) : ℝ) := by rw [hd1]; exact Nat.le_ceil _
    have h2 : (2 * p : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ 2 := by
      have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * p by positivity)
      nlinarith
    have h3 : ((2 * p : ℕ) : ℝ) < (((d + 1) * (d + 2) : ℕ) : ℝ) := by
      push_cast at h2 ⊢; nlinarith
    exact_mod_cast h3
  -- index set of monomials of degree at most d
  let S : Finset (ℕ × ℕ) := (Finset.range (d + 1)).biUnion (fun k => Finset.HasAntidiagonal.antidiagonal k)
  have hSmem : ∀ q : ℕ × ℕ, q ∈ S ↔ q.1 + q.2 ≤ d := by
    intro q
    simp only [S, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, hq⟩
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
      omega
    · intro h; exact ⟨q.1 + q.2, by omega, Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩
  have hScard : 2 * S.card = (d + 1) * (d + 2) := by
    have : S.card = ∑ k ∈ Finset.range (d + 1), (k + 1) := by
      rw [Finset.card_biUnion]
      · exact Finset.sum_congr rfl (fun k _ => Finset.Nat.card_antidiagonal k)
      · intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro q hqa hqb
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hqa hqb
        exact hab (hqa.symm.trans hqb)
    rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have g := Finset.sum_range_id_mul_two (d + 1)
    simp only [Nat.add_sub_cancel] at g
    nlinarith [g]
  -- the evaluation map
  let Φ : (S → ZMod p) →ₗ[ZMod p] (ZMod p → ZMod p) :=
    { toFun := fun c x => ∑ q : S, c q * x ^ q.1.1 * f x ^ q.1.2
      map_add' := fun c c' => by funext x; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by funext x; simp [Finset.mul_sum, mul_assoc] }
  have hdim : Module.finrank (ZMod p) (ZMod p → ZMod p) < Module.finrank (ZMod p) (S → ZMod p) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, ZMod.card,
      Fintype.card_coe]
    omega
  obtain ⟨c, hcker, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hdim)
  let mono : S → (Fin 2 →₀ ℕ) := fun q => Finsupp.single 0 q.1.1 + Finsupp.single 1 q.1.2
  have hmono_inj : Function.Injective mono := by
    intro q q' h
    have h0 := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    have h1 := congrArg (fun m : Fin 2 →₀ ℕ => m 1) h
    simp [mono] at h0 h1
    exact Subtype.ext (Prod.ext h0 h1)
  let P : MvPolynomial (Fin 2) (ZMod p) := ∑ q : S, monomial (mono q) (c q)
  refine ⟨d, hdlt, P, ?_, ?_, ?_⟩
  · intro hP
    apply hc0
    funext q
    have := congrArg (coeff (mono q)) hP
    rw [coeff_zero] at this
    simp only [P, coeff_sum, coeff_monomial] at this
    rw [Finset.sum_eq_single q] at this
    · simpa using this
    · intro b _ hb
      rw [if_neg (fun h => hb (hmono_inj h))]
    · intro h; exact absurd (Finset.mem_univ q) h
  · apply (totalDegree_finset_sum _ _).trans
    apply Finset.sup_le
    intro q _
    apply (totalDegree_monomial_le _ _).trans
    have := (hSmem q.1).mp q.2
    calc ((mono q).sum fun _ e => e) = q.1.1 + q.1.2 := by
          simp only [mono]
          rw [Finsupp.sum_add_index' (by simp) (by intros; rfl), Finsupp.sum_single_index rfl,
            Finsupp.sum_single_index rfl]
      _ ≤ d := this
  · intro x
    have hx := congrFun (LinearMap.mem_ker.mp hcker) x
    have hΦ : Φ c x = ∑ q : S, c q * x ^ q.1.1 * f x ^ q.1.2 := rfl
    rw [hΦ] at hx
    calc MvPolynomial.eval ![x, f x] P = ∑ q : S, c q * x ^ q.1.1 * f x ^ q.1.2 := by
          simp only [P, map_sum, eval_monomial]
          apply Finset.sum_congr rfl
          intro q _
          simp only [mono]
          rw [Finsupp.prod_add_index' (fun a => pow_zero _) (fun a b1 b2 => pow_add _ _ _)]
          simp [Finsupp.prod_single_index]
          ring
      _ = 0 := by simpa using hx
