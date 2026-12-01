import OMAStatements.S_mo_198735
import Mathlib

universe u

/-- Dual numbers `a + b ε` over `ℚ_[2]` whose constant term `a` is a 2-adic integer. -/
def OMA.A198735 : Subring (DualNumber ℚ_[2]) where
  carrier := {x | ‖x.fst‖ ≤ 1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, TrivSqZeroExt.fst_mul, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, TrivSqZeroExt.fst_add] at *
    exact (Padic.nonarchimedean _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, TrivSqZeroExt.fst_neg, norm_neg] at *
    exact ha

/-- A local ring with a nonunit `t` and a nonzero `e` divisible by every power of `t` is not Noetherian (Krull's
intersection theorem) and its completion map kills `e`, so it is not injective, hence not faithfully flat. -/
theorem OMA.key198735 (B : Type u) [CommRing B] [IsLocalRing B] (t e : B) (ht : ¬ IsUnit t) (he : e ≠ 0)
    (hdiv : ∀ n : ℕ, ∃ y : B, e = t ^ n * y) :
    ¬ IsNoetherianRing B ∧
      ¬ (algebraMap B (AdicCompletion (IsLocalRing.maximalIdeal B) B)).FaithfullyFlat := by
  have htm : t ∈ IsLocalRing.maximalIdeal B := (IsLocalRing.mem_maximalIdeal t).mpr (mem_nonunits_iff.mpr ht)
  have hen : ∀ n : ℕ, e ∈ IsLocalRing.maximalIdeal B ^ n := by
    intro n
    obtain ⟨y, hy⟩ := hdiv n
    rw [hy]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow htm n)
  constructor
  · intro hN
    have hk := Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal B) Ideal.IsPrime.ne_top'
    have h1 : e ∈ ⨅ i : ℕ, IsLocalRing.maximalIdeal B ^ i := Ideal.mem_iInf.mpr hen
    rw [hk] at h1
    exact he (Ideal.mem_bot.mp h1)
  · intro hff
    have hinj := hff.injective
    have hz : algebraMap B (AdicCompletion (IsLocalRing.maximalIdeal B) B) e = 0 := by
      rw [AdicCompletion.algebraMap_apply]
      show AdicCompletion.of (IsLocalRing.maximalIdeal B) B e = 0
      apply AdicCompletion.ext
      intro n
      have key : (IsLocalRing.maximalIdeal B ^ n • ⊤ : Ideal B) = IsLocalRing.maximalIdeal B ^ n := by
        rw [Ideal.smul_eq_mul, Ideal.mul_top]
      rw [AdicCompletion.of_apply, AdicCompletion.val_zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, key]
      exact hen n
    exact he (hinj (hz.trans (map_zero _).symm))

/-- The counterexample, in every universe: the ring `OMA.A198735` lifted to `Type u`, with `t = 2` and `e = ε`. -/
theorem OMA.counter198735
    (h : ∀ (A : Type u) [CommRing A] [IsLocalRing A], ¬ IsNoetherianRing A →
      (algebraMap A (AdicCompletion (IsLocalRing.maximalIdeal A) A)).FaithfullyFlat) : False := by
  have hmem : ∀ x : OMA.A198735, ‖(x : DualNumber ℚ_[2]).fst‖ ≤ 1 := fun x => x.2
  have hunit : ∀ x : OMA.A198735, IsUnit x ↔ ‖(x : DualNumber ℚ_[2]).fst‖ = 1 := by
    intro x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hx
      have h1 : (x : DualNumber ℚ_[2]).fst * (y : DualNumber ℚ_[2]).fst = 1 := by
        have h0 := congrArg (fun z : OMA.A198735 => (z : DualNumber ℚ_[2]).fst) hy
        simpa using h0
      have h2 : ‖(x : DualNumber ℚ_[2]).fst‖ * ‖(y : DualNumber ℚ_[2]).fst‖ = 1 := by
        rw [← norm_mul, h1, norm_one]
      have h3 := mul_le_mul_of_nonneg_left (hmem y) (norm_nonneg (x : DualNumber ℚ_[2]).fst)
      exact le_antisymm (hmem x) (by linarith)
    · intro hx
      have hne : (x : DualNumber ℚ_[2]).fst ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hx
        exact zero_ne_one hx
      have hy : (x : DualNumber ℚ_[2])⁻¹ ∈ OMA.A198735 := by
        show ‖((x : DualNumber ℚ_[2])⁻¹).fst‖ ≤ 1
        rw [TrivSqZeroExt.fst_inv, norm_inv, hx, inv_one]
      exact isUnit_iff_exists_inv.mpr ⟨⟨_, hy⟩, Subtype.ext (TrivSqZeroExt.mul_inv_cancel hne)⟩
  have : IsLocalRing OMA.A198735 := by
    apply IsLocalRing.of_nonunits_add
    intro a b ha hb
    rw [mem_nonunits_iff, hunit] at ha hb ⊢
    have ha' : ‖(a : DualNumber ℚ_[2]).fst‖ < 1 := lt_of_le_of_ne (hmem a) ha
    have hb' : ‖(b : DualNumber ℚ_[2]).fst‖ < 1 := lt_of_le_of_ne (hmem b) hb
    have hab : ‖((a + b : OMA.A198735) : DualNumber ℚ_[2]).fst‖ ≤
        max ‖(a : DualNumber ℚ_[2]).fst‖ ‖(b : DualNumber ℚ_[2]).fst‖ := by
      rw [Subring.coe_add, TrivSqZeroExt.fst_add]
      exact Padic.nonarchimedean _ _
    exact ne_of_lt (lt_of_le_of_lt hab (max_lt ha' hb'))
  have h2 : ‖(2 : ℚ_[2])‖ < 1 := by
    have h0 := Padic.norm_p_lt_one (p := 2)
    simpa using h0
  obtain ⟨t, ht⟩ : ∃ t : OMA.A198735, (t : DualNumber ℚ_[2]) = TrivSqZeroExt.inl 2 :=
    ⟨⟨TrivSqZeroExt.inl 2, by
      show ‖(TrivSqZeroExt.inl (2 : ℚ_[2]) : DualNumber ℚ_[2]).fst‖ ≤ 1
      rw [TrivSqZeroExt.fst_inl]; exact h2.le⟩, rfl⟩
  have hinr : ∀ b : ℚ_[2], (TrivSqZeroExt.inr b : DualNumber ℚ_[2]) ∈ OMA.A198735 := by
    intro b
    show ‖(TrivSqZeroExt.inr b : DualNumber ℚ_[2]).fst‖ ≤ 1
    rw [TrivSqZeroExt.fst_inr, norm_zero]; exact zero_le_one
  have htu : ¬ IsUnit t := by
    rw [hunit, ht, TrivSqZeroExt.fst_inl]
    exact ne_of_lt h2
  have hene : (⟨TrivSqZeroExt.inr 1, hinr 1⟩ : OMA.A198735) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun z : OMA.A198735 => (z : DualNumber ℚ_[2]).snd) h0
    simp at h1
  have hdiv : ∀ n : ℕ, ∃ y : OMA.A198735, (⟨TrivSqZeroExt.inr 1, hinr 1⟩ : OMA.A198735) = t ^ n * y := by
    intro n
    refine ⟨⟨TrivSqZeroExt.inr ((2 : ℚ_[2]) ^ n)⁻¹, hinr _⟩, Subtype.ext ?_⟩
    rw [Subring.coe_mul, Subring.coe_pow, ht]
    show (TrivSqZeroExt.inr 1 : DualNumber ℚ_[2]) =
      TrivSqZeroExt.inl 2 ^ n * TrivSqZeroExt.inr ((2 : ℚ_[2]) ^ n)⁻¹
    rw [TrivSqZeroExt.inl_pow, TrivSqZeroExt.inl_mul_inr, smul_eq_mul,
      mul_inv_cancel₀ (pow_ne_zero n two_ne_zero)]
  -- move to the universe of the statement
  let e : ULift.{u} OMA.A198735 ≃+* OMA.A198735 := ULift.ringEquiv
  have : IsLocalRing (ULift.{u} OMA.A198735) := e.symm.isLocalRing
  have hres := OMA.key198735 (ULift.{u} OMA.A198735) (e.symm t) (e.symm ⟨TrivSqZeroExt.inr 1, hinr 1⟩)
    (fun hu => htu (by simpa using hu.map e))
    (fun h0 => hene (by simpa using congrArg e h0))
    (fun n => by
      obtain ⟨y, hy⟩ := hdiv n
      exact ⟨e.symm y, by rw [hy, map_mul, map_pow]⟩)
  exact hres.2 (h (ULift.{u} OMA.A198735) hres.1)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_198735.main) := fun h => OMA.counter198735 h
