import OMAStatements.S_mo_414333
import Mathlib

open CategoryTheory LinearMap Module Representation
open scoped TensorProduct BigOperators

namespace Counterexample

abbrev A := ZMod 16 × ZMod 16
abbrev N := Multiplicative A
abbrev C := Multiplicative (ZMod 8)

-- The generator of C₈ acts on (ℤ/16ℤ)² by an invertible matrix.
private def rotationAdd : A ≃+ A where
  toFun x := (x.1 + 2 * x.2, 2 * x.1 + 3 * x.2)
  invFun x := (-3 * x.1 + 2 * x.2, 2 * x.1 - x.2)
  left_inv x := Prod.ext (by dsimp; ring) (by dsimp; ring)
  right_inv x := Prod.ext (by dsimp; ring) (by dsimp; ring)
  map_add' x y := Prod.ext (by dsimp; ring) (by dsimp; ring)

private def rotation : MulAut N := rotationAdd.toMultiplicative

private theorem rotation_period : rotation ^ 8 = 1 := by
  apply MulEquiv.ext
  intro x
  have h : ∀ x : A, (rotation ^ 8) (Multiplicative.ofAdd x) = Multiplicative.ofAdd x := by
    decide +kernel
  exact h x

private def act : C →* MulAut N where
  toFun j := rotation ^ (Multiplicative.toAdd j).val
  map_one' := rfl
  map_mul' a b := by
    change rotation ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val = _
    rw [ZMod.val_add]
    have h (m : ℕ) : rotation ^ m = rotation ^ (m % 8) := by
      conv_lhs => rw [← Nat.mod_add_div m 8, pow_add, pow_mul, rotation_period, one_pow, mul_one]
    rw [← h, pow_add]

abbrev P := N ⋊[act] C

private instance : Fintype P := Fintype.ofEquiv (N × C) SemidirectProduct.equivProd.symm

private theorem card_P : Nat.card P = 2048 := by
  rw [SemidirectProduct.card]
  change Nat.card (ZMod 16 × ZMod 16) * Nat.card (ZMod 8) = 2048
  norm_num [Nat.card_prod, Nat.card_zmod]

private def x : P := ⟨Multiplicative.ofAdd (2, 0), 1⟩
private def y : P := ⟨1, Multiplicative.ofAdd 2⟩
private def a1 : P := ⟨Multiplicative.ofAdd (1, 0), 1⟩
private def a2 : P := ⟨Multiplicative.ofAdd (0, 1), 1⟩
private def t : P := ⟨1, Multiplicative.ofAdd 1⟩

private theorem not_commute : x * y ≠ y * x := by decide

private theorem center_condition : ∀ z ∈ Subgroup.center P, z ^ 2 = 1 := by
  have test : ∀ z : P, z * a1 = a1 * z → z * a2 = a2 * z → z * t = t * z → z * z = 1 := by
    decide +kernel
  intro z hz
  rw [pow_two]
  exact test z ((Subgroup.mem_center_iff.mp hz a1).symm)
    ((Subgroup.mem_center_iff.mp hz a2).symm) ((Subgroup.mem_center_iff.mp hz t).symm)


-- The first three coordinates encode the square, and the other three select a root.
private abbrev Encoded := ((ZMod 8 × ZMod 8) × ZMod 4) × (ZMod 2 × ZMod 2 × ZMod 2)

private def encode (p : P) : Encoded :=
  let a := Multiplicative.toAdd p.left
  let j := Multiplicative.toAdd p.right
  let s := p * p
  let b := Multiplicative.toAdd s.left
  let k := Multiplicative.toAdd s.right
  ⟨⟨⟨(b.1.val / 2 : ℕ), (b.2.val / 2 : ℕ)⟩, (k.val / 2 : ℕ)⟩,
    ⟨(a.1.val / 8 : ℕ), (a.2.val / 8 : ℕ), (j.val / 4 : ℕ)⟩⟩

private def halveAction (j : ZMod 8) (a : A) : ZMod 8 × ZMod 8 :=
  let b := a + Multiplicative.toAdd (act (Multiplicative.ofAdd j) (Multiplicative.ofAdd a))
  ((b.1.val / 2 : ℕ), (b.2.val / 2 : ℕ))

-- Invert the halved action matrix modulo 8, then restore the three high bits.
private def decode (c : Encoded) : P :=
  let j : ZMod 8 := (c.1.2.val + 4 * c.2.2.2.val : ℕ)
  let u := halveAction j (1, 0)
  let v := halveAction j (0, 1)
  let i := (u.1 * v.2 - v.1 * u.2)⁻¹
  let a := i * (v.2 * c.1.1.1 - v.1 * c.1.1.2)
  let b := i * (u.1 * c.1.1.2 - u.2 * c.1.1.1)
  ⟨Multiplicative.ofAdd ((a.val + 8 * c.2.1.val : ℕ), (b.val + 8 * c.2.2.1.val : ℕ)),
    Multiplicative.ofAdd j⟩

private def encodeEquiv : P ≃ Encoded where
  toFun := encode
  invFun := decode
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def shiftX : Encoded ≃ Encoded where
  toFun e := (((e.1.1.1 + 1, e.1.1.2), e.1.2), e.2)
  invFun e := (((e.1.1.1 - 1, e.1.1.2), e.1.2), e.2)
  left_inv e := by simp
  right_inv e := by simp

private def shiftY : Encoded ≃ Encoded where
  toFun e := (((5 * e.1.1.1, 5 * e.1.1.2), e.1.2 + 1), e.2)
  invFun e := (((5 * e.1.1.1, 5 * e.1.1.2), e.1.2 - 1), e.2)
  left_inv e := by
    have h : (5 : ZMod 8) * 5 = 1 := by decide
    simp [← mul_assoc, h]
  right_inv e := by
    have h : (5 : ZMod 8) * 5 = 1 := by decide
    simp [← mul_assoc, h]

private def permX : P ≃ P := encodeEquiv.trans (shiftX.trans encodeEquiv.symm)
private def permY : P ≃ P := encodeEquiv.trans (shiftY.trans encodeEquiv.symm)

private theorem permX_sq : ∀ p : P, permX p * permX p = x * (p * p) := by
  decide +kernel

private theorem permY_sq : ∀ p : P, permY p * permY p = y * (p * p) := by
  decide +kernel

private theorem trace_flip_map {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (f : V →ₗ[ℂ] V) :
    LinearMap.trace ℂ (V ⊗[ℂ] V)
      ((TensorProduct.comm ℂ V V).toLinearMap.comp (TensorProduct.map f f)) =
    LinearMap.trace ℂ V (f * f) := by
  classical
  let b := Module.finBasis ℂ V
  rw [LinearMap.trace_eq_matrix_trace ℂ (b.tensorProduct b),
    LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.toMatrix_mul]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Matrix.mul_apply,
    LinearMap.toMatrix_apply, Basis.tensorProduct_apply, LinearMap.comp_apply,
    TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
    Basis.tensorProduct_repr_tmul_apply]
  congr 1
  funext i
  congr 1
  funext j
  ring

private theorem rank_one_tensor_invariants {G : Type} [Group G] [Fintype G]
    (V : FDRep ℂ G) [Simple V] (hreal : ∀ g, (V.character g).im = 0) :
    finrank ℂ (invariants (tprod V.ρ V.ρ)) = 1 := by
  classical
  have hcard : (Nat.card G : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := G)).ne'
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hcard
  have hnorm := (FDRep.simple_iff_char_is_norm_one V).mp (inferInstance : Simple V)
  let W : FDRep ℂ G := FDRep.of (Representation.dual V.ρ)
  have : Simple W := by
    apply (FDRep.simple_iff_char_is_norm_one W).mpr
    simpa only [W, FDRep.char_dual, inv_inv, mul_comm] using hnorm
  have hsum : (∑ g : G, V.character g * V.character g) ≠ 0 := by
    obtain ⟨g, hg⟩ : ∃ g, V.character g ≠ 0 := by
      by_contra! hz
      apply hcard
      simpa [hz] using hnorm.symm
    have hr : (V.character g).re ≠ 0 := by
      intro hz
      apply hg
      apply Complex.ext <;> simp [hz, hreal]
    have hpos : 0 < ∑ a : G, (V.character a).re * (V.character a).re :=
      Finset.sum_pos' (fun a _ => mul_self_nonneg _) ⟨g, Finset.mem_univ g, mul_self_pos.mpr hr⟩
    intro hz
    have he := congrArg Complex.re hz
    simp only [Complex.re_sum, Complex.mul_re, hreal, mul_zero, sub_zero, Complex.zero_re] at he
    exact hpos.ne' he
  have ho := FDRep.char_orthonormal V W
  simp only [W, FDRep.char_dual, inv_inv] at ho
  have hiso : Nonempty (V ≅ W) := by
    by_contra hn
    rw [if_neg hn] at ho
    exact (mul_ne_zero (inv_ne_zero hcard) hsum) ho
  have hf := Representation.card_inv_mul_sum_char_eq_finrank (tprod V.ρ V.ρ)
  simp only [Representation.char_tensor, Pi.mul_apply] at hf
  have hh : (Nat.card G : ℂ)⁻¹ * ∑ g : G, V.character g * V.character g = 1 :=
    by simpa only [W, if_pos hiso] using ho
  change (Nat.card G : ℂ)⁻¹ * ∑ g : G, V.character g * V.character g = _ at hf
  rw [hh] at hf
  exact_mod_cast hf.symm

-- On the one-dimensional invariant subspace, the tensor flip is an involution.
private theorem sum_character_squares_ne_zero {G : Type} [Group G] [Fintype G]
    (V : FDRep ℂ G) [Simple V] (hreal : ∀ g, (V.character g).im = 0) :
    (∑ g : G, V.character (g * g)) ≠ 0 := by
  classical
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := G)).ne'
  let : Invertible (Fintype.card G : ℂ) := invertibleOfNonzero hcard
  let T := V ⊗[ℂ] V
  let τ := tprod V.ρ V.ρ
  let S := invariants τ
  let swap := (TensorProduct.comm ℂ V V).toLinearMap
  have hdim : finrank ℂ S = 1 := rank_one_tensor_invariants V hreal
  have hcomm (g : G) (z : T) : τ g (swap z) = swap (τ g z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add a b ha hb => simp [ha, hb]
  have hswap (z : T) : swap (swap z) = z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add a b ha hb => simp [ha, hb]
  let F : T →ₗ[ℂ] S := (swap.comp τ.averageMap).codRestrict S (fun z g => by
    rw [LinearMap.comp_apply, hcomm, averageMap_invariant τ z g])
  have hF (a : S) : ((F.comp S.subtype) a : T) = swap a := by
    change swap (τ.averageMap (a : T)) = swap a
    rw [averageMap_id τ a a.property]
  have hF2 : (F.comp S.subtype) * (F.comp S.subtype) = 1 := by
    ext a
    change ((F.comp S.subtype) ((F.comp S.subtype) a) : T) = a
    rw [hF, hF, hswap]
  obtain ⟨c, hc, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hdim (F.comp S.subtype)
  have hc_ne : c ≠ 0 := by
    intro hn
    rw [hc, hn, zero_smul, zero_mul] at hF2
    have ht := congrArg (LinearMap.trace ℂ S) hF2
    simp [hdim] at ht
  have hfac : swap.comp τ.averageMap = S.subtype.comp F := rfl
  have htrace : LinearMap.trace ℂ T (swap.comp τ.averageMap) ≠ 0 := by
    rw [hfac, LinearMap.trace_comp_comm', hc]
    simpa [hdim] using hc_ne
  have havg : τ.averageMap = ⅟(Fintype.card G : ℂ) • ∑ g : G, τ g := by
    simp [Representation.averageMap, GroupAlgebra.average, map_sum]
  apply fun hz => htrace ?_
  rw [havg, LinearMap.comp_smul, ← Module.End.mul_eq_comp, Finset.mul_sum, map_smul, map_sum]
  have he (g : G) : LinearMap.trace ℂ T (swap.comp (τ g)) = V.character (g * g) := by
    rw [FDRep.character, map_mul]
    exact trace_flip_map (V.ρ g)
  change (⅟(Fintype.card G : ℂ)) • (∑ g : G, LinearMap.trace ℂ T (swap.comp (τ g))) = 0
  rw [Finset.sum_congr rfl (fun g _ => he g), hz, smul_zero]

private theorem acts_trivially_of_square_permutation {G : Type} [Group G] [Fintype G]
    (V : FDRep ℂ G) [Simple V] (hreal : ∀ g, (V.character g).im = 0)
    (x : G) (p : G ≃ G) (hp : ∀ g, p g * p g = x * (g * g)) : V.ρ x = 1 := by
  classical
  let F : V →ₗ[ℂ] V := ∑ g : G, V.ρ (g * g)
  have hn : F ≠ 0 := by
    intro he
    apply sum_character_squares_ne_zero V hreal
    simpa [F, FDRep.character] using congrArg (LinearMap.trace ℂ V) he
  have hleft : V.ρ x * F = F := by
    simp_rw [F, Finset.mul_sum, ← map_mul, ← hp]
    exact p.bijective.sum_comp (fun g => V.ρ (g * g))
  have hcentral (a : G) : V.ρ a * F = F * V.ρ a := by
    simp_rw [F, Finset.mul_sum, Finset.sum_mul, ← map_mul]
    let e := MulAut.conj a
    have he (g : G) : a * (g * g) = (e g * e g) * a := by
      rw [← map_mul e]
      simp [e, MulAut.conj_apply, mul_assoc]
    simp_rw [he]
    exact e.bijective.sum_comp (fun g => V.ρ (g * g * a))
  let f : V ⟶ V := ⟨InducedCategory.homMk (ModuleCat.ofHom F), fun g => by
    ext : 2
    exact DFunLike.congr_fun (hcentral g).symm _⟩
  have hf : f ≠ 0 := by
    intro hf
    apply hn
    exact congrArg (fun f : V ⟶ V => f.hom.hom.hom) hf
  have : IsIso f := isIso_of_hom_simple hf
  have hsurj : Function.Surjective F := (FDRep.isoToLinearEquiv (asIso f)).surjective
  ext v
  obtain ⟨w, rfl⟩ := hsurj v
  exact DFunLike.congr_fun hleft w

end Counterexample

open Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414333.main) := by
  intro h
  have pgroup : IsPGroup 2 P := IsPGroup.of_card (n := 11) (by rw [card_P]; norm_num)
  have hx : x ∈ OMA.S_mo_414333.realKernel P := by
    intro V hV hreal
    let : Simple V := hV
    exact acts_trivially_of_square_permutation V hreal x permX permX_sq
  have hy : y ∈ OMA.S_mo_414333.realKernel P := by
    intro V hV hreal
    let : Simple V := hV
    exact acts_trivially_of_square_permutation V hreal y permY permY_sq
  exact not_commute (h P pgroup center_condition x hx y hy)
