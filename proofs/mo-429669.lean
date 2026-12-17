import OMAStatements.S_mo_429669

namespace OMA.P_mo_429669

open OMA.S_mo_429669

abbrev AllPath (V : Type) [Quiver.{0} V] : Type := Σ a b : V, Quiver.Path a b

/-- The path algebra of a quiver `V` over a commutative ring `K`. -/
structure PathAlgebra (K : Type) [CommRing K] (V : Type) [Quiver.{0} V] : Type where
  toFinsupp : AllPath V →₀ K

namespace PathAlgebra

variable {K : Type} [CommRing K] {V : Type} [Quiver.{0} V]

/-- The coefficient of a path `q` in an element `f` of the path algebra. -/
noncomputable def coeff (f : PathAlgebra K V) (q : AllPath V) : K :=
  f.toFinsupp q

/-- The basis element `r • q` supported on a single path `q`. -/
noncomputable def single (q : AllPath V) (r : K) : PathAlgebra K V :=
  ⟨Finsupp.single q r⟩

noncomputable instance : Zero (PathAlgebra K V) := ⟨⟨0⟩⟩
noncomputable instance : Add (PathAlgebra K V) := ⟨fun f g => ⟨f.toFinsupp + g.toFinsupp⟩⟩
noncomputable instance : Neg (PathAlgebra K V) := ⟨fun f => ⟨-f.toFinsupp⟩⟩
noncomputable instance : Sub (PathAlgebra K V) := ⟨fun f g => ⟨f.toFinsupp - g.toFinsupp⟩⟩
noncomputable instance : SMul ℕ (PathAlgebra K V) := ⟨fun n f => ⟨n • f.toFinsupp⟩⟩
noncomputable instance : SMul ℤ (PathAlgebra K V) := ⟨fun n f => ⟨n • f.toFinsupp⟩⟩
noncomputable instance : SMul K (PathAlgebra K V) := ⟨fun r f => ⟨r • f.toFinsupp⟩⟩

noncomputable instance : AddCommGroup (PathAlgebra K V) :=
  Function.Injective.addCommGroup PathAlgebra.toFinsupp
    (fun {a b} h => by cases a; cases b; cases h; rfl)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

noncomputable instance : Module K (PathAlgebra K V) :=
  Function.Injective.module K
    { toFun := PathAlgebra.toFinsupp, map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun {a b} h => by cases a; cases b; cases h; rfl)
    (fun _ _ => rfl)

noncomputable def mulPaths : AllPath V → AllPath V → K → K → AllPath V →₀ K
  | ⟨a, b, γ⟩, ⟨c, d, δ⟩, r, s =>
    letI := Classical.propDecidable
    if h : b = c then
      Finsupp.single ⟨a, d, γ.comp (h ▸ δ)⟩ (r * s)
    else 0

noncomputable def mulFinsupp (f g : AllPath V →₀ K) : AllPath V →₀ K :=
  f.sum fun p r => g.sum fun q s => mulPaths p q r s

noncomputable def oneFinsupp [Fintype V] : AllPath V →₀ K :=
  ∑ v : V, Finsupp.single ⟨v, v, Quiver.Path.nil⟩ 1

noncomputable instance [Fintype V] : One (PathAlgebra K V) := ⟨⟨oneFinsupp⟩⟩
noncomputable instance : Mul (PathAlgebra K V) := ⟨fun f g => ⟨mulFinsupp f.toFinsupp g.toFinsupp⟩⟩

noncomputable instance [Fintype V] : Ring (PathAlgebra K V) :=
  let mp_zero_l (p q : AllPath V) (s : K) : mulPaths p q (0 : K) s = 0 := by
    rcases p with ⟨a, b, γ⟩; rcases q with ⟨c, d, δ⟩
    dsimp [mulPaths]; split_ifs <;> simp only [zero_mul, Finsupp.single_zero]
  let mp_zero_r (p q : AllPath V) (r : K) : mulPaths p q r (0 : K) = 0 := by
    rcases p with ⟨a, b, γ⟩; rcases q with ⟨c, d, δ⟩
    dsimp [mulPaths]; split_ifs <;> simp only [mul_zero, Finsupp.single_zero]
  let mp_add_l (p q : AllPath V) (r₁ r₂ s : K) :
      mulPaths p q (r₁ + r₂) s = mulPaths p q r₁ s + mulPaths p q r₂ s := by
    rcases p with ⟨a, b, γ⟩; rcases q with ⟨c, d, δ⟩
    dsimp [mulPaths]; split_ifs
    · rw [add_mul, Finsupp.single_add]
    · rw [add_zero]
  let mp_add_r (p q : AllPath V) (r s₁ s₂ : K) :
      mulPaths p q r (s₁ + s₂) = mulPaths p q r s₁ + mulPaths p q r s₂ := by
    rcases p with ⟨a, b, γ⟩; rcases q with ⟨c, d, δ⟩
    dsimp [mulPaths]; split_ifs
    · rw [mul_add, Finsupp.single_add]
    · rw [add_zero]
  let mf_single_l (p : AllPath V) (r : K) (g : AllPath V →₀ K) :
      mulFinsupp (Finsupp.single p r) g = g.sum fun q s => mulPaths p q r s := by
    unfold mulFinsupp
    rw [Finsupp.sum_single_index]
    exact Finset.sum_eq_zero fun q _ => mp_zero_l p q _
  let mf_single_r (f : AllPath V →₀ K) (q : AllPath V) (s : K) :
      mulFinsupp f (Finsupp.single q s) = f.sum fun p r => mulPaths p q r s := by
    unfold mulFinsupp; congr 1; refine funext fun p => funext fun r => ?_
    exact Finsupp.sum_single_index (mp_zero_r p q r)
  let mf_add_l (f₁ f₂ g : AllPath V →₀ K) :
      mulFinsupp (f₁ + f₂) g = mulFinsupp f₁ g + mulFinsupp f₂ g := by
    unfold mulFinsupp
    rw [Finsupp.sum_add_index']
    · intro p; exact Finset.sum_eq_zero fun q _ => mp_zero_l p q _
    · intro p r₁ r₂
      change (g.sum fun q s => mulPaths p q (r₁ + r₂) s) =
        (g.sum fun q s => mulPaths p q r₁ s) + (g.sum fun q s => mulPaths p q r₂ s)
      rw [← Finsupp.sum_add]
      exact Finsupp.sum_congr fun q _ => mp_add_l p q r₁ r₂ (g q)
  let mf_add_r (f g₁ g₂ : AllPath V →₀ K) :
      mulFinsupp f (g₁ + g₂) = mulFinsupp f g₁ + mulFinsupp f g₂ := by
    unfold mulFinsupp
    calc (f.sum fun p r => (g₁ + g₂).sum fun q s => mulPaths p q r s)
        = f.sum fun p r => (g₁.sum fun q s => mulPaths p q r s) + (g₂.sum fun q s => mulPaths p q r s) := by
            congr 1; refine funext fun p => funext fun r => ?_
            rw [Finsupp.sum_add_index']
            · intro q; exact mp_zero_r p q r
            · intro q s₁ s₂; exact mp_add_r p q r s₁ s₂
      _ = mulFinsupp f g₁ + mulFinsupp f g₂ := Finsupp.sum_add
  let mf_zero_l (g : AllPath V →₀ K) : mulFinsupp 0 g = 0 := by
    unfold mulFinsupp; exact Finsupp.sum_zero_index
  let mf_zero_r (f : AllPath V →₀ K) : mulFinsupp f 0 = 0 := by
    unfold mulFinsupp
    exact Finset.sum_eq_zero fun p _ => Finsupp.sum_zero_index
  let mp_assoc (p q t : AllPath V) (a b c : K) :
      mulFinsupp (mulPaths p q a b) (Finsupp.single t c) =
        mulFinsupp (Finsupp.single p a) (mulPaths q t b c) := by
    rcases p with ⟨p1, p2, gp⟩; rcases q with ⟨q1, q2, gq⟩; rcases t with ⟨t1, t2, gt⟩
    dsimp [mulPaths]
    split_ifs with hpq hqt hqt2
    · subst hpq; subst hqt
      rw [mf_single_l, mf_single_r]
      rw [Finsupp.sum_single_index]
      · rw [Finsupp.sum_single_index]
        · dsimp [mulPaths]
          simp only [if_true, mul_assoc, Quiver.Path.comp_assoc]
        · exact mp_zero_l _ _ _
      · exact mp_zero_r _ _ _
    · subst hpq
      rw [mf_single_l]
      rw [Finsupp.sum_single_index]
      · rw [mf_zero_r]
        dsimp [mulPaths]; simp only [dif_neg hqt]
      · exact mp_zero_r _ _ _
    · subst hqt2
      rw [mf_zero_l, mf_single_r]
      rw [Finsupp.sum_single_index]
      · dsimp [mulPaths]; simp only [dif_neg hpq]
      · exact mp_zero_l _ _ _
    · rw [mf_zero_l, mf_zero_r]
  { mul := fun a b => ⟨mulFinsupp a.toFinsupp b.toFinsupp⟩
    one := ⟨oneFinsupp⟩
    mul_assoc := fun a b c => by
      cases a with | mk fa => cases b with | mk fb => cases c with | mk fc =>
      refine congrArg PathAlgebra.mk ?_
      change mulFinsupp (mulFinsupp fa fb) fc = mulFinsupp fa (mulFinsupp fb fc)
      induction fa using Finsupp.induction_linear with
      | zero => rw [mf_zero_l, mf_zero_l, mf_zero_l]
      | add f₁ f₂ ih₁ ih₂ => rw [mf_add_l, mf_add_l, mf_add_l, ih₁, ih₂]
      | single p r =>
        induction fb using Finsupp.induction_linear with
        | zero => rw [mf_zero_r, mf_zero_l, mf_zero_r]
        | add g₁ g₂ ih₁ ih₂ => rw [mf_add_r, mf_add_l, mf_add_l, mf_add_r, ih₁, ih₂]
        | single q s =>
          induction fc using Finsupp.induction_linear with
          | zero => rw [mf_zero_r, mf_zero_r, mf_zero_r]
          | add h₁ h₂ ih₁ ih₂ => rw [mf_add_r, mf_add_r, mf_add_r, ih₁, ih₂]
          | single t u =>
            have hpq : mulFinsupp (Finsupp.single p r) (Finsupp.single q s) = mulPaths p q r s := by
              rw [mf_single_l]; exact Finsupp.sum_single_index (mp_zero_r p q r)
            have hqt : mulFinsupp (Finsupp.single q s) (Finsupp.single t u) = mulPaths q t s u := by
              rw [mf_single_l]; exact Finsupp.sum_single_index (mp_zero_r q t s)
            rw [hpq, hqt]
            exact mp_assoc p q t r s u
    one_mul := fun a => by
      cases a with | mk fa =>
      refine congrArg PathAlgebra.mk ?_
      change mulFinsupp (oneFinsupp (K := K)) fa = fa
      unfold oneFinsupp
      induction fa using Finsupp.induction_linear with
      | zero => exact mf_zero_r _
      | add f₁ f₂ ih₁ ih₂ => rw [mf_add_r, ih₁, ih₂]
      | single q b =>
        rcases q with ⟨q1, q2, gq⟩
        rw [mf_single_r]
        let := Classical.decEq V
        have hsum : ∀ s : Finset V,
            (∑ v ∈ s, Finsupp.single (⟨v, v, Quiver.Path.nil⟩ : AllPath V) (1 : K)).sum
              (fun p r => mulPaths p ⟨q1, q2, gq⟩ r b) =
            if q1 ∈ s then Finsupp.single ⟨q1, q2, gq⟩ b else 0 := by
          intro s
          induction s using Finset.induction_on with
          | empty => rw [Finset.sum_empty, Finsupp.sum_zero_index, if_neg (Finset.notMem_empty q1)]
          | @insert v s hv ih =>
            rw [Finset.sum_insert hv, Finsupp.sum_add_index']
            · have hs0 :
                  (Finsupp.single (⟨v, v, Quiver.Path.nil⟩ : AllPath V) (1 : K)).sum
                    (fun p r => mulPaths p ⟨q1, q2, gq⟩ r b) =
                  mulPaths ⟨v, v, Quiver.Path.nil⟩ ⟨q1, q2, gq⟩ 1 b :=
                Finsupp.sum_single_index (mp_zero_l ⟨v, v, Quiver.Path.nil⟩ ⟨q1, q2, gq⟩ b)
              rw [hs0, ih]
              dsimp [mulPaths]
              by_cases hq : v = q1
              · subst hq
                rw [dif_pos rfl, one_mul, Quiver.Path.nil_comp,
                  if_pos (Finset.mem_insert_self _ _), if_neg hv, add_zero]
              · rw [dif_neg hq, zero_add]
                simp [Finset.mem_insert, Ne.symm hq]
            · intro p; exact mp_zero_l p _ _
            · intro p r₁ r₂; exact mp_add_l p _ _ _ _
        have h := hsum Finset.univ
        rw [if_pos (Finset.mem_univ q1)] at h
        exact h
    mul_one := fun a => by
      cases a with | mk fa =>
      refine congrArg PathAlgebra.mk ?_
      change mulFinsupp fa (oneFinsupp (K := K)) = fa
      unfold oneFinsupp
      induction fa using Finsupp.induction_linear with
      | zero => exact mf_zero_l _
      | add f₁ f₂ ih₁ ih₂ => rw [mf_add_l, ih₁, ih₂]
      | single p a =>
        rcases p with ⟨p1, p2, gp⟩
        rw [mf_single_l]
        let := Classical.decEq V
        have hsum : ∀ s : Finset V,
            (∑ v ∈ s, Finsupp.single (⟨v, v, Quiver.Path.nil⟩ : AllPath V) (1 : K)).sum
              (fun q t => mulPaths ⟨p1, p2, gp⟩ q a t) =
            if p2 ∈ s then Finsupp.single ⟨p1, p2, gp⟩ a else 0 := by
          intro s
          induction s using Finset.induction_on with
          | empty => rw [Finset.sum_empty, Finsupp.sum_zero_index, if_neg (Finset.notMem_empty p2)]
          | @insert v s hv ih =>
            rw [Finset.sum_insert hv, Finsupp.sum_add_index']
            · have hs0 :
                  (Finsupp.single (⟨v, v, Quiver.Path.nil⟩ : AllPath V) (1 : K)).sum
                    (fun q t => mulPaths ⟨p1, p2, gp⟩ q a t) =
                  mulPaths ⟨p1, p2, gp⟩ ⟨v, v, Quiver.Path.nil⟩ a 1 :=
                Finsupp.sum_single_index (mp_zero_r ⟨p1, p2, gp⟩ ⟨v, v, Quiver.Path.nil⟩ a)
              rw [hs0, ih]
              dsimp [mulPaths]
              by_cases hp : p2 = v
              · subst hp
                rw [dif_pos rfl, mul_one,
                  if_pos (Finset.mem_insert_self _ _), if_neg hv, add_zero]
                rfl
              · rw [dif_neg hp, zero_add]
                simp [Finset.mem_insert, hp]
            · intro q; exact mp_zero_r _ q _
            · intro q s₁ s₂; exact mp_add_r _ q _ _ _
        have h := hsum Finset.univ
        rw [if_pos (Finset.mem_univ p2)] at h
        exact h
    left_distrib := fun a b c => by
      cases a; cases b; cases c; exact congrArg PathAlgebra.mk (mf_add_r _ _ _)
    right_distrib := fun a b c => by
      cases a; cases b; cases c; exact congrArg PathAlgebra.mk (mf_add_l _ _ _)
    zero_mul := fun a => by
      cases a; exact congrArg PathAlgebra.mk (mf_zero_l _)
    mul_zero := fun a => by
      cases a; exact congrArg PathAlgebra.mk (mf_zero_r _)
    natCast := fun n => (n : K) • ⟨oneFinsupp⟩
    natCast_zero := by
      change ((0 : ℕ) : K) • (⟨oneFinsupp⟩ : PathAlgebra K V) = 0
      rw [Nat.cast_zero, zero_smul]
    natCast_succ := fun n => by
      change ((n + 1 : ℕ) : K) • (⟨oneFinsupp⟩ : PathAlgebra K V) =
        ((n : ℕ) : K) • (⟨oneFinsupp⟩ : PathAlgebra K V) + ⟨oneFinsupp⟩
      rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    intCast := fun z => (z : K) • ⟨oneFinsupp⟩
    intCast_ofNat := fun n => by
      change ((n : ℤ) : K) • (⟨oneFinsupp⟩ : PathAlgebra K V) =
        ((n : ℕ) : K) • (⟨oneFinsupp⟩ : PathAlgebra K V)
      rw [Int.cast_natCast]
    intCast_negSucc := fun n => by
      change (Int.negSucc n : K) • (⟨oneFinsupp⟩ : PathAlgebra K V) =
        -(((n + 1 : ℕ) : K) • (⟨oneFinsupp⟩ : PathAlgebra K V))
      rw [Int.cast_negSucc, neg_smul] }

noncomputable instance [Fintype V] : Algebra K (PathAlgebra K V) :=
  let mp_zero_l (p q : AllPath V) (s : K) : mulPaths p q (0 : K) s = 0 := by
    rcases p with ⟨a, b, γ⟩; rcases q with ⟨c, d, δ⟩
    dsimp [mulPaths]; split_ifs <;> simp only [zero_mul, Finsupp.single_zero]
  let mp_zero_r (p q : AllPath V) (r : K) : mulPaths p q r (0 : K) = 0 := by
    rcases p with ⟨a, b, γ⟩; rcases q with ⟨c, d, δ⟩
    dsimp [mulPaths]; split_ifs <;> simp only [mul_zero, Finsupp.single_zero]
  let smul_mp (r : K) (p q : AllPath V) (a b : K) :
      mulPaths p q (r • a) b = r • mulPaths p q a b := by
    rcases p with ⟨p1, p2, gp⟩; rcases q with ⟨q1, q2, gq⟩
    dsimp [mulPaths]; split_ifs
    · rw [Finsupp.smul_single, smul_eq_mul, mul_assoc]
    · rw [smul_zero]
  let mp_smul (r : K) (p q : AllPath V) (a b : K) :
      mulPaths p q a (r • b) = r • mulPaths p q a b := by
    rcases p with ⟨p1, p2, gp⟩; rcases q with ⟨q1, q2, gq⟩
    dsimp [mulPaths]; split_ifs
    · rw [Finsupp.smul_single, smul_eq_mul, mul_left_comm]
    · rw [smul_zero]
  let smul_mf (r : K) (f g : AllPath V →₀ K) :
      mulFinsupp (r • f) g = r • mulFinsupp f g := by
    unfold mulFinsupp
    rw [Finsupp.sum_smul_index']
    · rw [Finsupp.smul_sum]
      refine Finsupp.sum_congr fun p _ => ?_
      rw [Finsupp.smul_sum]
      exact Finsupp.sum_congr fun q _ => smul_mp r p q (f p) (g q)
    · intro p; exact Finset.sum_eq_zero fun q _ => mp_zero_l p q _
  let mf_smul (r : K) (f g : AllPath V →₀ K) :
      mulFinsupp f (r • g) = r • mulFinsupp f g := by
    unfold mulFinsupp
    rw [Finsupp.smul_sum]
    refine Finsupp.sum_congr fun p _ => ?_
    rw [Finsupp.sum_smul_index']
    · rw [Finsupp.smul_sum]
      exact Finsupp.sum_congr fun q _ => mp_smul r p q (f p) (g q)
    · intro q; exact mp_zero_r p q (f p)
  { algebraMap :=
      { toFun := fun r => r • (1 : PathAlgebra K V)
        map_one' := one_smul K _
        map_mul' := fun r s => by
          have h1mul : mulFinsupp (oneFinsupp (K := K) (V := V)) oneFinsupp = oneFinsupp := by
            have h := _root_.one_mul (1 : PathAlgebra K V)
            exact congrArg PathAlgebra.toFinsupp h
          change (⟨(r * s) • oneFinsupp (K := K) (V := V)⟩ : PathAlgebra K V) =
            ⟨mulFinsupp (r • oneFinsupp) (s • oneFinsupp)⟩
          congr 1
          rw [smul_mf, mf_smul, smul_smul, h1mul]
        map_zero' := zero_smul K _
        map_add' := fun r s => add_smul r s _ }
    commutes' := fun r f => by
      cases f with | mk fa =>
      have h1 : mulFinsupp (oneFinsupp (K := K) (V := V)) fa = fa :=
        congrArg PathAlgebra.toFinsupp (_root_.one_mul (⟨fa⟩ : PathAlgebra K V))
      have h2 : mulFinsupp fa (oneFinsupp (K := K) (V := V)) = fa :=
        congrArg PathAlgebra.toFinsupp (_root_.mul_one (⟨fa⟩ : PathAlgebra K V))
      change (⟨mulFinsupp (r • oneFinsupp) fa⟩ : PathAlgebra K V) = ⟨mulFinsupp fa (r • oneFinsupp)⟩
      congr 1
      rw [smul_mf, mf_smul, h1, h2]
    smul_def' := fun r f => by
      cases f with | mk fa =>
      have h1 : mulFinsupp (oneFinsupp (K := K) (V := V)) fa = fa :=
        congrArg PathAlgebra.toFinsupp (_root_.one_mul (⟨fa⟩ : PathAlgebra K V))
      change (⟨r • fa⟩ : PathAlgebra K V) = ⟨mulFinsupp (r • oneFinsupp) fa⟩
      congr 1
      rw [smul_mf, h1] }

end PathAlgebra

section PathAlgebraLemmas

variable {K : Type} [CommRing K] {V : Type} [Quiver.{0} V]

private lemma pathAlg_ext {f g : PathAlgebra K V}
    (h : ∀ q : AllPath V, PathAlgebra.coeff f q = PathAlgebra.coeff g q) : f = g := by
  cases f; cases g; congr 1; exact Finsupp.ext h

private lemma coeff_zero (q : AllPath V) : PathAlgebra.coeff (0 : PathAlgebra K V) q = 0 := rfl

private lemma coeff_add (f g : PathAlgebra K V) (q : AllPath V) :
    PathAlgebra.coeff (f + g) q = PathAlgebra.coeff f q + PathAlgebra.coeff g q := rfl

private lemma coeff_neg (f : PathAlgebra K V) (q : AllPath V) :
    PathAlgebra.coeff (-f) q = -PathAlgebra.coeff f q := rfl

private lemma coeff_sub (f g : PathAlgebra K V) (q : AllPath V) :
    PathAlgebra.coeff (f - g) q = PathAlgebra.coeff f q - PathAlgebra.coeff g q := rfl

private lemma coeff_smul (r : K) (f : PathAlgebra K V) (q : AllPath V) :
    PathAlgebra.coeff (r • f) q = r * PathAlgebra.coeff f q := rfl

private lemma coeff_single_self (q : AllPath V) (r : K) :
    PathAlgebra.coeff (PathAlgebra.single q r) q = r := by
  simp [PathAlgebra.coeff, PathAlgebra.single]

private lemma coeff_single_ne {p q : AllPath V} (h : p ≠ q) (r : K) :
    PathAlgebra.coeff (PathAlgebra.single p r) q = 0 := by
  simp [PathAlgebra.coeff, PathAlgebra.single, h]

private lemma single_add (q : AllPath V) (r s : K) :
    PathAlgebra.single q (r + s) = PathAlgebra.single q r + PathAlgebra.single q s := by
  apply pathAlg_ext; intro t
  rw [coeff_add]
  by_cases h : q = t
  · subst h; simp [coeff_single_self]
  · simp [coeff_single_ne h]

private lemma single_zero (q : AllPath V) :
    (PathAlgebra.single q (0 : K) : PathAlgebra K V) = 0 := by
  apply pathAlg_ext; intro t
  change Finsupp.single q (0 : K) t = (0 : AllPath V →₀ K) t
  simp

private lemma smul_single (c r : K) (q : AllPath V) :
    c • PathAlgebra.single q r = PathAlgebra.single q (c * r) := by
  apply pathAlg_ext; intro t
  rw [coeff_smul]
  by_cases h : q = t
  · subst h; simp [coeff_single_self]
  · simp [coeff_single_ne h]

private lemma toFinsupp_sum {ι : Type*} (s : Finset ι) (f : ι → PathAlgebra K V) :
    (∑ i ∈ s, f i).toFinsupp = ∑ i ∈ s, (f i).toFinsupp := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    change (f i).toFinsupp + (∑ j ∈ s, f j).toFinsupp = _
    rw [ih]

private lemma coeff_sum {ι : Type*} (s : Finset ι) (f : ι → PathAlgebra K V) (q : AllPath V) :
    PathAlgebra.coeff (∑ i ∈ s, f i) q = ∑ i ∈ s, PathAlgebra.coeff (f i) q := by
  change (∑ i ∈ s, f i).toFinsupp q = _
  rw [toFinsupp_sum, Finsupp.finsetSum_apply]
  rfl

private lemma one_eq_sum [Fintype V] :
    (1 : PathAlgebra K V) = ∑ v : V, PathAlgebra.single ⟨v, v, Quiver.Path.nil⟩ 1 := by
  apply pathAlg_ext; intro q
  change PathAlgebra.oneFinsupp q = (∑ v : V, PathAlgebra.single ⟨v, v, Quiver.Path.nil⟩ 1).toFinsupp q
  rw [toFinsupp_sum]
  rfl

private lemma mul_single_same (a b c : V) (γ : Quiver.Path a b) (δ : Quiver.Path b c) (r s : K) :
    (PathAlgebra.single ⟨a, b, γ⟩ r : PathAlgebra K V) * PathAlgebra.single ⟨b, c, δ⟩ s =
      PathAlgebra.single ⟨a, c, γ.comp δ⟩ (r * s) := by
  have mp_zero_r (p q : AllPath V) (r' : K) : PathAlgebra.mulPaths p q r' (0 : K) = 0 := by
    rcases p with ⟨x, y, α⟩; rcases q with ⟨z, w, β⟩
    dsimp [PathAlgebra.mulPaths]; split_ifs <;> simp only [mul_zero, Finsupp.single_zero]
  have mp_zero_l (p q : AllPath V) (s' : K) : PathAlgebra.mulPaths p q (0 : K) s' = 0 := by
    rcases p with ⟨x, y, α⟩; rcases q with ⟨z, w, β⟩
    dsimp [PathAlgebra.mulPaths]; split_ifs <;> simp only [zero_mul, Finsupp.single_zero]
  apply congrArg PathAlgebra.mk
  change PathAlgebra.mulFinsupp (Finsupp.single ⟨a, b, γ⟩ r) (Finsupp.single ⟨b, c, δ⟩ s) =
    Finsupp.single ⟨a, c, γ.comp δ⟩ (r * s)
  unfold PathAlgebra.mulFinsupp
  by_cases hr : r = 0
  · subst hr
    have hl : (fun p' r' => (Finsupp.single ⟨b, c, δ⟩ s).sum (fun q' s' => PathAlgebra.mulPaths p' q' r' s')) ⟨a, b, γ⟩ 0 = 0 :=
      Finset.sum_eq_zero fun q _ => mp_zero_l _ q _
    simp only [Finsupp.single_zero, zero_mul, Finsupp.sum_zero_index]
  · by_cases hs : s = 0
    · subst hs
      simp only [Finsupp.single_zero, mul_zero, Finsupp.sum]
      simp
    · rw [Finsupp.sum, Finsupp.support_single_ne_zero _ hr, Finset.sum_singleton, Finsupp.single_eq_same]
      rw [Finsupp.sum, Finsupp.support_single_ne_zero _ hs, Finset.sum_singleton, Finsupp.single_eq_same]
      dsimp [PathAlgebra.mulPaths]
      rw [if_pos rfl]

private lemma mul_single_ne {a b c d : V} (h : b ≠ c) (γ : Quiver.Path a b) (δ : Quiver.Path c d)
    (r s : K) :
    (PathAlgebra.single ⟨a, b, γ⟩ r : PathAlgebra K V) * PathAlgebra.single ⟨c, d, δ⟩ s = 0 := by
  have mp_zero_r (p q : AllPath V) (r' : K) : PathAlgebra.mulPaths p q r' (0 : K) = 0 := by
    rcases p with ⟨x, y, α⟩; rcases q with ⟨z, w, β⟩
    dsimp [PathAlgebra.mulPaths]; split_ifs <;> simp only [mul_zero, Finsupp.single_zero]
  have mp_zero_l (p q : AllPath V) (s' : K) : PathAlgebra.mulPaths p q (0 : K) s' = 0 := by
    rcases p with ⟨x, y, α⟩; rcases q with ⟨z, w, β⟩
    dsimp [PathAlgebra.mulPaths]; split_ifs <;> simp only [zero_mul, Finsupp.single_zero]
  apply congrArg PathAlgebra.mk
  change PathAlgebra.mulFinsupp (Finsupp.single ⟨a, b, γ⟩ r) (Finsupp.single ⟨c, d, δ⟩ s) = 0
  unfold PathAlgebra.mulFinsupp
  by_cases hr : r = 0
  · subst hr; simp
  · by_cases hs : s = 0
    · subst hs; simp only [Finsupp.single_zero, Finsupp.sum]; simp
    · rw [Finsupp.sum, Finsupp.support_single_ne_zero _ hr, Finset.sum_singleton, Finsupp.single_eq_same]
      rw [Finsupp.sum, Finsupp.support_single_ne_zero _ hs, Finset.sum_singleton, Finsupp.single_eq_same]
      dsimp [PathAlgebra.mulPaths]
      rw [dif_neg h]

private lemma eq_sum_support (f : PathAlgebra K V) :
    f = ∑ q ∈ f.toFinsupp.support, PathAlgebra.single q (PathAlgebra.coeff f q) := by
  apply pathAlg_ext; intro t
  rw [coeff_sum]
  change f.toFinsupp t = ∑ q ∈ f.toFinsupp.support, Finsupp.single q (f.toFinsupp q) t
  conv_lhs => rw [← Finsupp.sum_single f.toFinsupp, Finsupp.sum, Finsupp.finsetSum_apply]

/-- Predicate that every nonzero path in `f` has length at least `k`. -/
private def IsLenGe (k : ℕ) (f : PathAlgebra K V) : Prop :=
  ∀ q : AllPath V, PathAlgebra.coeff f q ≠ 0 → k ≤ q.2.2.length

private lemma isLenGe_zero (f : PathAlgebra K V) : IsLenGe 0 f := fun _ _ => Nat.zero_le _

private lemma isLenGe_mono {k m : ℕ} (hkm : k ≤ m) {f : PathAlgebra K V} (hf : IsLenGe m f) :
    IsLenGe k f := fun q hq => le_trans hkm (hf q hq)

private lemma isLenGe_add {k : ℕ} {f g : PathAlgebra K V} (hf : IsLenGe k f) (hg : IsLenGe k g) :
    IsLenGe k (f + g) := by
  intro q hq
  rw [coeff_add] at hq
  by_cases h1 : PathAlgebra.coeff f q = 0
  · rw [h1, zero_add] at hq; exact hg q hq
  · exact hf q h1

private lemma isLenGe_neg {k : ℕ} {f : PathAlgebra K V} (hf : IsLenGe k f) : IsLenGe k (-f) := by
  intro q hq
  rw [coeff_neg, neg_ne_zero] at hq
  exact hf q hq

private lemma isLenGe_sub {k : ℕ} {f g : PathAlgebra K V} (hf : IsLenGe k f) (hg : IsLenGe k g) :
    IsLenGe k (f - g) := by
  rw [sub_eq_add_neg]
  exact isLenGe_add hf (isLenGe_neg hg)

private lemma isLenGe_smul {k : ℕ} (c : K) {f : PathAlgebra K V} (hf : IsLenGe k f) :
    IsLenGe k (c • f) := by
  intro q hq
  rw [coeff_smul] at hq
  exact hf q (right_ne_zero_of_mul hq)

private lemma isLenGe_single {k : ℕ} (q : AllPath V) (r : K) (hq : k ≤ q.2.2.length) :
    IsLenGe k (PathAlgebra.single q r) := by
  intro t ht
  by_cases hqt : q = t
  · subst hqt; exact hq
  · rw [coeff_single_ne hqt] at ht; exact absurd rfl ht

private lemma mulPaths_coeff_ne_zero {p q t : AllPath V} {r s : K}
    (h : PathAlgebra.mulPaths p q r s t ≠ 0) :
    t.2.2.length = p.2.2.length + q.2.2.length := by
  rcases p with ⟨p1, p2, gp⟩
  rcases q with ⟨q1, q2, gq⟩
  dsimp [PathAlgebra.mulPaths] at h
  split_ifs at h with hpq
  · subst hpq
    by_cases ht : (⟨p1, q2, gp.comp gq⟩ : AllPath V) = t
    · rw [← ht]; simp
    · rw [Finsupp.single_eq_of_ne (Ne.symm ht)] at h
      exact absurd rfl h
  · exact absurd rfl h

private lemma isLenGe_mul {k₁ k₂ : ℕ} {f g : PathAlgebra K V}
    (hf : IsLenGe k₁ f) (hg : IsLenGe k₂ g) :
    IsLenGe (k₁ + k₂) (f * g) := by
  intro t ht
  change PathAlgebra.mulFinsupp f.toFinsupp g.toFinsupp t ≠ 0 at ht
  change (f.toFinsupp.sum fun p r => g.toFinsupp.sum fun q s => PathAlgebra.mulPaths p q r s) t ≠ 0 at ht
  rw [Finsupp.sum, Finsupp.finsetSum_apply] at ht
  obtain ⟨p, hp, hpt⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  rw [Finsupp.sum, Finsupp.finsetSum_apply] at hpt
  obtain ⟨q, hq, hqt⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpt
  have hlen := mulPaths_coeff_ne_zero hqt
  have hp' : k₁ ≤ p.2.2.length := hf p (Finsupp.mem_support_iff.mp hp)
  have hq' : k₂ ≤ q.2.2.length := hg q (Finsupp.mem_support_iff.mp hq)
  omega

private noncomputable def lenGeTwoSidedIdeal [Fintype V] (k : ℕ) : TwoSidedIdeal (PathAlgebra K V) :=
  TwoSidedIdeal.mk' {f | IsLenGe k f} (fun _ hq => absurd rfl hq)
    (fun h1 h2 => isLenGe_add h1 h2) (fun h => isLenGe_neg h)
    (fun {a b} h => by simpa using isLenGe_mul (isLenGe_zero a) h)
    (fun {a b} h => by simpa using isLenGe_mul h (isLenGe_zero b))

private lemma mem_lenGeTwoSidedIdeal [Fintype V] (k : ℕ) (f : PathAlgebra K V) :
    f ∈ lenGeTwoSidedIdeal k ↔ IsLenGe k f :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ f

end PathAlgebraLemmas

/-! ### The Heisenberg group of order 125 over ZMod 5 -/

structure Heis5 where
  i : ZMod 5
  j : ZMod 5
  k : ZMod 5
  deriving DecidableEq

private lemma heis5_ext {g h : Heis5} (hi : g.i = h.i) (hj : g.j = h.j) (hk : g.k = h.k) :
    g = h := by
  cases g; cases h; simp_all

private def heis5Mul (g h : Heis5) : Heis5 := ⟨g.i + h.i, g.j + h.j, g.k + h.k + g.i * h.j⟩
private def heis5One : Heis5 := ⟨0, 0, 0⟩
private def heis5Inv (g : Heis5) : Heis5 := ⟨-g.i, -g.j, -g.k + g.i * g.j⟩

private lemma heis5_mul_assoc (a b c : Heis5) :
    heis5Mul (heis5Mul a b) c = heis5Mul a (heis5Mul b c) := by
  apply heis5_ext <;> dsimp [heis5Mul] <;> ring
private lemma heis5_one_mul (a : Heis5) : heis5Mul heis5One a = a := by
  apply heis5_ext <;> dsimp [heis5Mul, heis5One] <;> ring
private lemma heis5_mul_one (a : Heis5) : heis5Mul a heis5One = a := by
  apply heis5_ext <;> dsimp [heis5Mul, heis5One] <;> ring
private lemma heis5_inv_mul_cancel (a : Heis5) : heis5Mul (heis5Inv a) a = heis5One := by
  apply heis5_ext <;> dsimp [heis5Mul, heis5Inv, heis5One] <;> ring

instance : Group Heis5 where
  mul := heis5Mul
  one := heis5One
  inv := heis5Inv
  mul_assoc := heis5_mul_assoc
  one_mul := heis5_one_mul
  mul_one := heis5_mul_one
  inv_mul_cancel := heis5_inv_mul_cancel

private lemma heis5_mul_def (a b : Heis5) : a * b = heis5Mul a b := rfl

private def heis5Equiv : Heis5 ≃ ZMod 5 × ZMod 5 × ZMod 5 where
  toFun g := (g.i, g.j, g.k)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv g := by cases g; rfl
  right_inv p := by rcases p with ⟨i, j, k⟩; rfl

instance : Fintype Heis5 := Fintype.ofEquiv _ heis5Equiv.symm

private lemma heis5_isPGroup : IsPGroup 5 Heis5 := by
  apply IsPGroup.of_card (n := 3)
  rw [Nat.card_eq_fintype_card, Fintype.card_congr heis5Equiv,
    Fintype.card_prod, Fintype.card_prod, ZMod.card]
  norm_num

/-! ### 13-dimensional quotient algebra R13 of F_5[Heis5] / J^4 -/

structure R13 where
  c0  : ZMod 5
  c1  : ZMod 5
  c2  : ZMod 5
  c3  : ZMod 5
  c4  : ZMod 5
  c5  : ZMod 5
  c6  : ZMod 5
  c7  : ZMod 5
  c8  : ZMod 5
  c9  : ZMod 5
  c10 : ZMod 5
  c11 : ZMod 5
  c12 : ZMod 5
  deriving DecidableEq

private lemma r13_ext {u v : R13}
    (h0 : u.c0 = v.c0) (h1 : u.c1 = v.c1) (h2 : u.c2 = v.c2)
    (h3 : u.c3 = v.c3) (h4 : u.c4 = v.c4) (h5 : u.c5 = v.c5)
    (h6 : u.c6 = v.c6) (h7 : u.c7 = v.c7) (h8 : u.c8 = v.c8)
    (h9 : u.c9 = v.c9) (h10 : u.c10 = v.c10) (h11 : u.c11 = v.c11)
    (h12 : u.c12 = v.c12) : u = v := by
  cases u; cases v; simp only [R13.mk.injEq]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

private def r13Zero : R13 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def r13One : R13 := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def r13X : R13 := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def r13Y : R13 := ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def r13Z : R13 := ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩

private def r13Add (u v : R13) : R13 :=
  ⟨u.c0 + v.c0, u.c1 + v.c1, u.c2 + v.c2, u.c3 + v.c3, u.c4 + v.c4, u.c5 + v.c5,
   u.c6 + v.c6, u.c7 + v.c7, u.c8 + v.c8, u.c9 + v.c9, u.c10 + v.c10, u.c11 + v.c11, u.c12 + v.c12⟩

private def r13Neg (u : R13) : R13 :=
  ⟨-u.c0, -u.c1, -u.c2, -u.c3, -u.c4, -u.c5, -u.c6, -u.c7, -u.c8, -u.c9, -u.c10, -u.c11, -u.c12⟩

private def r13Sub (u v : R13) : R13 := r13Add u (r13Neg v)

private def r13Smul (r : ZMod 5) (u : R13) : R13 :=
  ⟨r * u.c0, r * u.c1, r * u.c2, r * u.c3, r * u.c4, r * u.c5, r * u.c6,
   r * u.c7, r * u.c8, r * u.c9, r * u.c10, r * u.c11, r * u.c12⟩

private def r13Mul (u v : R13) : R13 :=
  ⟨u.c0 * v.c0,
   u.c0 * v.c1 + u.c1 * v.c0,
   u.c0 * v.c2 + u.c2 * v.c0,
   u.c0 * v.c3 + u.c1 * v.c1 + u.c3 * v.c0,
   u.c0 * v.c4 + u.c1 * v.c2 + u.c2 * v.c1 + u.c4 * v.c0,
   u.c0 * v.c5 + u.c2 * v.c2 + u.c5 * v.c0,
   u.c0 * v.c6 - u.c2 * v.c1 + u.c6 * v.c0,
   u.c0 * v.c7 + u.c1 * v.c3 + u.c3 * v.c1 + u.c7 * v.c0,
   u.c0 * v.c8 + u.c1 * v.c4 + u.c2 * v.c3 + u.c3 * v.c2 + u.c4 * v.c1 + u.c8 * v.c0,
   u.c0 * v.c9 + u.c1 * v.c5 + u.c2 * v.c4 + u.c4 * v.c2 + u.c5 * v.c1 + u.c9 * v.c0,
   u.c0 * v.c10 + u.c2 * v.c5 + u.c5 * v.c2 + u.c10 * v.c0,
   u.c0 * v.c11 + u.c1 * v.c6 - u.c2 * v.c1 - 2 * u.c2 * v.c3 - u.c4 * v.c1 + u.c6 * v.c1 + u.c11 * v.c0,
   u.c0 * v.c12 - u.c2 * v.c1 - u.c2 * v.c4 + u.c2 * v.c6 - 2 * u.c5 * v.c1 + u.c6 * v.c2 + u.c12 * v.c0⟩

private lemma r13_add_assoc (a b c : R13) : r13Add (r13Add a b) c = r13Add a (r13Add b c) := by
  apply r13_ext <;> dsimp [r13Add] <;> ring
private lemma r13_zero_add (a : R13) : r13Add r13Zero a = a := by
  apply r13_ext <;> dsimp [r13Add, r13Zero] <;> ring
private lemma r13_add_zero (a : R13) : r13Add a r13Zero = a := by
  apply r13_ext <;> dsimp [r13Add, r13Zero] <;> ring
private lemma r13_neg_add_cancel (a : R13) : r13Add (r13Neg a) a = r13Zero := by
  apply r13_ext <;> dsimp [r13Add, r13Neg, r13Zero] <;> ring
private lemma r13_add_comm (a b : R13) : r13Add a b = r13Add b a := by
  apply r13_ext <;> dsimp [r13Add] <;> ring
private lemma r13_nsmul_zero (a : R13) : r13Smul ((0 : ℕ) : ZMod 5) a = r13Zero := by
  apply r13_ext <;> dsimp [r13Smul, r13Zero] <;> simp
private lemma r13_nsmul_succ (n : ℕ) (a : R13) :
    r13Smul (((n + 1 : ℕ) : ZMod 5)) a = r13Add (r13Smul (n : ZMod 5) a) a := by
  apply r13_ext <;> dsimp [r13Smul, r13Add] <;> push_cast <;> ring
private lemma r13_zsmul_zero (a : R13) : r13Smul ((0 : ℤ) : ZMod 5) a = r13Zero := by
  apply r13_ext <;> dsimp [r13Smul, r13Zero] <;> simp
private lemma r13_zsmul_succ (n : ℕ) (a : R13) :
    r13Smul ((Int.ofNat n.succ : ℤ) : ZMod 5) a = r13Add (r13Smul ((Int.ofNat n : ℤ) : ZMod 5) a) a := by
  apply r13_ext <;> dsimp [r13Smul, r13Add] <;> push_cast <;> ring
private lemma r13_zsmul_neg (n : ℕ) (a : R13) :
    r13Smul ((Int.negSucc n : ℤ) : ZMod 5) a = r13Neg (r13Smul ((↑n.succ : ℤ) : ZMod 5) a) := by
  apply r13_ext <;> dsimp [r13Smul, r13Neg] <;> simp only [Int.cast_negSucc] <;> push_cast <;> ring
private lemma r13_mul_assoc (a b c : R13) : r13Mul (r13Mul a b) c = r13Mul a (r13Mul b c) := by
  apply r13_ext <;> dsimp [r13Mul] <;> ring
private lemma r13_one_mul (a : R13) : r13Mul r13One a = a := by
  apply r13_ext <;> dsimp [r13Mul, r13One] <;> ring
private lemma r13_mul_one (a : R13) : r13Mul a r13One = a := by
  apply r13_ext <;> dsimp [r13Mul, r13One] <;> ring
private lemma r13_left_distrib (a b c : R13) : r13Mul a (r13Add b c) = r13Add (r13Mul a b) (r13Mul a c) := by
  apply r13_ext <;> dsimp [r13Mul, r13Add] <;> ring
private lemma r13_right_distrib (a b c : R13) : r13Mul (r13Add a b) c = r13Add (r13Mul a c) (r13Mul b c) := by
  apply r13_ext <;> dsimp [r13Mul, r13Add] <;> ring
private lemma r13_zero_mul (a : R13) : r13Mul r13Zero a = r13Zero := by
  apply r13_ext <;> dsimp [r13Mul, r13Zero] <;> ring
private lemma r13_mul_zero (a : R13) : r13Mul a r13Zero = r13Zero := by
  apply r13_ext <;> dsimp [r13Mul, r13Zero] <;> ring
private lemma r13_natCast_zero : r13Smul ((0 : ℕ) : ZMod 5) r13One = r13Zero := by
  apply r13_ext <;> dsimp [r13Smul, r13One, r13Zero] <;> simp
private lemma r13_natCast_succ (n : ℕ) :
    r13Smul (((n + 1 : ℕ) : ZMod 5)) r13One = r13Add (r13Smul (n : ZMod 5) r13One) r13One := by
  apply r13_ext <;> dsimp [r13Smul, r13One, r13Add] <;> push_cast <;> ring
private lemma r13_intCast_ofNat (n : ℕ) :
    r13Smul ((Int.ofNat n : ℤ) : ZMod 5) r13One = r13Smul (n : ZMod 5) r13One := rfl
private lemma r13_intCast_negSucc (n : ℕ) :
    r13Smul ((Int.negSucc n : ℤ) : ZMod 5) r13One = r13Neg (r13Smul (((n + 1 : ℕ) : ZMod 5)) r13One) := by
  apply r13_ext <;> dsimp [r13Smul, r13One, r13Neg] <;> simp only [Int.cast_negSucc] <;> push_cast <;> ring
private lemma r13_smul_mul_one (r s : ZMod 5) :
    r13Smul (r * s) r13One = r13Mul (r13Smul r r13One) (r13Smul s r13One) := by
  apply r13_ext <;> dsimp [r13Smul, r13Mul, r13One] <;> ring
private lemma r13_smul_add_one (r s : ZMod 5) :
    r13Smul (r + s) r13One = r13Add (r13Smul r r13One) (r13Smul s r13One) := by
  apply r13_ext <;> dsimp [r13Smul, r13Add, r13One] <;> ring
private lemma r13_commutes_one (r : ZMod 5) (a : R13) :
    r13Mul (r13Smul r r13One) a = r13Mul a (r13Smul r r13One) := by
  apply r13_ext <;> dsimp [r13Mul, r13Smul, r13One] <;> ring
private lemma r13_smul_eq_mul_one (r : ZMod 5) (a : R13) :
    r13Smul r a = r13Mul (r13Smul r r13One) a := by
  apply r13_ext <;> dsimp [r13Smul, r13Mul, r13One] <;> ring

instance : SMul (ZMod 5) R13 := ⟨r13Smul⟩

instance : Ring R13 where
  zero := r13Zero
  one := r13One
  add := r13Add
  neg := r13Neg
  sub := r13Sub
  mul := r13Mul
  add_assoc := r13_add_assoc
  zero_add := r13_zero_add
  add_zero := r13_add_zero
  neg_add_cancel := r13_neg_add_cancel
  add_comm := r13_add_comm
  sub_eq_add_neg _ _ := rfl
  nsmul n a := r13Smul (n : ZMod 5) a
  nsmul_zero := r13_nsmul_zero
  nsmul_succ := r13_nsmul_succ
  zsmul z a := r13Smul (z : ZMod 5) a
  zsmul_zero' := r13_zsmul_zero
  zsmul_succ' := r13_zsmul_succ
  zsmul_neg' := r13_zsmul_neg
  mul_assoc := r13_mul_assoc
  one_mul := r13_one_mul
  mul_one := r13_mul_one
  left_distrib := r13_left_distrib
  right_distrib := r13_right_distrib
  zero_mul := r13_zero_mul
  mul_zero := r13_mul_zero
  natCast n := r13Smul (n : ZMod 5) r13One
  natCast_zero := r13_natCast_zero
  natCast_succ := r13_natCast_succ
  intCast z := r13Smul (z : ZMod 5) r13One
  intCast_ofNat := r13_intCast_ofNat
  intCast_negSucc := r13_intCast_negSucc

instance : Algebra (ZMod 5) R13 where
  algebraMap :=
    { toFun := fun r => r13Smul r r13One
      map_one' := r13_one_mul r13One ▸ rfl
      map_mul' := r13_smul_mul_one
      map_zero' := r13_natCast_zero
      map_add' := r13_smul_add_one }
  commutes' := r13_commutes_one
  smul_def' := r13_smul_eq_mul_one

private lemma r13_one_def : (1 : R13) = r13One := rfl
private lemma r13_zero_def : (0 : R13) = r13Zero := rfl
private lemma r13_add_def (u v : R13) : u + v = r13Add u v := rfl
private lemma r13_sub_def (u v : R13) : u - v = r13Sub u v := rfl
private lemma r13_mul_def (u v : R13) : u * v = r13Mul u v := rfl
private lemma r13_smul_def (c : ZMod 5) (u : R13) : c • u = r13Smul c u := rfl

private def r13A : R13 := 1 + r13X
private def r13B : R13 := 1 + r13Y
private def r13C : R13 := 1 + r13Z

private lemma r13A_def : r13A = r13Add r13One r13X := rfl
private lemma r13B_def : r13B = r13Add r13One r13Y := rfl
private lemma r13C_def : r13C = r13Add r13One r13Z := rfl

private lemma r13A_pow5 : r13A ^ 5 = 1 := by
  simp only [pow_succ, pow_zero, r13_mul_def, r13_one_def, r13A_def]
  apply r13_ext <;> dsimp [r13Mul, r13Add, r13One, r13X] <;> ring_nf <;> decide

private lemma r13B_pow5 : r13B ^ 5 = 1 := by
  simp only [pow_succ, pow_zero, r13_mul_def, r13_one_def, r13B_def]
  apply r13_ext <;> dsimp [r13Mul, r13Add, r13One, r13Y] <;> ring_nf <;> decide

private lemma r13C_pow5 : r13C ^ 5 = 1 := by
  simp only [pow_succ, pow_zero, r13_mul_def, r13_one_def, r13C_def]
  apply r13_ext <;> dsimp [r13Mul, r13Add, r13One, r13Z] <;> ring_nf <;> decide

private lemma r13A_comm_C : r13A * r13C = r13C * r13A := by
  rw [r13_mul_def, r13_mul_def, r13A_def, r13C_def]
  apply r13_ext <;> dsimp [r13Mul, r13Add, r13One, r13X, r13Z] <;> ring

private lemma r13B_comm_C : r13B * r13C = r13C * r13B := by
  rw [r13_mul_def, r13_mul_def, r13B_def, r13C_def]
  apply r13_ext <;> dsimp [r13Mul, r13Add, r13One, r13Y, r13Z] <;> ring

private lemma r13A_mul_B : r13A * r13B = r13C * r13B * r13A := by
  simp only [r13_mul_def, r13A_def, r13B_def, r13C_def]
  apply r13_ext <;> dsimp [r13Mul, r13Add, r13One, r13X, r13Y, r13Z] <;> ring

private lemma r13_pow_zmod (g : R13) (hg : g ^ 5 = 1) (m n : ZMod 5) :
    g ^ (m + n).val = g ^ m.val * g ^ n.val := by
  have hmod : ∀ t : ℕ, g ^ t = g ^ (t % 5) := by
    intro t
    conv_lhs => rw [← Nat.div_add_mod t 5, pow_add, pow_mul, hg, one_pow, one_mul]
  rw [← pow_add, hmod (m + n).val, hmod (m.val + n.val)]
  congr 1
  rw [ZMod.val_add]
  exact Nat.mod_mod _ 5

private lemma r13_comm_pow {u v : R13} (h : u * v = v * u) (m n : ℕ) :
    u ^ m * v ^ n = v ^ n * u ^ m :=
  (Commute.pow_pow h m n).eq

private lemma r13_pow_mul_swap (m n : ℕ) :
    r13A ^ m * r13B ^ n = r13B ^ n * r13A ^ m * r13C ^ (m * n) := by
  have hcA : Commute r13A r13C := r13A_comm_C
  have hcB : Commute r13B r13C := r13B_comm_C
  have hstep : ∀ k : ℕ, r13A * r13B ^ k = r13B ^ k * r13A * r13C ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc r13A * r13B ^ (k + 1)
          = (r13A * r13B ^ k) * r13B := by rw [pow_succ, mul_assoc]
        _ = (r13B ^ k * r13A * r13C ^ k) * r13B := by rw [ih]
        _ = r13B ^ k * r13A * (r13C ^ k * r13B) := by simp only [mul_assoc]
        _ = r13B ^ k * r13A * (r13B * r13C ^ k) := by rw [(hcB.symm.pow_left k).eq]
        _ = r13B ^ k * (r13A * r13B) * r13C ^ k := by simp only [mul_assoc]
        _ = r13B ^ k * (r13C * r13B * r13A) * r13C ^ k := by rw [r13A_mul_B]
        _ = r13B ^ k * (r13B * r13C * r13A) * r13C ^ k := by rw [hcB.symm.eq]
        _ = r13B ^ k * (r13B * (r13C * r13A)) * r13C ^ k := by simp only [mul_assoc]
        _ = r13B ^ k * (r13B * (r13A * r13C)) * r13C ^ k := by rw [hcA.symm.eq]
        _ = (r13B ^ k * r13B) * r13A * (r13C * r13C ^ k) := by simp only [mul_assoc]
        _ = r13B ^ (k + 1) * r13A * r13C ^ (k + 1) := by rw [← pow_succ, ← pow_succ']
  induction m with
  | zero => simp
  | succ m ih =>
    calc r13A ^ (m + 1) * r13B ^ n
        = r13A ^ m * (r13A * r13B ^ n) := by rw [pow_succ, mul_assoc]
      _ = r13A ^ m * (r13B ^ n * r13A * r13C ^ n) := by rw [hstep n]
      _ = (r13A ^ m * r13B ^ n) * r13A * r13C ^ n := by simp only [mul_assoc]
      _ = (r13B ^ n * r13A ^ m * r13C ^ (m * n)) * r13A * r13C ^ n := by rw [ih]
      _ = r13B ^ n * r13A ^ (m + 1) * r13C ^ ((m + 1) * n) := by
          have ha : Commute r13A (r13C ^ (m * n)) := hcA.pow_right (m * n)
          calc r13B ^ n * r13A ^ m * r13C ^ (m * n) * r13A * r13C ^ n
              = r13B ^ n * r13A ^ m * (r13C ^ (m * n) * r13A) * r13C ^ n := by simp only [mul_assoc]
            _ = r13B ^ n * r13A ^ m * (r13A * r13C ^ (m * n)) * r13C ^ n := by rw [ha.symm.eq]
            _ = r13B ^ n * (r13A ^ m * r13A) * (r13C ^ (m * n) * r13C ^ n) := by simp only [mul_assoc]
            _ = r13B ^ n * r13A ^ (m + 1) * r13C ^ ((m + 1) * n) := by
                rw [← pow_succ, ← pow_add, Nat.succ_mul]

private def heis5ToR13 : Heis5 →* R13 where
  toFun g := r13B ^ g.j.val * r13A ^ g.i.val * r13C ^ g.k.val
  map_one' := by
    change r13B ^ (0 : ZMod 5).val * r13A ^ (0 : ZMod 5).val * r13C ^ (0 : ZMod 5).val = 1
    simp
  map_mul' g h := by
    change r13B ^ (g.j + h.j).val * r13A ^ (g.i + h.i).val * r13C ^ (g.k + h.k + g.i * h.j).val =
      (r13B ^ g.j.val * r13A ^ g.i.val * r13C ^ g.k.val) *
      (r13B ^ h.j.val * r13A ^ h.i.val * r13C ^ h.k.val)
    rw [r13_pow_zmod r13B r13B_pow5, r13_pow_zmod r13A r13A_pow5,
      r13_pow_zmod r13C r13C_pow5, r13_pow_zmod r13C r13C_pow5]
    have hcA : Commute r13A r13C := r13A_comm_C
    have hcB : Commute r13B r13C := r13B_comm_C
    -- Commute C^{g.k} past B^{h.j} and A^{h.i}, and swap A^{g.i} * B^{h.j}
    calc r13B ^ g.j.val * r13B ^ h.j.val * (r13A ^ g.i.val * r13A ^ h.i.val) *
          (r13C ^ g.k.val * r13C ^ h.k.val * r13C ^ (g.i * h.j).val)
        = r13B ^ g.j.val * (r13B ^ h.j.val * r13A ^ g.i.val) * r13A ^ h.i.val *
            (r13C ^ (g.i.val * h.j.val) * r13C ^ g.k.val * r13C ^ h.k.val) := by
          have hcz : r13C ^ (g.i * h.j).val = r13C ^ (g.i.val * h.j.val) := by
            have hmod : ∀ t : ℕ, r13C ^ t = r13C ^ (t % 5) := fun t => by
              conv_lhs => rw [← Nat.div_add_mod t 5, pow_add, pow_mul, r13C_pow5, one_pow, one_mul]
            rw [hmod (g.i * h.j).val, hmod (g.i.val * h.j.val), ZMod.val_mul, Nat.mod_mod]
          rw [hcz]
          have hc1 : r13C ^ g.k.val * r13C ^ h.k.val * r13C ^ (g.i.val * h.j.val) =
              r13C ^ (g.i.val * h.j.val) * r13C ^ g.k.val * r13C ^ h.k.val := by
            rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
          rw [hc1]; simp only [mul_assoc]
      _ = r13B ^ g.j.val * (r13B ^ h.j.val * r13A ^ g.i.val * r13C ^ (g.i.val * h.j.val)) *
            r13A ^ h.i.val * r13C ^ g.k.val * r13C ^ h.k.val := by
          have h1 : r13C ^ (g.i.val * h.j.val) * r13A ^ h.i.val =
              r13A ^ h.i.val * r13C ^ (g.i.val * h.j.val) := (hcA.pow_pow h.i.val _).symm.eq
          calc r13B ^ g.j.val * (r13B ^ h.j.val * r13A ^ g.i.val) * r13A ^ h.i.val *
                (r13C ^ (g.i.val * h.j.val) * r13C ^ g.k.val * r13C ^ h.k.val)
              = r13B ^ g.j.val * (r13B ^ h.j.val * r13A ^ g.i.val) *
                  (r13A ^ h.i.val * r13C ^ (g.i.val * h.j.val)) * r13C ^ g.k.val * r13C ^ h.k.val := by
                simp only [mul_assoc]
            _ = r13B ^ g.j.val * (r13B ^ h.j.val * r13A ^ g.i.val) *
                  (r13C ^ (g.i.val * h.j.val) * r13A ^ h.i.val) * r13C ^ g.k.val * r13C ^ h.k.val := by
                rw [h1]
            _ = _ := by simp only [mul_assoc]
      _ = r13B ^ g.j.val * (r13A ^ g.i.val * r13B ^ h.j.val) *
            r13A ^ h.i.val * r13C ^ g.k.val * r13C ^ h.k.val := by
          rw [← r13_pow_mul_swap g.i.val h.j.val]
      _ = (r13B ^ g.j.val * r13A ^ g.i.val * r13C ^ g.k.val) *
            (r13B ^ h.j.val * r13A ^ h.i.val * r13C ^ h.k.val) := by
          have hb : r13C ^ g.k.val * r13B ^ h.j.val = r13B ^ h.j.val * r13C ^ g.k.val :=
            (hcB.symm.pow_pow g.k.val h.j.val).eq
          have ha : r13C ^ g.k.val * r13A ^ h.i.val = r13A ^ h.i.val * r13C ^ g.k.val :=
            (hcA.symm.pow_pow g.k.val h.i.val).eq
          calc r13B ^ g.j.val * (r13A ^ g.i.val * r13B ^ h.j.val) *
                r13A ^ h.i.val * r13C ^ g.k.val * r13C ^ h.k.val
              = r13B ^ g.j.val * r13A ^ g.i.val * r13B ^ h.j.val *
                  (r13A ^ h.i.val * r13C ^ g.k.val) * r13C ^ h.k.val := by simp only [mul_assoc]
            _ = r13B ^ g.j.val * r13A ^ g.i.val * (r13B ^ h.j.val * r13C ^ g.k.val) *
                  r13A ^ h.i.val * r13C ^ h.k.val := by
                rw [← ha]; simp only [mul_assoc]
            _ = r13B ^ g.j.val * r13A ^ g.i.val * (r13C ^ g.k.val * r13B ^ h.j.val) *
                  r13A ^ h.i.val * r13C ^ h.k.val := by rw [hb]
            _ = _ := by simp only [mul_assoc]

private abbrev KG : Type := MonoidAlgebra (ZMod 5) Heis5

private noncomputable def rho : KG →ₐ[ZMod 5] R13 :=
  MonoidAlgebra.lift (ZMod 5) R13 Heis5 heis5ToR13

private noncomputable def aug : KG →ₐ[ZMod 5] ZMod 5 :=
  MonoidAlgebra.lift (ZMod 5) (ZMod 5) Heis5 1

private noncomputable def kgA : KG := MonoidAlgebra.single ⟨1, 0, 0⟩ 1
private noncomputable def kgB : KG := MonoidAlgebra.single ⟨0, 1, 0⟩ 1
private noncomputable def kgC : KG := MonoidAlgebra.single ⟨0, 0, 1⟩ 1
private noncomputable def kgX : KG := kgA - 1
private noncomputable def kgY : KG := kgB - 1
private noncomputable def kgZ : KG := kgC - 1

private lemma rho_kgA : rho kgA = r13A := by
  unfold rho kgA
  rw [MonoidAlgebra.lift_single, one_smul]
  change r13B ^ (0 : ZMod 5).val * r13A ^ (1 : ZMod 5).val * r13C ^ (0 : ZMod 5).val = r13A
  have h0 : (0 : ZMod 5).val = 0 := rfl
  have h1 : (1 : ZMod 5).val = 1 := rfl
  simp only [h0, h1, pow_zero, pow_one, one_mul, mul_one]

private lemma rho_kgB : rho kgB = r13B := by
  unfold rho kgB
  rw [MonoidAlgebra.lift_single, one_smul]
  change r13B ^ (1 : ZMod 5).val * r13A ^ (0 : ZMod 5).val * r13C ^ (0 : ZMod 5).val = r13B
  have h0 : (0 : ZMod 5).val = 0 := rfl
  have h1 : (1 : ZMod 5).val = 1 := rfl
  simp only [h0, h1, pow_zero, pow_one, mul_one]

private lemma rho_kgC : rho kgC = r13C := by
  unfold rho kgC
  rw [MonoidAlgebra.lift_single, one_smul]
  change r13B ^ (0 : ZMod 5).val * r13A ^ (0 : ZMod 5).val * r13C ^ (1 : ZMod 5).val = r13C
  have h0 : (0 : ZMod 5).val = 0 := rfl
  have h1 : (1 : ZMod 5).val = 1 := rfl
  simp only [h0, h1, pow_zero, pow_one, one_mul, mul_one]

private lemma rho_kgX : rho kgX = r13X := by
  unfold kgX; rw [map_sub, map_one, rho_kgA]; unfold r13A; rw [add_sub_cancel_left]

private lemma rho_kgY : rho kgY = r13Y := by
  unfold kgY; rw [map_sub, map_one, rho_kgB]; unfold r13B; rw [add_sub_cancel_left]

private lemma rho_kgZ : rho kgZ = r13Z := by
  unfold kgZ; rw [map_sub, map_one, rho_kgC]; unfold r13C; rw [add_sub_cancel_left]

/-! ### Group algebra nilpotency of ker(aug) and weight filtration in KG -/

private lemma aug_single (g : Heis5) (r : ZMod 5) :
    aug (MonoidAlgebra.single g r) = r := by
  unfold aug; rw [MonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one]

private lemma aug_kgX : aug kgX = 0 := by unfold kgX kgA; rw [map_sub, map_one, aug_single]; simp
private lemma aug_kgY : aug kgY = 0 := by unfold kgY kgB; rw [map_sub, map_one, aug_single]; simp
private lemma aug_kgZ : aug kgZ = 0 := by unfold kgZ kgC; rw [map_sub, map_one, aug_single]; simp

private lemma kgA_pow5 : kgA ^ 5 = 1 := by
  unfold kgA
  rw [MonoidAlgebra.single_pow, one_pow]
  have h5 : (⟨1, 0, 0⟩ : Heis5) ^ 5 = 1 := by decide
  rw [h5]; rfl

private lemma kgB_pow5 : kgB ^ 5 = 1 := by
  unfold kgB
  rw [MonoidAlgebra.single_pow, one_pow]
  have h5 : (⟨0, 1, 0⟩ : Heis5) ^ 5 = 1 := by decide
  rw [h5]; rfl

private lemma kgC_pow5 : kgC ^ 5 = 1 := by
  unfold kgC
  rw [MonoidAlgebra.single_pow, one_pow]
  have h5 : (⟨0, 0, 1⟩ : Heis5) ^ 5 = 1 := by decide
  rw [h5]; rfl

private lemma kg_pow5_sub_one {g : KG} (hg : g ^ 5 = 1) : (g - 1) ^ 5 = 0 := by
  have h : (g - 1) + 1 = g := sub_add_cancel g 1
  have h5 : ((5 : ℕ) : KG) = 0 := by
    have hz : ((5 : ℕ) : ZMod 5) = 0 := rfl
    rw [← map_natCast (algebraMap (ZMod 5) KG) 5, hz, map_zero]
  have h10 : ((10 : ℕ) : KG) = 0 := by
    have hz : ((10 : ℕ) : ZMod 5) = 0 := rfl
    rw [← map_natCast (algebraMap (ZMod 5) KG) 10, hz, map_zero]
  have hc2 : Nat.choose 5 2 = 10 := by decide
  have hc3 : Nat.choose 5 3 = 10 := by decide
  have hc4 : Nat.choose 5 4 = 5 := by decide
  have hc5 : Nat.choose 5 5 = 1 := by decide
  have hcomm : Commute (g - 1) (1 : KG) := Commute.one_right _
  have hbin : ((g - 1) + 1) ^ 5 = (g - 1) ^ 5 + 1 := by
    rw [hcomm.add_pow, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, hc2, hc3, hc4, hc5,
      Nat.cast_one, one_pow, pow_zero, pow_one, mul_one, h5, h10, mul_zero, add_zero]
    abel
  rw [h, hg] at hbin
  exact add_right_cancel (b := (1 : KG)) (by rw [zero_add, ← hbin])

private lemma kgX_pow5 : kgX ^ 5 = 0 := kg_pow5_sub_one kgA_pow5
private lemma kgY_pow5 : kgY ^ 5 = 0 := kg_pow5_sub_one kgB_pow5
private lemma kgZ_pow5 : kgZ ^ 5 = 0 := kg_pow5_sub_one kgC_pow5

private lemma kgA_mul_kgC : kgA * kgC = kgC * kgA := by
  unfold kgA kgC; rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul]
  have h : (⟨1, 0, 0⟩ : Heis5) * ⟨0, 0, 1⟩ = ⟨0, 0, 1⟩ * ⟨1, 0, 0⟩ := by decide
  rw [h]

private lemma kgB_mul_kgC : kgB * kgC = kgC * kgB := by
  unfold kgB kgC; rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul]
  have h : (⟨0, 1, 0⟩ : Heis5) * ⟨0, 0, 1⟩ = ⟨0, 0, 1⟩ * ⟨0, 1, 0⟩ := by decide
  rw [h]

private lemma kgA_mul_kgB : kgA * kgB = kgC * kgB * kgA := by
  unfold kgA kgB kgC
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, one_mul]
  have h : (⟨1, 0, 0⟩ : Heis5) * ⟨0, 1, 0⟩ = ⟨0, 0, 1⟩ * ⟨0, 1, 0⟩ * ⟨1, 0, 0⟩ := by decide
  rw [h]

private lemma kgX_mul_kgZ : kgX * kgZ = kgZ * kgX := by
  unfold kgX kgZ
  calc (kgA - 1) * (kgC - 1)
      = kgA * kgC - kgA - kgC + 1 := by noncomm_ring
    _ = kgC * kgA - kgA - kgC + 1 := by rw [kgA_mul_kgC]
    _ = (kgC - 1) * (kgA - 1) := by noncomm_ring

private lemma kgY_mul_kgZ : kgY * kgZ = kgZ * kgY := by
  unfold kgY kgZ
  calc (kgB - 1) * (kgC - 1)
      = kgB * kgC - kgB - kgC + 1 := by noncomm_ring
    _ = kgC * kgB - kgB - kgC + 1 := by rw [kgB_mul_kgC]
    _ = (kgC - 1) * (kgB - 1) := by noncomm_ring

private lemma kgX_mul_kgY_sub :
    kgX * kgY - kgY * kgX = kgZ * (kgB * kgA) := by
  unfold kgX kgY kgZ
  calc (kgA - 1) * (kgB - 1) - (kgB - 1) * (kgA - 1)
      = kgA * kgB - kgB * kgA := by noncomm_ring
    _ = kgC * kgB * kgA - kgB * kgA := by rw [kgA_mul_kgB]
    _ = (kgC - 1) * (kgB * kgA) := by noncomm_ring

private lemma kgZ_eq_comm :
    kgZ = (kgX * kgY - kgY * kgX) * (kgA ^ 4 * kgB ^ 4) := by
  rw [kgX_mul_kgY_sub, mul_assoc]
  have hAB : (kgB * kgA) * (kgA ^ 4 * kgB ^ 4) = 1 := by
    calc kgB * kgA * (kgA ^ 4 * kgB ^ 4)
        = kgB * (kgA * kgA ^ 4) * kgB ^ 4 := by simp only [mul_assoc]
      _ = kgB * (kgA ^ 5) * kgB ^ 4 := by rw [← pow_succ']
      _ = kgB * kgB ^ 4 := by rw [kgA_pow5, mul_one]
      _ = kgB ^ 5 := by rw [← pow_succ']
      _ = 1 := kgB_pow5
  rw [hAB, mul_one]

/-- Weight filtration submodule `kgWt w` spanned by ordered monomials `kgY^j * kgX^i * kgZ^k`
with `j + i + 2 * k ≥ w`. -/
private noncomputable def kgWt (w : ℕ) : Submodule (ZMod 5) KG :=
  Submodule.span (ZMod 5)
    {u : KG | ∃ j i k : ℕ, w ≤ j + i + 2 * k ∧ u = kgY ^ j * kgX ^ i * kgZ ^ k}

private lemma kgWt_mono {w₁ w₂ : ℕ} (h : w₁ ≤ w₂) : kgWt w₂ ≤ kgWt w₁ := by
  apply Submodule.span_mono
  rintro u ⟨j, i, k, hw, rfl⟩
  exact ⟨j, i, k, le_trans h hw, rfl⟩

private lemma kgWt_eq_bot_of_17 : kgWt 17 = ⊥ := by
  rw [eq_bot_iff, kgWt, Submodule.span_le]
  rintro u ⟨j, i, k, hw, rfl⟩
  have h0 : kgY ^ j * kgX ^ i * kgZ ^ k = 0 := by
    by_cases hj : 5 ≤ j
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj
      rw [pow_add, kgY_pow5]
      simp
    · by_cases hi : 5 ≤ i
      · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le' hi
        rw [pow_add, kgX_pow5]
        simp
      · by_cases hk : 5 ≤ k
        · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
          rw [pow_add, kgZ_pow5]
          simp
        · omega
  simp [h0]

private lemma kgY_mul_mem_kgWt (w : ℕ) {u : KG} (hu : u ∈ kgWt w) : kgY * u ∈ kgWt (w + 1) := by
  refine Submodule.span_induction (p := fun u _ => kgY * u ∈ kgWt (w + 1)) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨j, i, k, hw, rfl⟩
    apply Submodule.subset_span
    refine ⟨j + 1, i, k, by omega, ?_⟩
    rw [pow_succ']; simp only [mul_assoc]
  · simp
  · intro x y _ _ hx hy; rw [mul_add]; exact (kgWt (w + 1)).add_mem hx hy
  · intro c x _ hx; rw [mul_smul_comm]; exact (kgWt (w + 1)).smul_mem c hx

private lemma kgZ_mul_mem_kgWt (w : ℕ) {u : KG} (hu : u ∈ kgWt w) : kgZ * u ∈ kgWt (w + 2) := by
  refine Submodule.span_induction (p := fun u _ => kgZ * u ∈ kgWt (w + 2)) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨j, i, k, hw, rfl⟩
    apply Submodule.subset_span
    refine ⟨j, i, k + 1, by omega, ?_⟩
    have hczY : Commute kgZ kgY := kgY_mul_kgZ.symm
    have hczX : Commute kgZ kgX := kgX_mul_kgZ.symm
    have hz1 : Commute kgZ (kgY ^ j) := hczY.pow_right j
    have hz2 : Commute kgZ (kgX ^ i) := hczX.pow_right i
    calc kgZ * (kgY ^ j * kgX ^ i * kgZ ^ k)
        = (kgZ * kgY ^ j) * kgX ^ i * kgZ ^ k := by simp only [mul_assoc]
      _ = kgY ^ j * (kgZ * kgX ^ i) * kgZ ^ k := by rw [hz1.eq]; simp only [mul_assoc]
      _ = kgY ^ j * kgX ^ i * (kgZ * kgZ ^ k) := by rw [hz2.eq]; simp only [mul_assoc]
      _ = kgY ^ j * kgX ^ i * kgZ ^ (k + 1) := by rw [pow_succ']
  · simp
  · intro x y _ _ hx hy; rw [mul_add]; exact (kgWt (w + 2)).add_mem hx hy
  · intro c x _ hx; rw [mul_smul_comm]; exact (kgWt (w + 2)).smul_mem c hx

private lemma kgX_mul_kgY_pow :
    ∀ j : ℕ, ∀ {i k w : ℕ}, w ≤ j + i + 2 * k →
      kgX * (kgY ^ j * kgX ^ i * kgZ ^ k) ∈ kgWt (w + 1) := by
  intro j
  induction j with
  | zero =>
    intro i k w hw
    simp only [pow_zero, one_mul]
    apply Submodule.subset_span
    refine ⟨0, i + 1, k, by omega, ?_⟩
    rw [pow_zero, one_mul, pow_succ', mul_assoc]
  | succ j ih =>
    intro i k w hw
    have hcomm : kgX * kgY = kgY * kgX + kgZ * (1 + kgX + kgY + kgY * kgX) := by
      have h := kgX_mul_kgY_sub
      have h1 : kgB * kgA = 1 + kgX + kgY + kgY * kgX := by unfold kgX kgY; noncomm_ring
      rw [h1] at h
      calc kgX * kgY = kgY * kgX + (kgX * kgY - kgY * kgX) := by noncomm_ring
        _ = kgY * kgX + kgZ * (1 + kgX + kgY + kgY * kgX) := by rw [h]
    have hsplit : kgX * (kgY ^ (j + 1) * kgX ^ i * kgZ ^ k) =
        (kgX * kgY) * (kgY ^ j * kgX ^ i * kgZ ^ k) := by
      rw [pow_succ']; simp only [mul_assoc]
    rw [hsplit, hcomm, add_mul]
    apply (kgWt (w + 1)).add_mem
    · have h1 : kgY * kgX * (kgY ^ j * kgX ^ i * kgZ ^ k) =
          kgY * (kgX * (kgY ^ j * kgX ^ i * kgZ ^ k)) := by simp only [mul_assoc]
      rw [h1]
      have hih : kgX * (kgY ^ j * kgX ^ i * kgZ ^ k) ∈ kgWt w := by
        rcases Nat.eq_zero_or_pos w with rfl | hwp
        · exact kgWt_mono (Nat.zero_le _) (ih (i := i) (k := k) (w := 0) (by omega))
        · exact kgWt_mono (by omega : w ≤ w - 1 + 1) (ih (i := i) (k := k) (w := w - 1) (by omega))
      exact kgY_mul_mem_kgWt w hih
    · have hrest : kgY ^ j * kgX ^ i * kgZ ^ k ∈ kgWt (w - 1) :=
        Submodule.subset_span ⟨j, i, k, by omega, rfl⟩
      have hxrest : kgX * (kgY ^ j * kgX ^ i * kgZ ^ k) ∈ kgWt w := by
        rcases Nat.eq_zero_or_pos w with rfl | hwp
        · exact kgWt_mono (Nat.zero_le _) (ih (i := i) (k := k) (w := 0) (by omega))
        · exact kgWt_mono (by omega : w ≤ w - 1 + 1) (ih (i := i) (k := k) (w := w - 1) (by omega))
      have hyrest : kgY * (kgY ^ j * kgX ^ i * kgZ ^ k) ∈ kgWt w :=
        kgWt_mono (by omega : w ≤ w - 1 + 1) (kgY_mul_mem_kgWt (w - 1) hrest)
      have hyxrest : kgY * kgX * (kgY ^ j * kgX ^ i * kgZ ^ k) ∈ kgWt (w + 1) := by
        rw [mul_assoc]; exact kgY_mul_mem_kgWt w hxrest
      have hsum : (1 + kgX + kgY + kgY * kgX) * (kgY ^ j * kgX ^ i * kgZ ^ k) ∈ kgWt (w - 1) := by
        rw [add_mul, add_mul, add_mul, one_mul]
        refine (kgWt (w - 1)).add_mem ?_ (kgWt_mono (by omega : w - 1 ≤ w + 1) hyxrest)
        refine (kgWt (w - 1)).add_mem ?_ (kgWt_mono (by omega : w - 1 ≤ w) hyrest)
        exact (kgWt (w - 1)).add_mem hrest (kgWt_mono (by omega : w - 1 ≤ w) hxrest)
      have hz := kgZ_mul_mem_kgWt (w - 1) hsum
      have hmul : kgZ * (1 + kgX + kgY + kgY * kgX) * (kgY ^ j * kgX ^ i * kgZ ^ k) =
          kgZ * ((1 + kgX + kgY + kgY * kgX) * (kgY ^ j * kgX ^ i * kgZ ^ k)) := by
        simp only [mul_assoc]
      rw [hmul]
      exact kgWt_mono (by omega : w + 1 ≤ w - 1 + 2) hz

private lemma kgX_mul_mem_kgWt (w : ℕ) {u : KG} (hu : u ∈ kgWt w) : kgX * u ∈ kgWt (w + 1) := by
  refine Submodule.span_induction (p := fun u _ => kgX * u ∈ kgWt (w + 1)) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨j, i, k, hw, rfl⟩; exact kgX_mul_kgY_pow j hw
  · simp
  · intro x y _ _ hx hy; rw [mul_add]; exact (kgWt (w + 1)).add_mem hx hy
  · intro c x _ hx; rw [mul_smul_comm]; exact (kgWt (w + 1)).smul_mem c hx

private lemma kgZ_pow_mul_mem_kgWt (k w : ℕ) {v : KG} (hv : v ∈ kgWt w) :
    kgZ ^ k * v ∈ kgWt (2 * k + w) := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    have h := kgZ_mul_mem_kgWt (2 * k + w) ih
    rwa [Nat.mul_succ, add_right_comm]

private lemma kgX_pow_mul_mem_kgWt (i w : ℕ) {v : KG} (hv : v ∈ kgWt w) :
    kgX ^ i * v ∈ kgWt (i + w) := by
  induction i with
  | zero => simpa using hv
  | succ i ih =>
    rw [pow_succ', mul_assoc]
    have h := kgX_mul_mem_kgWt (i + w) ih
    rwa [add_right_comm]

private lemma kgY_pow_mul_mem_kgWt (j w : ℕ) {v : KG} (hv : v ∈ kgWt w) :
    kgY ^ j * v ∈ kgWt (j + w) := by
  induction j with
  | zero => simpa using hv
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    have h := kgY_mul_mem_kgWt (j + w) ih
    rwa [add_right_comm]

private lemma kgWt_mul_kgWt (w₁ w₂ : ℕ) {u v : KG} (hu : u ∈ kgWt w₁) (hv : v ∈ kgWt w₂) :
    u * v ∈ kgWt (w₁ + w₂) := by
  refine Submodule.span_induction (p := fun u _ => u * v ∈ kgWt (w₁ + w₂)) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨j, i, k, hw, rfl⟩
    have h1 := kgZ_pow_mul_mem_kgWt k w₂ hv
    have h2 := kgX_pow_mul_mem_kgWt i (2 * k + w₂) h1
    have h3 := kgY_pow_mul_mem_kgWt j (i + (2 * k + w₂)) h2
    simp only [mul_assoc] at h3 ⊢
    exact kgWt_mono (by omega) h3
  · simp
  · intro x y _ _ hx hy; rw [add_mul]; exact (kgWt (w₁ + w₂)).add_mem hx hy
  · intro c x _ hx; rw [smul_mul_assoc]; exact (kgWt (w₁ + w₂)).smul_mem c hx

private lemma single_heis5_eq (g : Heis5) :
    (MonoidAlgebra.single g 1 : KG) = kgB ^ g.j.val * kgA ^ g.i.val * kgC ^ g.k.val := by
  have hg : g = (⟨0, 1, 0⟩ : Heis5) ^ g.j.val * (⟨1, 0, 0⟩ : Heis5) ^ g.i.val *
      (⟨0, 0, 1⟩ : Heis5) ^ g.k.val := by
    have hpj : ∀ t : ℕ, (⟨0, 1, 0⟩ : Heis5) ^ t = ⟨0, (t : ZMod 5), 0⟩ := fun t => by
      induction t with
      | zero => rfl
      | succ t ih => rw [pow_succ, ih, heis5_mul_def]; apply heis5_ext <;> dsimp [heis5Mul] <;> push_cast <;> ring
    have hpi : ∀ t : ℕ, (⟨1, 0, 0⟩ : Heis5) ^ t = ⟨(t : ZMod 5), 0, 0⟩ := fun t => by
      induction t with
      | zero => rfl
      | succ t ih => rw [pow_succ, ih, heis5_mul_def]; apply heis5_ext <;> dsimp [heis5Mul] <;> push_cast <;> ring
    have hpk : ∀ t : ℕ, (⟨0, 0, 1⟩ : Heis5) ^ t = ⟨0, 0, (t : ZMod 5)⟩ := fun t => by
      induction t with
      | zero => rfl
      | succ t ih => rw [pow_succ, ih, heis5_mul_def]; apply heis5_ext <;> dsimp [heis5Mul] <;> push_cast <;> ring
    rw [hpj, hpi, hpk, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      heis5_mul_def, heis5_mul_def]
    apply heis5_ext <;> dsimp [heis5Mul] <;> ring
  conv_lhs => rw [hg]
  unfold kgB kgA kgC
  rw [MonoidAlgebra.single_pow, MonoidAlgebra.single_pow, MonoidAlgebra.single_pow,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
  simp only [one_pow, one_mul]

private lemma pow_one_add_sub_one_mem_kgWt1 {w : KG} (hw : w ∈ kgWt 1) :
    ∀ n : ℕ, (1 + w) ^ n - 1 ∈ kgWt 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hid : (1 + w) ^ (n + 1) - 1 = (1 + w) ^ n - 1 + w * ((1 + w) ^ n - 1) + w := by
      rw [pow_succ']; noncomm_ring
    rw [hid]
    refine (kgWt 1).add_mem ((kgWt 1).add_mem ih ?_) hw
    exact kgWt_mono (by omega : 1 ≤ 1 + 1) (kgWt_mul_kgWt 1 1 hw ih)

private lemma single_sub_one_mem_kgWt1 (g : Heis5) :
    (MonoidAlgebra.single g 1 - 1 : KG) ∈ kgWt 1 := by
  rw [single_heis5_eq]
  have hB : kgB = 1 + kgY := by unfold kgY; noncomm_ring
  have hA : kgA = 1 + kgX := by unfold kgX; noncomm_ring
  have hC : kgC = 1 + kgZ := by unfold kgZ; noncomm_ring
  have hY1 : kgY ∈ kgWt 1 := Submodule.subset_span ⟨1, 0, 0, by omega, by simp⟩
  have hX1 : kgX ∈ kgWt 1 := Submodule.subset_span ⟨0, 1, 0, by omega, by simp⟩
  have hZ1 : kgZ ∈ kgWt 1 := Submodule.subset_span ⟨0, 0, 1, by omega, by simp⟩
  set u := kgB ^ g.j.val - 1
  set v := kgA ^ g.i.val - 1
  set w := kgC ^ g.k.val - 1
  have hu : u ∈ kgWt 1 := by simpa [u, hB] using pow_one_add_sub_one_mem_kgWt1 hY1 g.j.val
  have hv : v ∈ kgWt 1 := by simpa [v, hA] using pow_one_add_sub_one_mem_kgWt1 hX1 g.i.val
  have hw : w ∈ kgWt 1 := by simpa [w, hC] using pow_one_add_sub_one_mem_kgWt1 hZ1 g.k.val
  have hid : kgB ^ g.j.val * kgA ^ g.i.val * kgC ^ g.k.val - 1 =
      u + v + w + u * v + u * w + v * w + u * (v * w) := by
    have hb : kgB ^ g.j.val = 1 + u := by simp [u]
    have ha : kgA ^ g.i.val = 1 + v := by simp [v]
    have hc : kgC ^ g.k.val = 1 + w := by simp [w]
    rw [hb, ha, hc]; noncomm_ring
  rw [hid]
  have huv : u * v ∈ kgWt 1 := kgWt_mono (by omega : 1 ≤ 1 + 1) (kgWt_mul_kgWt 1 1 hu hv)
  have huw : u * w ∈ kgWt 1 := kgWt_mono (by omega : 1 ≤ 1 + 1) (kgWt_mul_kgWt 1 1 hu hw)
  have hvw : v * w ∈ kgWt 1 := kgWt_mono (by omega : 1 ≤ 1 + 1) (kgWt_mul_kgWt 1 1 hv hw)
  have huvw : u * (v * w) ∈ kgWt 1 := kgWt_mono (by omega : 1 ≤ 1 + 1) (kgWt_mul_kgWt 1 1 hu hvw)
  exact (kgWt 1).add_mem ((kgWt 1).add_mem ((kgWt 1).add_mem ((kgWt 1).add_mem
    ((kgWt 1).add_mem ((kgWt 1).add_mem hu hv) hw) huv) huw) hvw) huvw

private lemma aug_zero_mem_kgWt1 {u : KG} (hu : aug u = 0) : u ∈ kgWt 1 := by
  have hsum : u = ∑ g ∈ u.coeff.support, u.coeff g • (MonoidAlgebra.single g 1 - 1 : KG) := by
    have h0 : ∑ g ∈ u.coeff.support, u.coeff g = 0 := by
      have h1 : aug u = ∑ g ∈ u.coeff.support, u.coeff g := by
        conv_lhs => rw [← u.sum_coeff_single, Finsupp.sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        unfold aug
        rw [MonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one]
      rw [← h1]; exact hu
    calc u = ∑ g ∈ u.coeff.support, MonoidAlgebra.single g (u.coeff g) := by
            conv_lhs => rw [← u.sum_coeff_single, Finsupp.sum]
      _ = ∑ g ∈ u.coeff.support, u.coeff g • (MonoidAlgebra.single g 1 - 1 : KG) +
            (∑ g ∈ u.coeff.support, u.coeff g) • (1 : KG) := by
          rw [Finset.sum_smul]
          simp only [smul_sub, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [Finset.sum_sub_distrib, sub_add_cancel]
      _ = ∑ g ∈ u.coeff.support, u.coeff g • (MonoidAlgebra.single g 1 - 1 : KG) := by
          rw [h0, zero_smul, add_zero]
  rw [hsum]
  exact Submodule.sum_mem _ fun g _ => (kgWt 1).smul_mem _ (single_sub_one_mem_kgWt1 g)

private lemma mem_kgWt_pow {u : KG} (hu : u ∈ kgWt 1) : ∀ n : ℕ, u ^ n ∈ kgWt n
  | 0 => by
    rw [pow_zero]
    apply Submodule.subset_span
    exact ⟨0, 0, 0, by omega, by simp⟩
  | n + 1 => by
    rw [pow_succ', add_comm n 1]
    exact kgWt_mul_kgWt 1 n hu (mem_kgWt_pow hu n)

private lemma aug_zero_nilpotent {u : KG} (hu : aug u = 0) : u ^ 17 = 0 := by
  have h1 := mem_kgWt_pow (aug_zero_mem_kgWt1 hu) 17
  rw [kgWt_eq_bot_of_17] at h1
  simpa using h1

private lemma kg_idempotent {e : KG} (he : e * e = e) : e = 0 ∨ e = 1 := by
  have he_pow : ∀ n : ℕ, 1 ≤ n → e ^ n = e := fun n hn => by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hnp
      · simp
      · rw [pow_succ, ih hnp, he]
  have h1e_idem : (1 - e) * (1 - e) = 1 - e := by
    calc (1 - e) * (1 - e) = 1 - e - e + e * e := by noncomm_ring
      _ = 1 - e := by rw [he]; noncomm_ring
  have h1e_pow : ∀ n : ℕ, 1 ≤ n → (1 - e) ^ n = 1 - e := fun n hn => by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hnp
      · simp
      · rw [pow_succ, ih hnp, h1e_idem]
  have haug : aug e * aug e = aug e := by rw [← map_mul, he]
  have h01 : aug e = 0 ∨ aug e = 1 := by
    have hmul : aug e * (aug e - 1) = 0 := by
      calc aug e * (aug e - 1) = aug e * aug e - aug e := by ring
        _ = 0 := by rw [haug, sub_self]
    have hcases : ∀ x : ZMod 5, x * (x - 1) = 0 → x = 0 ∨ x = 1 := by decide
    exact hcases (aug e) hmul
  rcases h01 with h0 | h1
  · left
    rw [← he_pow 17 (by omega)]
    exact aug_zero_nilpotent h0
  · right
    have haug1 : aug (1 - e) = 0 := by rw [map_sub, map_one, h1, sub_self]
    have hsub : 1 - e = 0 := by
      rw [← h1e_pow 17 (by omega)]
      exact aug_zero_nilpotent haug1
    exact (sub_eq_zero.mp hsub).symm

/-! ### Augmentation power ideal InJPow and R13 filtration -/

inductive InJPow : ℕ → KG → Prop
  | zero (u : KG) : InJPow 0 u
  | one {u : KG} (hu : aug u = 0) : InJPow 1 u
  | mul {k m : ℕ} {u v : KG} : InJPow k u → InJPow m v → InJPow (k + m) (u * v)
  | add {k : ℕ} {u v : KG} : InJPow k u → InJPow k v → InJPow k (u + v)
  | smul {k : ℕ} (c : ZMod 5) {u : KG} : InJPow k u → InJPow k (c • u)

private lemma inJPow_succ_imp {k : ℕ} {u : KG} (hu : InJPow (k + 1) u) : InJPow k u := by
  suffices h : ∀ m u, InJPow m u → ∀ k, m = k + 1 → InJPow k u from h (k + 1) u hu k rfl
  intro m u h
  induction h with
  | zero u => intro k hk; omega
  | one hu => intro k hk; cases hk; exact InJPow.zero _
  | mul ha hb iha ihb =>
    intro k hk
    rename_i k₁ k₂ u₁ u₂
    rcases k₂ with _ | k₂
    · have : k₁ = k + 1 := by omega
      have ha' := iha k this
      simpa using InJPow.mul ha' hb
    · have ha' : InJPow (k₁ + k₂) (u₁ * u₂) := by
        simpa [add_assoc] using InJPow.mul ha (ihb k₂ rfl)
      have heq : k₁ + k₂ = k := by omega
      rwa [heq] at ha'
  | add _ _ iha ihb => intro k hk; exact InJPow.add (iha k hk) (ihb k hk)
  | smul c _ ih => intro k hk; exact InJPow.smul c (ih k hk)

private lemma inJPow_le {k m : ℕ} (hkm : k ≤ m) {u : KG} (hu : InJPow m u) : InJPow k u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  clear hkm
  induction d with
  | zero => simpa using hu
  | succ d ih =>
    have hu' : InJPow (k + d + 1) u := by simpa [Nat.add_assoc] using hu
    exact ih (inJPow_succ_imp hu')

private lemma inJPow_neg {k : ℕ} {u : KG} (hu : InJPow k u) : InJPow k (-u) := by
  rw [← neg_one_smul (ZMod 5) u]; exact InJPow.smul (-1) hu

private lemma inJPow_sub {k : ℕ} {u v : KG} (hu : InJPow k u) (hv : InJPow k v) :
    InJPow k (u - v) := by
  rw [sub_eq_add_neg]; exact InJPow.add hu (inJPow_neg hv)

private lemma inJPow_mul_right {k : ℕ} {u : KG} (hu : InJPow k u) (v : KG) :
    InJPow k (u * v) := by
  rw [← add_zero k]; exact InJPow.mul hu (InJPow.zero v)

private lemma inJPow_kgZ : InJPow 2 kgZ := by
  rw [kgZ_eq_comm]
  refine inJPow_mul_right ?_ _
  exact inJPow_sub
    (InJPow.mul (InJPow.one aug_kgX) (InJPow.one aug_kgY))
    (InJPow.mul (InJPow.one aug_kgY) (InJPow.one aug_kgX))

private lemma inJPow_pow_sub_one_sub {u : KG} (hu : InJPow 1 u) (n : ℕ) :
    InJPow 2 ((1 + u) ^ n - 1 - (n : ZMod 5) • u) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_smul, sub_self]
    simpa using InJPow.smul 0 (InJPow.mul hu hu)
  | succ n ih =>
    have hid : (1 + u) ^ (n + 1) - 1 - ((n + 1 : ℕ) : ZMod 5) • u =
        ((1 + u) ^ n - 1 - (n : ZMod 5) • u) * (1 + u) + ((n : ZMod 5) • u) * u := by
      have hcast : ((n + 1 : ℕ) : ZMod 5) • u = (n : ZMod 5) • u + u := by
        push_cast; rw [add_smul, one_smul]
      rw [hcast, pow_succ]
      simp only [sub_mul, mul_add, mul_one, Algebra.smul_mul_assoc]
      noncomm_ring
    rw [hid]
    exact InJPow.add (inJPow_mul_right ih _) (InJPow.mul (InJPow.smul _ hu) hu)

private lemma inJPow1_decomp {u : KG} (hu : aug u = 0) :
    ∃ α β : ZMod 5, InJPow 2 (u - α • kgX - β • kgY) := by
  have hsingle : ∀ g : Heis5,
      InJPow 2 ((MonoidAlgebra.single g 1 - 1 : KG) - g.i • kgX - g.j • kgY) := by
    intro g
    rw [single_heis5_eq]
    have hB : kgB = 1 + kgY := by unfold kgY; noncomm_ring
    have hA : kgA = 1 + kgX := by unfold kgX; noncomm_ring
    have hC : kgC = 1 + kgZ := by unfold kgZ; noncomm_ring
    set rY := kgB ^ g.j.val - 1 - (g.j.val : ZMod 5) • kgY
    set rX := kgA ^ g.i.val - 1 - (g.i.val : ZMod 5) • kgX
    set rZ := kgC ^ g.k.val - 1
    have hrY : InJPow 2 rY := by
      simpa [rY, hB] using inJPow_pow_sub_one_sub (InJPow.one aug_kgY) g.j.val
    have hrX : InJPow 2 rX := by
      simpa [rX, hA] using inJPow_pow_sub_one_sub (InJPow.one aug_kgX) g.i.val
    have hrZ : InJPow 2 rZ := by
      have h1 : InJPow 2 (kgC ^ g.k.val - 1 - (g.k.val : ZMod 5) • kgZ) := by
        simpa [hC] using inJPow_pow_sub_one_sub (InJPow.one aug_kgZ) g.k.val
      have h2 := InJPow.add h1 (InJPow.smul (g.k.val : ZMod 5) inJPow_kgZ)
      simpa [rZ] using h2
    have hY1 : InJPow 1 kgY := InJPow.one aug_kgY
    have hX1 : InJPow 1 kgX := InJPow.one aug_kgX
    have hYB : InJPow 1 (kgB ^ g.j.val - 1) := by
      have : kgB ^ g.j.val - 1 = (g.j.val : ZMod 5) • kgY + rY := by simp [rY]
      rw [this]; exact InJPow.add (InJPow.smul _ hY1) (inJPow_le (by omega) hrY)
    have hXA : InJPow 1 (kgA ^ g.i.val - 1) := by
      have : kgA ^ g.i.val - 1 = (g.i.val : ZMod 5) • kgX + rX := by simp [rX]
      rw [this]; exact InJPow.add (InJPow.smul _ hX1) (inJPow_le (by omega) hrX)
    have hBval : (g.j.val : ZMod 5) = g.j := ZMod.natCast_zmod_val g.j
    have hAval : (g.i.val : ZMod 5) = g.i := ZMod.natCast_zmod_val g.i
    have halg : ∀ y₁ y₂ x₁ x₂ z : KG,
        (1 + (y₁ + y₂)) * (1 + (x₁ + x₂)) * (1 + z) - 1 - x₁ - y₁ =
          y₂ + x₂ + z + (y₁ + y₂) * (x₁ + x₂) + (y₁ + y₂) * z + (x₁ + x₂) * z +
          ((y₁ + y₂) * (x₁ + x₂)) * z := fun _ _ _ _ _ => by noncomm_ring
    have hb1 : kgB ^ g.j.val = 1 + (g.j • kgY + rY) := by
      dsimp [rY]; rw [hBval]; abel
    have ha1 : kgA ^ g.i.val = 1 + (g.i • kgX + rX) := by
      dsimp [rX]; rw [hAval]; abel
    have hc1 : kgC ^ g.k.val = 1 + rZ := by simp [rZ]
    have hbp : g.j • kgY + rY = kgB ^ g.j.val - 1 := by rw [hb1]; abel
    have hap : g.i • kgX + rX = kgA ^ g.i.val - 1 := by rw [ha1]; abel
    have hid := halg (g.j • kgY) rY (g.i • kgX) rX rZ
    rw [← hb1, ← ha1, ← hc1, hbp, hap] at hid
    rw [hid]
    exact InJPow.add (InJPow.add (InJPow.add (InJPow.add (InJPow.add (InJPow.add hrY hrX) hrZ)
      (InJPow.mul hYB hXA)) (inJPow_le (by omega : 2 ≤ 1 + 2) (InJPow.mul hYB hrZ)))
      (inJPow_le (by omega : 2 ≤ 1 + 2) (InJPow.mul hXA hrZ)))
      (inJPow_le (by omega : 2 ≤ 1 + 1 + 2) (InJPow.mul (InJPow.mul hYB hXA) hrZ))
  set c := u.coeff
  have hsum : u = ∑ g ∈ c.support, c g • (MonoidAlgebra.single g 1 - 1 : KG) := by
    have h0 : ∑ g ∈ c.support, c g = 0 := by
      have h1 : aug u = ∑ g ∈ c.support, c g := by
        conv_lhs => rw [← u.sum_coeff_single, Finsupp.sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        unfold aug
        rw [MonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one]
      rw [← h1]; exact hu
    calc u = ∑ g ∈ c.support, MonoidAlgebra.single g (c g) := by
            conv_lhs => rw [← u.sum_coeff_single, Finsupp.sum]
      _ = ∑ g ∈ c.support, c g • (MonoidAlgebra.single g 1 - 1 : KG) +
            (∑ g ∈ c.support, c g) • (1 : KG) := by
          rw [Finset.sum_smul]
          simp only [smul_sub, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [Finset.sum_sub_distrib, sub_add_cancel]
      _ = ∑ g ∈ c.support, c g • (MonoidAlgebra.single g 1 - 1 : KG) := by
          rw [h0, zero_smul, add_zero]
  refine ⟨∑ g ∈ c.support, c g * g.i, ∑ g ∈ c.support, c g * g.j, ?_⟩
  have hdiff : u - (∑ g ∈ c.support, c g * g.i) • kgX -
        (∑ g ∈ c.support, c g * g.j) • kgY =
      ∑ g ∈ c.support, c g • ((MonoidAlgebra.single g 1 - 1 : KG) - g.i • kgX - g.j • kgY) := by
    conv_lhs => arg 1; arg 1; rw [hsum]
    simp only [smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul]
  rw [hdiff]
  clear hdiff hsum hu
  induction c.support using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    simpa using InJPow.smul 0 (InJPow.mul (InJPow.one aug_kgX) (InJPow.one aug_kgX))
  | insert g s hg ih =>
    rw [Finset.sum_insert hg]
    exact InJPow.add (InJPow.smul (c g) (hsingle g)) ih

/-! ### R13 weight filtration for rho -/

private def R13Ge (k : ℕ) (r : R13) : Prop :=
  (1 ≤ k → r.c0 = 0) ∧
  (2 ≤ k → r.c1 = 0 ∧ r.c2 = 0) ∧
  (3 ≤ k → r.c3 = 0 ∧ r.c4 = 0 ∧ r.c5 = 0 ∧ r.c6 = 0) ∧
  (4 ≤ k → r = 0)

private lemma r13Ge_of_rho_aug {u : KG} (hu : aug u = 0) : R13Ge 1 (rho u) := by
  have h1 : ∀ g : Heis5, (heis5ToR13 g).c0 = 1 := by
    intro g
    have hpows : ∀ t (r : R13), r.c0 = 1 → (r ^ t).c0 = 1 := by
      intro t r hr
      induction t with
      | zero => rfl
      | succ t ih => rw [pow_succ]; change (r ^ t).c0 * r.c0 = 1; rw [ih, hr, mul_one]
    change ((r13B ^ g.j.val * r13A ^ g.i.val) * r13C ^ g.k.val).c0 = 1
    have hc : ∀ x y : R13, (x * y).c0 = x.c0 * y.c0 := fun _ _ => rfl
    rw [hc, hc, hpows _ r13B rfl, hpows _ r13A rfl, hpows _ r13C rfl, one_mul, one_mul]
  have hr : (rho u).c0 = aug u := by
    conv_lhs => rw [← u.sum_coeff_single, Finsupp.sum]
    conv_rhs => rw [← u.sum_coeff_single, Finsupp.sum]
    rw [map_sum, map_sum]
    have hc0_sum : ∀ (s : Finset Heis5) (f : Heis5 → R13),
        (∑ i ∈ s, f i).c0 = ∑ i ∈ s, (f i).c0 := by
      intro s f
      induction s using Finset.induction_on with
      | empty => rfl
      | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact congrArg (_ + ·) ih
    rw [hc0_sum u.coeff.support]
    refine Finset.sum_congr rfl fun g _ => ?_
    unfold rho aug
    rw [MonoidAlgebra.lift_single, MonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one]
    change (u.coeff g * (heis5ToR13 g).c0) = u.coeff g
    rw [h1 g, mul_one]
  refine ⟨fun _ => by rw [hr, hu], fun h => by omega, fun h => by omega, fun h => by omega⟩

private lemma r13Ge_mul {k₁ k₂ : ℕ} {u v : R13} (hu : R13Ge k₁ u) (hv : R13Ge k₂ v) :
    R13Ge (k₁ + k₂) (u * v) := by
  rcases hu with ⟨u1, u2, u3, u4⟩
  rcases hv with ⟨v1, v2, v3, v4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    rw [r13_mul_def]; dsimp [r13Mul]
    by_cases hk1 : 1 ≤ k₁
    · rw [u1 hk1, zero_mul]
    · have hk2 : 1 ≤ k₂ := by omega
      rw [v1 hk2, mul_zero]
  · intro h
    rw [r13_mul_def]
    by_cases hk1 : 2 ≤ k₁
    · obtain ⟨uc1, uc2⟩ := u2 hk1
      have uc0 := u1 (by omega)
      refine ⟨?_, ?_⟩ <;> dsimp [r13Mul] <;> simp only [uc0, uc1, uc2] <;> ring
    · by_cases hk2 : 2 ≤ k₂
      · obtain ⟨vc1, vc2⟩ := v2 hk2
        have vc0 := v1 (by omega)
        refine ⟨?_, ?_⟩ <;> dsimp [r13Mul] <;> simp only [vc0, vc1, vc2] <;> ring
      · have hk1' : 1 ≤ k₁ := by omega
        have hk2' : 1 ≤ k₂ := by omega
        have uc0 := u1 hk1'
        have vc0 := v1 hk2'
        refine ⟨?_, ?_⟩ <;> dsimp [r13Mul] <;> simp only [uc0, vc0] <;> ring
  · intro h
    rw [r13_mul_def]
    by_cases hk1 : 3 ≤ k₁
    · obtain ⟨uc3, uc4, uc5, uc6⟩ := u3 hk1
      obtain ⟨uc1, uc2⟩ := u2 (by omega)
      have uc0 := u1 (by omega)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [r13Mul] <;> simp only [uc0, uc1, uc2, uc3, uc4, uc5, uc6] <;> ring
    · by_cases hk2 : 3 ≤ k₂
      · obtain ⟨vc3, vc4, vc5, vc6⟩ := v3 hk2
        obtain ⟨vc1, vc2⟩ := v2 (by omega)
        have vc0 := v1 (by omega)
        refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [r13Mul] <;> simp only [vc0, vc1, vc2, vc3, vc4, vc5, vc6] <;> ring
      · by_cases hk1' : 2 ≤ k₁
        · have hk2' : 1 ≤ k₂ := by omega
          obtain ⟨uc1, uc2⟩ := u2 hk1'
          have uc0 := u1 (by omega)
          have vc0 := v1 hk2'
          refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [r13Mul] <;> simp only [uc0, uc1, uc2, vc0] <;> ring
        · have hk1'' : 1 ≤ k₁ := by omega
          have hk2' : 2 ≤ k₂ := by omega
          have uc0 := u1 hk1''
          obtain ⟨vc1, vc2⟩ := v2 hk2'
          have vc0 := v1 (by omega)
          refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [r13Mul] <;> simp only [uc0, vc0, vc1, vc2] <;> ring
  · intro h
    by_cases hk1 : 4 ≤ k₁
    · rw [u4 hk1, zero_mul]
    · by_cases hk2 : 4 ≤ k₂
      · rw [v4 hk2, mul_zero]
      · by_cases hk1' : 3 ≤ k₁
        · have hk2' : 1 ≤ k₂ := by omega
          obtain ⟨uc3, uc4, uc5, uc6⟩ := u3 hk1'
          obtain ⟨uc1, uc2⟩ := u2 (by omega)
          have uc0 := u1 (by omega)
          have vc0 := v1 hk2'
          rw [r13_mul_def, r13_zero_def]
          apply r13_ext <;> dsimp [r13Mul, r13Zero] <;> simp only [uc0, uc1, uc2, uc3, uc4, uc5, uc6, vc0] <;> ring
        · by_cases hk2' : 3 ≤ k₂
          · have hk1'' : 1 ≤ k₁ := by omega
            obtain ⟨vc3, vc4, vc5, vc6⟩ := v3 hk2'
            obtain ⟨vc1, vc2⟩ := v2 (by omega)
            have vc0 := v1 (by omega)
            have uc0 := u1 hk1''
            rw [r13_mul_def, r13_zero_def]
            apply r13_ext <;> dsimp [r13Mul, r13Zero] <;> simp only [uc0, vc0, vc1, vc2, vc3, vc4, vc5, vc6] <;> ring
          · have hk1'' : 2 ≤ k₁ := by omega
            have hk2'' : 2 ≤ k₂ := by omega
            obtain ⟨uc1, uc2⟩ := u2 hk1''
            have uc0 := u1 (by omega)
            obtain ⟨vc1, vc2⟩ := v2 hk2''
            have vc0 := v1 (by omega)
            rw [r13_mul_def, r13_zero_def]
            apply r13_ext <;> dsimp [r13Mul, r13Zero] <;> simp only [uc0, uc1, uc2, vc0, vc1, vc2] <;> ring

private lemma r13Ge_add {k : ℕ} {u v : R13} (hu : R13Ge k u) (hv : R13Ge k v) : R13Ge k (u + v) := by
  rcases hu with ⟨u1, u2, u3, u4⟩
  rcases hv with ⟨v1, v2, v3, v4⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · change u.c0 + v.c0 = 0; rw [u1 h, v1 h, add_zero]
  · obtain ⟨uc1, uc2⟩ := u2 h; obtain ⟨vc1, vc2⟩ := v2 h
    exact ⟨by change u.c1 + v.c1 = 0; rw [uc1, vc1, add_zero],
           by change u.c2 + v.c2 = 0; rw [uc2, vc2, add_zero]⟩
  · obtain ⟨uc3, uc4, uc5, uc6⟩ := u3 h; obtain ⟨vc3, vc4, vc5, vc6⟩ := v3 h
    exact ⟨by change u.c3 + v.c3 = 0; rw [uc3, vc3, add_zero],
           by change u.c4 + v.c4 = 0; rw [uc4, vc4, add_zero],
           by change u.c5 + v.c5 = 0; rw [uc5, vc5, add_zero],
           by change u.c6 + v.c6 = 0; rw [uc6, vc6, add_zero]⟩
  · rw [u4 h, v4 h, add_zero]

private lemma r13Ge_smul {k : ℕ} (c : ZMod 5) {u : R13} (hu : R13Ge k u) : R13Ge k (c • u) := by
  rcases hu with ⟨u1, u2, u3, u4⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · change c * u.c0 = 0; rw [u1 h, mul_zero]
  · obtain ⟨uc1, uc2⟩ := u2 h
    exact ⟨by change c * u.c1 = 0; rw [uc1, mul_zero],
           by change c * u.c2 = 0; rw [uc2, mul_zero]⟩
  · obtain ⟨uc3, uc4, uc5, uc6⟩ := u3 h
    exact ⟨by change c * u.c3 = 0; rw [uc3, mul_zero],
           by change c * u.c4 = 0; rw [uc4, mul_zero],
           by change c * u.c5 = 0; rw [uc5, mul_zero],
           by change c * u.c6 = 0; rw [uc6, mul_zero]⟩
  · rw [u4 h, smul_zero]

private lemma r13Ge_of_inJPow {k : ℕ} {u : KG} (hu : InJPow k u) : R13Ge k (rho u) := by
  induction hu with
  | zero _ => refine ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩
  | one haug => exact r13Ge_of_rho_aug haug
  | mul _ _ iha ihb => rw [map_mul]; exact r13Ge_mul iha ihb
  | add _ _ iha ihb => rw [map_add]; exact r13Ge_add iha ihb
  | smul c _ ih => rw [map_smul]; exact r13Ge_smul c ih

private lemma inJPow_comm {p q : ℕ} {x y : KG} (hx : InJPow p x) (hy : InJPow q y) :
    InJPow (p + q) (x * y - y * x) := by
  have h1 : InJPow (p + q) (x * y) := InJPow.mul hx hy
  have h2 : InJPow (p + q) (y * x) := by rw [add_comm]; exact InJPow.mul hy hx
  exact inJPow_sub h1 h2

private lemma kg_double_comm_bilinear (α β γ δ : ZMod 5) (X Y : KG) :
    let u₀ := α • X + β • Y
    let v₀ := γ • X + δ • Y
    u₀ ^ 2 * v₀ - 2 * (u₀ * v₀ * u₀) + v₀ * u₀ ^ 2 =
      ((α * δ - β * γ) * α) • (X ^ 2 * Y - 2 * (X * Y * X) + Y * X ^ 2) -
      ((α * δ - β * γ) * β) • (X * Y ^ 2 - 2 * (Y * X * Y) + Y ^ 2 * X) := by
  intro u₀ v₀
  have hcomm1 : u₀ * v₀ - v₀ * u₀ = (α * δ - β * γ) • (X * Y - Y * X) := by
    have hmul : ∀ a b c d : ZMod 5,
        (a • X + b • Y) * (c • X + d • Y) =
          (a * c) • (X * X) + (a * d) • (X * Y) + (b * c) • (Y * X) + (b * d) • (Y * Y) := by
      intro a b c d
      simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add, smul_smul,
        mul_comm c a, mul_comm c b, mul_comm d a, mul_comm d b]
      abel
    dsimp [u₀, v₀]
    rw [hmul α β γ δ, hmul γ δ α β]
    simp only [sub_smul, smul_sub, mul_comm γ α, mul_comm δ β, mul_comm γ β, mul_comm δ α]
    abel
  have hre : u₀ ^ 2 * v₀ - 2 * (u₀ * v₀ * u₀) + v₀ * u₀ ^ 2 =
      u₀ * (u₀ * v₀ - v₀ * u₀) - (u₀ * v₀ - v₀ * u₀) * u₀ := by noncomm_ring
  have hreX : X ^ 2 * Y - 2 * (X * Y * X) + Y * X ^ 2 =
      X * (X * Y - Y * X) - (X * Y - Y * X) * X := by noncomm_ring
  have hreY : X * Y ^ 2 - 2 * (Y * X * Y) + Y ^ 2 * X =
      -((Y * (X * Y - Y * X) - (X * Y - Y * X) * Y)) := by noncomm_ring
  rw [hre, hcomm1, hreX, hreY]
  dsimp [u₀]
  set z := X * Y - Y * X
  set t := α * δ - β * γ
  simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add, smul_smul,
    smul_sub, smul_neg, sub_neg_eq_add, mul_comm α t, mul_comm β t]
  abel

private lemma inJPow4_double_comm (u v : KG) (hu : aug u = 0) (hv : aug v = 0) :
    InJPow 4 (u ^ 2 * v - 2 * (u * v * u) + v * u ^ 2) := by
  obtain ⟨α, β, hu2⟩ := inJPow1_decomp hu
  obtain ⟨γ, δ, hv2⟩ := inJPow1_decomp hv
  set r₁ := u - α • kgX - β • kgY
  set r₂ := v - γ • kgX - δ • kgY
  set u₀ := α • kgX + β • kgY
  set v₀ := γ • kgX + δ • kgY
  have hu_eq : u = u₀ + r₁ := by dsimp [u₀, r₁]; abel
  have hv_eq : v = v₀ + r₂ := by dsimp [v₀, r₂]; abel
  have h1X : InJPow 1 kgX := InJPow.one aug_kgX
  have h1Y : InJPow 1 kgY := InJPow.one aug_kgY
  have hXY_Z : kgX * kgY - kgY * kgX = kgZ * (1 + kgX + kgY + kgY * kgX) := by
    rw [kgX_mul_kgY_sub]; unfold kgX kgY; noncomm_ring
  have hcommX : InJPow 4 (kgX ^ 2 * kgY - 2 * (kgX * kgY * kgX) + kgY * kgX ^ 2) := by
    have alg1 : ∀ x y : KG, x ^ 2 * y - 2 * (x * y * x) + y * x ^ 2 =
        x * (x * y - y * x) - (x * y - y * x) * x := fun _ _ => by noncomm_ring
    have alg2 : ∀ x y z : KG, x * z = z * x →
        x * (z * (1 + x + y + y * x)) - z * (1 + x + y + y * x) * x =
        z * (x * (y + y * x) - (y + y * x) * x) := by
      intro x y z hz
      calc x * (z * (1 + x + y + y * x)) - z * (1 + x + y + y * x) * x
          = (x * z) * (1 + x + y + y * x) - z * ((1 + x + y + y * x) * x) := by
              simp only [mul_assoc]
        _ = (z * x) * (1 + x + y + y * x) - z * ((1 + x + y + y * x) * x) := by
              rw [hz]
        _ = z * (x * (y + y * x) - (y + y * x) * x) := by noncomm_ring
    rw [alg1 kgX kgY, hXY_Z, alg2 kgX kgY kgZ kgX_mul_kgZ]
    have hbr : InJPow 2 (kgX * (kgY + kgY * kgX) - (kgY + kgY * kgX) * kgX) := by
      have hy : InJPow 1 (kgY + kgY * kgX) := InJPow.add h1Y (inJPow_mul_right h1Y kgX)
      exact inJPow_sub (InJPow.mul h1X hy) (InJPow.mul hy h1X)
    exact InJPow.mul inJPow_kgZ hbr
  have hcommY : InJPow 4 (kgX * kgY ^ 2 - 2 * (kgY * kgX * kgY) + kgY ^ 2 * kgX) := by
    have alg1 : ∀ x y : KG, x * y ^ 2 - 2 * (y * x * y) + y ^ 2 * x =
        (x * y - y * x) * y - y * (x * y - y * x) := fun _ _ => by noncomm_ring
    have alg2 : ∀ x y z : KG, y * z = z * y →
        z * (1 + x + y + y * x) * y - y * (z * (1 + x + y + y * x)) =
        z * ((x + y * x) * y - y * (x + y * x)) := by
      intro x y z hz
      calc z * (1 + x + y + y * x) * y - y * (z * (1 + x + y + y * x))
          = z * ((1 + x + y + y * x) * y) - (y * z) * (1 + x + y + y * x) := by
              simp only [mul_assoc]
        _ = z * ((1 + x + y + y * x) * y) - (z * y) * (1 + x + y + y * x) := by
              rw [hz]
        _ = z * ((x + y * x) * y - y * (x + y * x)) := by noncomm_ring
    rw [alg1 kgX kgY, hXY_Z, alg2 kgX kgY kgZ kgY_mul_kgZ]
    have hbr : InJPow 2 ((kgX + kgY * kgX) * kgY - kgY * (kgX + kgY * kgX)) := by
      have hx : InJPow 1 (kgX + kgY * kgX) := InJPow.add h1X (inJPow_mul_right h1Y kgX)
      exact inJPow_sub (InJPow.mul hx h1Y) (InJPow.mul h1Y hx)
    exact InJPow.mul inJPow_kgZ hbr
  have h1u : InJPow 1 u := InJPow.one hu
  have h1v : InJPow 1 v := InJPow.one hv
  have h1u0 : InJPow 1 u₀ := InJPow.add (InJPow.smul α h1X) (InJPow.smul β h1Y)
  have h00 : InJPow 4 (u₀ ^ 2 * v₀ - 2 * (u₀ * v₀ * u₀) + v₀ * u₀ ^ 2) := by
    rw [kg_double_comm_bilinear α β γ δ kgX kgY]
    exact inJPow_sub (InJPow.smul _ hcommX) (InJPow.smul _ hcommY)
  have alg_split : ∀ a b c d : KG,
      (a + c) ^ 2 * (b + d) - 2 * ((a + c) * (b + d) * (a + c)) + (b + d) * (a + c) ^ 2 =
      (a ^ 2 * b - 2 * (a * b * a) + b * a ^ 2) +
      (a * (a * d - d * a) - (a * d - d * a) * a) +
      (a * (c * (b + d) - (b + d) * c) - (c * (b + d) - (b + d) * c) * a) +
      (c * ((a + c) * (b + d) - (b + d) * (a + c)) -
        ((a + c) * (b + d) - (b + d) * (a + c)) * c) := fun _ _ _ _ => by noncomm_ring
  have hsplit : u ^ 2 * v - 2 * (u * v * u) + v * u ^ 2 =
      (u₀ ^ 2 * v₀ - 2 * (u₀ * v₀ * u₀) + v₀ * u₀ ^ 2) +
      (u₀ * (u₀ * r₂ - r₂ * u₀) - (u₀ * r₂ - r₂ * u₀) * u₀) +
      (u₀ * (r₁ * v - v * r₁) - (r₁ * v - v * r₁) * u₀) +
      (r₁ * (u * v - v * u) - (u * v - v * u) * r₁) := by
    rw [hu_eq, hv_eq]
    exact alg_split u₀ v₀ r₁ r₂
  rw [hsplit]
  have t2 : InJPow 4 (u₀ * (u₀ * r₂ - r₂ * u₀) - (u₀ * r₂ - r₂ * u₀) * u₀) := by
    have : 4 = 1 + (1 + 2) := rfl
    rw [this]
    exact inJPow_comm h1u0 (inJPow_comm h1u0 hv2)
  have t3 : InJPow 4 (u₀ * (r₁ * v - v * r₁) - (r₁ * v - v * r₁) * u₀) := by
    have : 4 = 1 + (2 + 1) := rfl
    rw [this]
    exact inJPow_comm h1u0 (inJPow_comm hu2 h1v)
  have t4 : InJPow 4 (r₁ * (u * v - v * u) - (u * v - v * u) * r₁) := by
    have : 4 = 2 + (1 + 1) := rfl
    rw [this]
    exact inJPow_comm hu2 (inJPow_comm h1u h1v)
  exact InJPow.add (InJPow.add (InJPow.add h00 t2) t3) t4

/-! ### Tensor action on degree 2 and degree 3 coefficients -/

private def applyM2 (a b c d : ZMod 5) (k : Fin 4 → ZMod 5) : Fin 4 → ZMod 5
  | 0 => a * a * k 0 + a * c * k 1 + c * a * k 2 + c * c * k 3
  | 1 => a * b * k 0 + a * d * k 1 + c * b * k 2 + c * d * k 3
  | 2 => b * a * k 0 + b * c * k 1 + d * a * k 2 + d * c * k 3
  | 3 => b * b * k 0 + b * d * k 1 + d * b * k 2 + d * d * k 3

private lemma applyM2_comp (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ZMod 5) (k : Fin 4 → ZMod 5) :
    applyM2 a₁ b₁ c₁ d₁ (applyM2 a₂ b₂ c₂ d₂ k) =
      applyM2 (a₁ * a₂ + c₁ * b₂) (b₁ * a₂ + d₁ * b₂)
              (a₁ * c₂ + c₁ * d₂) (b₁ * c₂ + d₁ * d₂) k := by
  funext i; fin_cases i <;> dsimp [applyM2] <;> ring

private lemma applyM2_id (k : Fin 4 → ZMod 5) : applyM2 1 0 0 1 k = k := by
  funext i; fin_cases i <;> dsimp [applyM2] <;> ring

private def applyM3 (a b c d : ZMod 5) (k : Fin 8 → ZMod 5) : Fin 8 → ZMod 5
  | 0 => a*a*a*k 0 + a*a*c*k 1 + a*c*a*k 2 + a*c*c*k 3 + c*a*a*k 4 + c*a*c*k 5 + c*c*a*k 6 + c*c*c*k 7
  | 1 => a*a*b*k 0 + a*a*d*k 1 + a*c*b*k 2 + a*c*d*k 3 + c*a*b*k 4 + c*a*d*k 5 + c*c*b*k 6 + c*c*d*k 7
  | 2 => a*b*a*k 0 + a*b*c*k 1 + a*d*a*k 2 + a*d*c*k 3 + c*b*a*k 4 + c*b*c*k 5 + c*d*a*k 6 + c*d*c*k 7
  | 3 => a*b*b*k 0 + a*b*d*k 1 + a*d*b*k 2 + a*d*d*k 3 + c*b*b*k 4 + c*b*d*k 5 + c*d*b*k 6 + c*d*d*k 7
  | 4 => b*a*a*k 0 + b*a*c*k 1 + b*c*a*k 2 + b*c*c*k 3 + d*a*a*k 4 + d*a*c*k 5 + d*c*a*k 6 + d*c*c*k 7
  | 5 => b*a*b*k 0 + b*a*d*k 1 + b*c*b*k 2 + b*c*d*k 3 + d*a*b*k 4 + d*a*d*k 5 + d*c*b*k 6 + d*c*d*k 7
  | 6 => b*b*a*k 0 + b*b*c*k 1 + b*d*a*k 2 + b*d*c*k 3 + d*b*a*k 4 + d*b*c*k 5 + d*d*a*k 6 + d*d*c*k 7
  | 7 => b*b*b*k 0 + b*b*d*k 1 + b*d*b*k 2 + b*d*d*k 3 + d*b*b*k 4 + d*b*d*k 5 + d*d*b*k 6 + d*d*d*k 7

private lemma applyM3_comp (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ZMod 5) (k : Fin 8 → ZMod 5) :
    applyM3 a₁ b₁ c₁ d₁ (applyM3 a₂ b₂ c₂ d₂ k) =
      applyM3 (a₁ * a₂ + c₁ * b₂) (b₁ * a₂ + d₁ * b₂)
              (a₁ * c₂ + c₁ * d₂) (b₁ * c₂ + d₁ * d₂) k := by
  funext i; fin_cases i <;> dsimp [applyM3] <;> ring

private lemma applyM3_id (k : Fin 8 → ZMod 5) : applyM3 1 0 0 1 k = k := by
  funext i; fin_cases i <;> dsimp [applyM3] <;> ring

private def InW (l : Fin 8 → ZMod 5) : Prop :=
  l 0 = 0 ∧ l 7 = 0 ∧ l 1 = l 4 ∧ l 2 = -2 * l 4 ∧ l 3 = l 6 ∧ l 5 = -2 * l 6

private lemma applyM3_inW (a b c d : ZMod 5) {l : Fin 8 → ZMod 5} (hl : InW l) :
    InW (applyM3 a b c d l) := by
  rcases hl with ⟨h0, h7, h14, h24, h36, h56⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [applyM3] <;> rw [h0, h7, h14, h24, h36, h56] <;> ring

private def pathToList {V : Type} [Quiver.{0} V] :
    ∀ {u w : V}, Quiver.Path u w → List (Σ x y : V, x ⟶ y)
  | _, _, .nil => []
  | _, _, .cons p a => pathToList p ++ [⟨_, _, a⟩]

private def sigmaToHom {V : Type} [Quiver.{0} V] [DecidableEq V] (v₀ : V)
    (s : Σ x y : V, x ⟶ y) : Option (v₀ ⟶ v₀) := by
  rcases s with ⟨x, y, e⟩
  by_cases hx : x = v₀
  · subst x
    by_cases hy : y = v₀
    · subst y; exact some e
    · exact none
  · exact none

private lemma sigmaToHom_self {V : Type} [Quiver.{0} V] [DecidableEq V] (v₀ : V) (a : v₀ ⟶ v₀) :
    sigmaToHom v₀ ⟨v₀, v₀, a⟩ = some a := by
  unfold sigmaToHom; simp

private lemma zmod5_pow_eq_zero (n : ℕ) (a : ZMod 5) (h : a ^ n = 0) : a = 0 := by
  have hmul0 : ∀ x y : ZMod 5, x * y = 0 → x = 0 ∨ y = 0 := by decide
  induction n with
  | zero =>
    have h10 : (1 : ZMod 5) ≠ 0 := by decide
    rw [pow_zero] at h
    exact absurd h h10
  | succ n ih =>
    rw [pow_succ] at h
    rcases hmul0 _ _ h with h1 | h2
    · exact ih h1
    · exact h2

private lemma r13_sub_c0 (x y : R13) : (x - y).c0 = x.c0 - y.c0 := (sub_eq_add_neg _ _).symm
private lemma r13_sub_c1 (x y : R13) : (x - y).c1 = x.c1 - y.c1 := (sub_eq_add_neg _ _).symm
private lemma r13_sub_c2 (x y : R13) : (x - y).c2 = x.c2 - y.c2 := (sub_eq_add_neg _ _).symm
private lemma r13_sub_c3 (x y : R13) : (x - y).c3 = x.c3 - y.c3 := (sub_eq_add_neg _ _).symm
private lemma r13_sub_c4 (x y : R13) : (x - y).c4 = x.c4 - y.c4 := (sub_eq_add_neg _ _).symm
private lemma r13_sub_c5 (x y : R13) : (x - y).c5 = x.c5 - y.c5 := (sub_eq_add_neg _ _).symm
private lemma r13_sub_c6 (x y : R13) : (x - y).c6 = x.c6 - y.c6 := (sub_eq_add_neg _ _).symm

private lemma alg_cubic_applyM3 {R : Type} [Ring R] [Algebra (ZMod 5) R]
    (X Y : R) (α β γ δ : ZMod 5) (k : Fin 8 → ZMod 5) :
    let u := α • X + β • Y
    let v := γ • X + δ • Y
    let l := applyM3 α β γ δ k
    k 0 • (u * u * u) + k 1 • (u * u * v) + k 2 • (u * v * u) + k 3 • (u * v * v) +
    k 4 • (v * u * u) + k 5 • (v * u * v) + k 6 • (v * v * u) + k 7 • (v * v * v) =
      l 0 • (X * X * X) + l 1 • (X * X * Y) + l 2 • (X * Y * X) + l 3 • (X * Y * Y) +
      l 4 • (Y * X * X) + l 5 • (Y * X * Y) + l 6 • (Y * Y * X) + l 7 • (Y * Y * Y) := by
  intro u v l
  let cTriple : (Fin 8 → ZMod 5) → R := fun c =>
    c 0 • (X * X * X) + c 1 • (X * X * Y) + c 2 • (X * Y * X) + c 3 • (X * Y * Y) +
    c 4 • (Y * X * X) + c 5 • (Y * X * Y) + c 6 • (Y * Y * X) + c 7 • (Y * Y * Y)
  have htriple : ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : ZMod 5),
      (a₁ • X + b₁ • Y) * (a₂ • X + b₂ • Y) * (a₃ • X + b₃ • Y) =
      cTriple (fun | 0 => a₁ * a₂ * a₃ | 1 => a₁ * a₂ * b₃ | 2 => a₁ * b₂ * a₃ | 3 => a₁ * b₂ * b₃
                   | 4 => b₁ * a₂ * a₃ | 5 => b₁ * a₂ * b₃ | 6 => b₁ * b₂ * a₃ | 7 => b₁ * b₂ * b₃) := by
    intro a₁ b₁ a₂ b₂ a₃ b₃
    dsimp [cTriple]
    simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add, smul_smul]
    have hm : ∀ x y z : ZMod 5, z * (y * x) = x * y * z := fun _ _ _ => by ring
    rw [hm a₁ a₂ a₃, hm a₁ a₂ b₃, hm a₁ b₂ a₃, hm a₁ b₂ b₃,
        hm b₁ a₂ a₃, hm b₁ a₂ b₃, hm b₁ b₂ a₃, hm b₁ b₂ b₃]
    abel
  have hadd : ∀ c₁ c₂ : Fin 8 → ZMod 5, cTriple c₁ + cTriple c₂ = cTriple (c₁ + c₂) := by
    intro c₁ c₂; dsimp [cTriple]; simp only [add_smul]; abel
  have hsmul : ∀ (s : ZMod 5) (c : Fin 8 → ZMod 5), s • cTriple c = cTriple (s • c) := by
    intro s c; dsimp [cTriple]; simp only [Pi.smul_apply, smul_eq_mul, smul_add, smul_smul]
  dsimp [u, v]
  rw [htriple α β α β α β, htriple α β α β γ δ, htriple α β γ δ α β, htriple α β γ δ γ δ,
      htriple γ δ α β α β, htriple γ δ α β γ δ, htriple γ δ γ δ α β, htriple γ δ γ δ γ δ]
  simp only [hsmul, hadd]
  change cTriple _ = cTriple l
  congr 1
  funext i
  fin_cases i <;> dsimp [l, applyM3] <;> ring

private lemma zmod5_m2_zero (x : ZMod 5) (h1 : x = -1 ∨ x = 0 ∨ x = 1)
    (h2 : -2 * x = -1 ∨ -2 * x = 0 ∨ -2 * x = 1) : x = 0 := by
  revert x h1 h2; decide

private lemma path1_eq {V : Type} [Quiver.{0} V] (v₀ : V) (hv : ∀ v, v = v₀)
    {u w : V} (e : u ⟶ w) :
    ∃ a : v₀ ⟶ v₀, (⟨u, w, .cons .nil e⟩ : AllPath V) = ⟨v₀, v₀, .cons .nil a⟩ := by
  have hu := hv u; have hw := hv w; subst hu; subst hw; exact ⟨e, rfl⟩

private lemma path2_eq {V : Type} [Quiver.{0} V] (v₀ : V) (hv : ∀ v, v = v₀)
    {u vm w : V} (e₁ : u ⟶ vm) (e₂ : vm ⟶ w) :
    ∃ a b : v₀ ⟶ v₀, (⟨u, w, .cons (.cons .nil e₁) e₂⟩ : AllPath V) =
      ⟨v₀, v₀, .cons (.cons .nil a) b⟩ := by
  have hu := hv u; have hm := hv vm; have hw := hv w; subst hu; subst hm; subst hw
  exact ⟨e₁, e₂, rfl⟩

private lemma path3_eq {V : Type} [Quiver.{0} V] (v₀ : V) (hv : ∀ v, v = v₀)
    {u vm₁ vm₂ w : V} (e₁ : u ⟶ vm₁) (e₂ : vm₁ ⟶ vm₂) (e₃ : vm₂ ⟶ w) :
    ∃ a b c : v₀ ⟶ v₀, (⟨u, w, .cons (.cons (.cons .nil e₁) e₂) e₃⟩ : AllPath V) =
      ⟨v₀, v₀, .cons (.cons (.cons .nil a) b) c⟩ := by
  have hu := hv u; have hm₁ := hv vm₁; have hm₂ := hv vm₂; have hw := hv w
  subst hu; subst hm₁; subst hm₂; subst hw; exact ⟨e₁, e₂, e₃, rfl⟩

private lemma r13_quad_zero_of_coeffs (l : Fin 4 → ZMod 5) :
    let q : R13 :=
      l 0 • (r13X * r13X) + l 1 • (r13X * r13Y) + l 2 • (r13Y * r13X) + l 3 • (r13Y * r13Y)
    q.c3 = 0 → q.c4 = 0 → q.c5 = 0 → q.c6 = 0 → l = 0 := by
  intro q h3 h4 h5 h6
  have hc3 : q.c3 = l 0 := by
    dsimp [q]; simp only [r13_add_def, r13_smul_def, r13_mul_def]
    dsimp [r13Add, r13Smul, r13Mul, r13X, r13Y]; ring
  have hc4 : q.c4 = l 1 + l 2 := by
    dsimp [q]; simp only [r13_add_def, r13_smul_def, r13_mul_def]
    dsimp [r13Add, r13Smul, r13Mul, r13X, r13Y]; ring
  have hc5 : q.c5 = l 3 := by
    dsimp [q]; simp only [r13_add_def, r13_smul_def, r13_mul_def]
    dsimp [r13Add, r13Smul, r13Mul, r13X, r13Y]; ring
  have hc6 : q.c6 = -(l 2) := by
    dsimp [q]; simp only [r13_add_def, r13_smul_def, r13_mul_def]
    dsimp [r13Add, r13Smul, r13Mul, r13X, r13Y]; ring
  have hl0 : l 0 = 0 := by rw [← hc3]; exact h3
  have hl2 : l 2 = 0 := by
    have : -(l 2) = 0 := by rw [← hc6]; exact h6
    exact neg_eq_zero.mp this
  have hl1 : l 1 = 0 := by rw [hc4, hl2, add_zero] at h4; exact h4
  have hl3 : l 3 = 0 := by rw [← hc5]; exact h5
  funext i; fin_cases i <;> assumption

private lemma r13_cubic_inW_of_coeffs (l : Fin 8 → ZMod 5) :
    let q : R13 :=
      l 0 • (r13X * r13X * r13X) + l 1 • (r13X * r13X * r13Y) +
      l 2 • (r13X * r13Y * r13X) + l 3 • (r13X * r13Y * r13Y) +
      l 4 • (r13Y * r13X * r13X) + l 5 • (r13Y * r13X * r13Y) +
      l 6 • (r13Y * r13Y * r13X) + l 7 • (r13Y * r13Y * r13Y)
    q.c7 = 0 → q.c8 = 0 → q.c9 = 0 → q.c10 = 0 → q.c11 = 0 → q.c12 = 0 → InW l := by
  intro q h7 h8 h9 h10 h11 h12
  have hc7 : q.c7 = l 0 := by
    dsimp [q]; simp only [r13_add_def, r13_smul_def, r13_mul_def]
    dsimp [r13Add, r13Smul, r13Mul, r13X, r13Y]; ring
  have hc8 : q.c8 = l 1 + l 2 + l 4 := by
    dsimp [q]; simp only [r13_add_def, r13_smul_def, r13_mul_def]
    dsimp [r13Add, r13Smul, r13Mul, r13X, r13Y]; ring
  have hc9 : q.c9 = l 3 + l 5 + l 6 := by
    dsimp [q]; simp only [r13_add_def, r13_smul_def, r13_mul_def]
    dsimp [r13Add, r13Smul, r13Mul, r13X, r13Y]; ring
  have hc10 : q.c10 = l 7 := by
    dsimp [q]; simp only [r13_add_def, r13_smul_def, r13_mul_def]
    dsimp [r13Add, r13Smul, r13Mul, r13X, r13Y]; ring
  have hc11 : q.c11 = -(l 2) - 2 * l 4 := by
    dsimp [q]; simp only [r13_add_def, r13_smul_def, r13_mul_def]
    dsimp [r13Add, r13Smul, r13Mul, r13X, r13Y]; ring
  have hc12 : q.c12 = -(l 5) - 2 * l 6 := by
    dsimp [q]; simp only [r13_add_def, r13_smul_def, r13_mul_def]
    dsimp [r13Add, r13Smul, r13Mul, r13X, r13Y]; ring
  have hl0 : l 0 = 0 := by rw [← hc7]; exact h7
  have hl7 : l 7 = 0 := by rw [← hc10]; exact h10
  have hl2 : l 2 = -2 * l 4 := by
    rw [hc11] at h11
    calc l 2 = l 2 + (-(l 2) - 2 * l 4) := by rw [h11, add_zero]
      _ = -2 * l 4 := by ring
  have hl1 : l 1 = l 4 := by
    rw [hc8, hl2] at h8
    calc l 1 = (l 1 + -2 * l 4 + l 4) + l 4 := by ring
      _ = 0 + l 4 := by rw [h8]
      _ = l 4 := by ring
  have hl5 : l 5 = -2 * l 6 := by
    rw [hc12] at h12
    calc l 5 = l 5 + (-(l 5) - 2 * l 6) := by rw [h12, add_zero]
      _ = -2 * l 6 := by ring
  have hl3 : l 3 = l 6 := by
    rw [hc9, hl5] at h9
    calc l 3 = (l 3 + -2 * l 6 + l 6) + l 6 := by ring
      _ = 0 + l 6 := by rw [h9]
      _ = l 6 := by ring
  exact ⟨hl0, hl7, hl1, hl2, hl3, hl5⟩

private lemma r13_linear_pair_eq (α β : ZMod 5) :
    let u := α • r13X + β • r13Y
    u.c0 = 0 ∧ u.c1 = α ∧ u.c2 = β := by
  intro u
  refine ⟨?_, ?_, ?_⟩ <;> dsimp [u] <;>
    simp only [r13_add_def, r13_smul_def] <;>
    dsimp [r13Add, r13Smul, r13X, r13Y] <;> ring

private lemma r13Ge1_r13X : R13Ge 1 r13X :=
  ⟨fun _ => rfl, fun h => by omega, fun h => by omega, fun h => by omega⟩

private lemma r13Ge1_r13Y : R13Ge 1 r13Y :=
  ⟨fun _ => rfl, fun h => by omega, fun h => by omega, fun h => by omega⟩

private def p0 {V : Type} [Quiver.{0} V] (v₀ : V) : AllPath V :=
  ⟨v₀, v₀, Quiver.Path.nil⟩

private def p1 {V : Type} [Quiver.{0} V] (v₀ : V) (a : v₀ ⟶ v₀) : AllPath V :=
  ⟨v₀, v₀, a.toPath⟩

private def p2 {V : Type} [Quiver.{0} V] (v₀ : V) (p : (v₀ ⟶ v₀) × (v₀ ⟶ v₀)) : AllPath V :=
  ⟨v₀, v₀, p.1.toPath.comp p.2.toPath⟩

private def p3 {V : Type} [Quiver.{0} V] (v₀ : V)
    (t : (v₀ ⟶ v₀) × (v₀ ⟶ v₀) × (v₀ ⟶ v₀)) : AllPath V :=
  ⟨v₀, v₀, (t.1.toPath.comp t.2.1.toPath).comp t.2.2.toPath⟩

private lemma lp0 {V : Type} [Quiver.{0} V] (v₀ : V) : (p0 v₀).2.2.length = 0 := rfl
private lemma lp1 {V : Type} [Quiver.{0} V] (v₀ : V) (a : v₀ ⟶ v₀) : (p1 v₀ a).2.2.length = 1 := rfl
private lemma lp2 {V : Type} [Quiver.{0} V] (v₀ : V) (p : (v₀ ⟶ v₀) × (v₀ ⟶ v₀)) :
    (p2 v₀ p).2.2.length = 2 := rfl
private lemma lp3 {V : Type} [Quiver.{0} V] (v₀ : V) (t : (v₀ ⟶ v₀) × (v₀ ⟶ v₀) × (v₀ ⟶ v₀)) :
    (p3 v₀ t).2.2.length = 3 := rfl

private lemma hp1_inj {V : Type} [Quiver.{0} V] (v₀ : V) :
    Function.Injective (p1 v₀) := by
  classical
  let toListA : AllPath V → List (Option (v₀ ⟶ v₀)) := fun q => (pathToList q.2.2).map (sigmaToHom v₀)
  intro a b h
  have hl := congrArg toListA h
  simp only [toListA, p1, Quiver.Hom.toPath, pathToList, List.map_nil, List.nil_append,
    List.map_cons, sigmaToHom_self, List.cons.injEq, Option.some.injEq, and_true] at hl
  exact hl

private lemma hp2_inj {V : Type} [Quiver.{0} V] (v₀ : V) :
    Function.Injective (p2 v₀) := by
  classical
  let toListA : AllPath V → List (Option (v₀ ⟶ v₀)) := fun q => (pathToList q.2.2).map (sigmaToHom v₀)
  intro p q h
  have hl := congrArg toListA h
  simp only [toListA, p2, Quiver.Hom.toPath, Quiver.Path.comp, pathToList, List.map_append,
    List.map_nil, List.nil_append, List.map_cons, sigmaToHom_self, List.cons.injEq,
    Option.some.injEq, and_true] at hl
  rcases p with ⟨p1', p2'⟩; rcases q with ⟨q1', q2'⟩
  rcases hl with ⟨rfl, rfl⟩; rfl

private lemma hp3_inj {V : Type} [Quiver.{0} V] (v₀ : V) :
    Function.Injective (p3 v₀) := by
  classical
  let toListA : AllPath V → List (Option (v₀ ⟶ v₀)) := fun q => (pathToList q.2.2).map (sigmaToHom v₀)
  intro t s h
  have hl := congrArg toListA h
  simp only [toListA, p3, Quiver.Hom.toPath, Quiver.Path.comp, pathToList, List.map_append,
    List.map_nil, List.nil_append, List.map_cons, sigmaToHom_self, List.cons.injEq,
    Option.some.injEq, and_true] at hl
  rcases t with ⟨t1, t2, t3⟩; rcases s with ⟨s1, s2, s3⟩
  rcases hl with ⟨rfl, rfl, rfl⟩; rfl

private lemma allPath_classify {V : Type} [Quiver.{0} V] (v₀ : V) (hv_uniq : ∀ v : V, v = v₀)
    (q : AllPath V) :
    q = p0 v₀ ∨ (∃ a, q = p1 v₀ a) ∨ (∃ p, q = p2 v₀ p) ∨ (∃ t, q = p3 v₀ t) ∨ 4 ≤ q.2.2.length := by
  rcases q with ⟨qu, qw, γ⟩
  cases γ with
  | nil =>
    have hu := hv_uniq qu; subst hu; exact Or.inl rfl
  | cons γ₁ a =>
    cases γ₁ with
    | nil =>
      obtain ⟨a', ha'⟩ := path1_eq v₀ hv_uniq a
      exact Or.inr (Or.inl ⟨a', ha'⟩)
    | cons γ₂ b =>
      cases γ₂ with
      | nil =>
        obtain ⟨b', a', hba'⟩ := path2_eq v₀ hv_uniq b a
        exact Or.inr (Or.inr (Or.inl ⟨(b', a'), hba'⟩))
      | cons γ₃ c =>
        cases γ₃ with
        | nil =>
          obtain ⟨c', b', a', hcba'⟩ := path3_eq v₀ hv_uniq c b a
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(c', b', a'), hcba'⟩)))
        | cons γ₄ d =>
          right; right; right; right
          simp only [Quiver.Path.length_cons]; omega

private lemma coeff_sum_inj {V : Type} [Quiver.{0} V] {α : Type} [Fintype α] [DecidableEq α]
    (w : α → AllPath V) (hw : Function.Injective w) (g : α → ZMod 5) (i₀ : α) :
    PathAlgebra.coeff (∑ i : α, g i • PathAlgebra.single (w i) (1 : ZMod 5)) (w i₀) = g i₀ := by
  rw [coeff_sum, Finset.sum_eq_single i₀]
  · rw [coeff_smul, coeff_single_self, mul_one]
  · intro i _ hi
    rw [coeff_smul, coeff_single_ne (fun h => hi (hw h)), mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i₀) hi

private lemma coeff_sum_disj {V : Type} [Quiver.{0} V] {α : Type} [Fintype α]
    (w : α → AllPath V) (g : α → ZMod 5) {q : AllPath V} (hne : ∀ i : α, w i ≠ q) :
    PathAlgebra.coeff (∑ i : α, g i • PathAlgebra.single (w i) (1 : ZMod 5)) q = 0 := by
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [coeff_smul, coeff_single_ne (hne i), mul_zero]

private noncomputable def mk0 {V : Type} [Quiver.{0} V] (v₀ : V) (f : PathAlgebra (ZMod 5) V) :
    PathAlgebra (ZMod 5) V :=
  PathAlgebra.coeff f (p0 v₀) • PathAlgebra.single (p0 v₀) 1

private noncomputable def mk1 {V : Type} [Quiver.{0} V] (v₀ : V) [Fintype (v₀ ⟶ v₀)]
    (f : PathAlgebra (ZMod 5) V) : PathAlgebra (ZMod 5) V :=
  ∑ a : v₀ ⟶ v₀, PathAlgebra.coeff f (p1 v₀ a) • PathAlgebra.single (p1 v₀ a) (1 : ZMod 5)

private noncomputable def mk2 {V : Type} [Quiver.{0} V] (v₀ : V) [Fintype (v₀ ⟶ v₀)]
    (f : PathAlgebra (ZMod 5) V) : PathAlgebra (ZMod 5) V :=
  ∑ p : (v₀ ⟶ v₀) × (v₀ ⟶ v₀),
    PathAlgebra.coeff f (p2 v₀ p) • PathAlgebra.single (p2 v₀ p) (1 : ZMod 5)

private noncomputable def mk3 {V : Type} [Quiver.{0} V] (v₀ : V) [Fintype (v₀ ⟶ v₀)]
    (f : PathAlgebra (ZMod 5) V) : PathAlgebra (ZMod 5) V :=
  ∑ t : (v₀ ⟶ v₀) × (v₀ ⟶ v₀) × (v₀ ⟶ v₀),
    PathAlgebra.coeff f (p3 v₀ t) • PathAlgebra.single (p3 v₀ t) (1 : ZMod 5)

private lemma trunc1 {V : Type} [Quiver.{0} V] (v₀ : V) (hv_uniq : ∀ v : V, v = v₀)
    (f : PathAlgebra (ZMod 5) V) : IsLenGe 1 (f - mk0 v₀ f) := by
  intro q hq
  rcases allPath_classify v₀ hv_uniq q with rfl | ⟨a, rfl⟩ | ⟨p, rfl⟩ | ⟨t, rfl⟩ | h4
  · exfalso; apply hq
    dsimp [mk0]; rw [coeff_sub, coeff_smul, coeff_single_self, mul_one, sub_self]
  · simp [lp1]
  · simp [lp2]
  · simp [lp3]
  · omega

private lemma trunc2 {V : Type} [Quiver.{0} V] (v₀ : V) [Fintype (v₀ ⟶ v₀)]
    (hv_uniq : ∀ v : V, v = v₀) (f : PathAlgebra (ZMod 5) V) :
    IsLenGe 2 (f - mk0 v₀ f - mk1 v₀ f) := by
  classical
  intro q hq
  rcases allPath_classify v₀ hv_uniq q with rfl | ⟨a, rfl⟩ | ⟨p, rfl⟩ | ⟨t, rfl⟩ | h4
  · exfalso; apply hq
    dsimp [mk0, mk1]
    rw [coeff_sub, coeff_sub, coeff_smul, coeff_single_self, mul_one, sub_self, zero_sub, neg_eq_zero]
    exact coeff_sum_disj (p1 v₀) _ fun a h => by
      have := congrArg (fun x => x.2.2.length) h; simp [lp0, lp1] at this
  · exfalso; apply hq
    dsimp [mk0, mk1]
    rw [coeff_sub, coeff_sub, coeff_smul, coeff_single_ne (fun h => by
      have := congrArg (fun x => x.2.2.length) h; simp [lp0, lp1] at this), mul_zero, sub_zero,
      coeff_sum_inj (p1 v₀) (hp1_inj v₀), sub_self]
  · simp [lp2]
  · simp [lp3]
  · omega

private lemma trunc3 {V : Type} [Quiver.{0} V] (v₀ : V) [Fintype (v₀ ⟶ v₀)]
    (hv_uniq : ∀ v : V, v = v₀) (f : PathAlgebra (ZMod 5) V) :
    IsLenGe 3 (f - mk0 v₀ f - mk1 v₀ f - mk2 v₀ f) := by
  classical
  intro q hq
  rcases allPath_classify v₀ hv_uniq q with rfl | ⟨a, rfl⟩ | ⟨p, rfl⟩ | ⟨t, rfl⟩ | h4
  · exfalso; apply hq
    dsimp [mk0, mk1, mk2]
    rw [coeff_sub, coeff_sub, coeff_sub, coeff_smul, coeff_single_self, mul_one, sub_self,
      coeff_sum_disj (p1 v₀) _ fun _ h => by have := congrArg (fun x => x.2.2.length) h; simp [lp0, lp1] at this,
      coeff_sum_disj (p2 v₀) _ fun _ h => by have := congrArg (fun x => x.2.2.length) h; simp [lp0, lp2] at this]
    ring
  · exfalso; apply hq
    dsimp [mk0, mk1, mk2]
    rw [coeff_sub, coeff_sub, coeff_sub, coeff_smul, coeff_single_ne (fun h => by
      have := congrArg (fun x => x.2.2.length) h; simp [lp0, lp1] at this), mul_zero, sub_zero,
      coeff_sum_inj (p1 v₀) (hp1_inj v₀), sub_self, zero_sub, neg_eq_zero]
    exact coeff_sum_disj (p2 v₀) _ fun _ h => by have := congrArg (fun x => x.2.2.length) h; simp [lp1, lp2] at this
  · exfalso; apply hq
    dsimp [mk0, mk1, mk2]
    rw [coeff_sub, coeff_sub, coeff_sub, coeff_smul, coeff_single_ne (fun h => by
      have := congrArg (fun x => x.2.2.length) h; simp [lp0, lp2] at this), mul_zero, sub_zero,
      coeff_sum_disj (p1 v₀) _ fun _ h => by have := congrArg (fun x => x.2.2.length) h; simp [lp1, lp2] at this,
      sub_zero, coeff_sum_inj (p2 v₀) (hp2_inj v₀), sub_self]
  · simp [lp3]
  · omega

private lemma trunc4 {V : Type} [Quiver.{0} V] (v₀ : V) [Fintype (v₀ ⟶ v₀)]
    (hv_uniq : ∀ v : V, v = v₀) (f : PathAlgebra (ZMod 5) V) :
    IsLenGe 4 (f - mk0 v₀ f - mk1 v₀ f - mk2 v₀ f - mk3 v₀ f) := by
  classical
  intro q hq
  rcases allPath_classify v₀ hv_uniq q with rfl | ⟨a, rfl⟩ | ⟨p, rfl⟩ | ⟨t, rfl⟩ | h4
  · exfalso; apply hq
    dsimp [mk0, mk1, mk2, mk3]
    rw [coeff_sub, coeff_sub, coeff_sub, coeff_sub, coeff_smul, coeff_single_self, mul_one, sub_self,
      coeff_sum_disj (p1 v₀) _ fun _ h => by have := congrArg (fun x => x.2.2.length) h; simp [lp0, lp1] at this,
      coeff_sum_disj (p2 v₀) _ fun _ h => by have := congrArg (fun x => x.2.2.length) h; simp [lp0, lp2] at this,
      coeff_sum_disj (p3 v₀) _ fun _ h => by have := congrArg (fun x => x.2.2.length) h; simp [lp0, lp3] at this]
    ring
  · exfalso; apply hq
    dsimp [mk0, mk1, mk2, mk3]
    rw [coeff_sub, coeff_sub, coeff_sub, coeff_sub, coeff_smul, coeff_single_ne (fun h => by
      have := congrArg (fun x => x.2.2.length) h; simp [lp0, lp1] at this), mul_zero, sub_zero,
      coeff_sum_inj (p1 v₀) (hp1_inj v₀), sub_self,
      coeff_sum_disj (p2 v₀) _ fun _ h => by have := congrArg (fun x => x.2.2.length) h; simp [lp1, lp2] at this,
      coeff_sum_disj (p3 v₀) _ fun _ h => by have := congrArg (fun x => x.2.2.length) h; simp [lp1, lp3] at this]
    ring
  · exfalso; apply hq
    dsimp [mk0, mk1, mk2, mk3]
    rw [coeff_sub, coeff_sub, coeff_sub, coeff_sub, coeff_smul, coeff_single_ne (fun h => by
      have := congrArg (fun x => x.2.2.length) h; simp [lp0, lp2] at this), mul_zero, sub_zero,
      coeff_sum_disj (p1 v₀) _ fun _ h => by have := congrArg (fun x => x.2.2.length) h; simp [lp1, lp2] at this,
      sub_zero, coeff_sum_inj (p2 v₀) (hp2_inj v₀), sub_self, zero_sub, neg_eq_zero]
    exact coeff_sum_disj (p3 v₀) _ fun _ h => by have := congrArg (fun x => x.2.2.length) h; simp [lp2, lp3] at this
  · exfalso; apply hq
    dsimp [mk0, mk1, mk2, mk3]
    rw [coeff_sub, coeff_sub, coeff_sub, coeff_sub, coeff_smul, coeff_single_ne (fun h => by
      have := congrArg (fun x => x.2.2.length) h; simp [lp0, lp3] at this), mul_zero, sub_zero,
      coeff_sum_disj (p1 v₀) _ fun _ h => by have := congrArg (fun x => x.2.2.length) h; simp [lp1, lp3] at this,
      sub_zero, coeff_sum_disj (p2 v₀) _ fun _ h => by have := congrArg (fun x => x.2.2.length) h; simp [lp2, lp3] at this,
      sub_zero, coeff_sum_inj (p3 v₀) (hp3_inj v₀), sub_self]
  · exact h4

private lemma stepA_unique_vertex {V : Type} [Fintype V] [Quiver.{0} V]
    [∀ u v : V, Fintype (u ⟶ v)]
    (φ : PathAlgebra (ZMod 5) V →ₐ[ZMod 5] KG)
    (hge2 : ∀ f : PathAlgebra (ZMod 5) V, φ f = 0 → IsLenGe 2 f) :
    (∀ v : V, φ (PathAlgebra.single (p0 v) 1) = 1) ∧ (∃ v₀ : V, ∀ v : V, v = v₀) := by
  have hone : (1 : KG) ≠ 0 := by
    intro h; have ha := congrArg aug h; rw [map_one, map_zero] at ha
    have h10 : (1 : ZMod 5) ≠ 0 := by decide
    exact h10 ha
  have he_phi : ∀ v : V, φ (PathAlgebra.single (p0 v) 1) = 1 := fun v => by
    have he_idem : PathAlgebra.single (p0 v) (1 : ZMod 5) * PathAlgebra.single (p0 v) 1 =
        PathAlgebra.single (p0 v) 1 := by
      dsimp [p0]; rw [mul_single_same, Quiver.Path.nil_comp, mul_one]
    have hidem : φ (PathAlgebra.single (p0 v) 1) * φ (PathAlgebra.single (p0 v) 1) =
        φ (PathAlgebra.single (p0 v) 1) := by rw [← map_mul, he_idem]
    rcases kg_idempotent hidem with h0 | h1
    · exfalso
      have hlen := hge2 _ h0 (p0 v) (by rw [coeff_single_self]; exact fun h => absurd h (by decide))
      simp [lp0] at hlen
    · exact h1
  have hv_ne : Nonempty V := by
    by_contra hne
    have hempty : (Finset.univ : Finset V) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun v _ => hne ⟨v⟩
    have h1 : (1 : PathAlgebra (ZMod 5) V) = 0 := by
      rw [one_eq_sum, hempty, Finset.sum_empty]
    have hp : (1 : KG) = 0 := by rw [← map_one φ, h1, map_zero]
    exact hone hp
  obtain ⟨v₀⟩ := hv_ne
  refine ⟨he_phi, v₀, fun v => ?_⟩
  by_contra hv
  have hmul : PathAlgebra.single (p0 v₀) (1 : ZMod 5) * PathAlgebra.single (p0 v) 1 = 0 := by
    dsimp [p0]; exact mul_single_ne (fun h => hv h.symm) _ _ _ _
  have h10 : (1 : KG) = 0 := by
    calc (1 : KG) = φ (PathAlgebra.single (p0 v₀) 1) * φ (PathAlgebra.single (p0 v) 1) := by
            rw [he_phi v₀, he_phi v, mul_one]
      _ = φ (PathAlgebra.single (p0 v₀) 1 * PathAlgebra.single (p0 v) 1) := (map_mul φ _ _).symm
      _ = φ 0 := by rw [hmul]
      _ = 0 := map_zero φ
  exact hone h10

private lemma stepB_aug_phi {V : Type} [Fintype V] [Quiver.{0} V]
    [∀ u v : V, Fintype (u ⟶ v)]
    (φ : PathAlgebra (ZMod 5) V →ₐ[ZMod 5] KG)
    (N : ℕ) (hnil : ∀ f : PathAlgebra (ZMod 5) V, IsLenGe N f → φ f = 0)
    {f : PathAlgebra (ZMod 5) V} (hf : IsLenGe 1 f) : aug (φ f) = 0 := by
  have isLenGe_pow : ∀ m : ℕ, IsLenGe m (f ^ m) := fun m => by
    induction m with
    | zero => rw [pow_zero]; exact isLenGe_zero _
    | succ m ih => rw [pow_succ]; exact isLenGe_mul ih hf
  have hfN : φ (f ^ N) = 0 := hnil (f ^ N) (isLenGe_pow N)
  have hp : (aug (φ f)) ^ N = 0 := by rw [← map_pow, ← map_pow, hfN, map_zero]
  exact zmod5_pow_eq_zero N _ hp

private lemma stepB_inJPow_phi {V : Type} [Fintype V] [Quiver.{0} V]
    [∀ u v : V, Fintype (u ⟶ v)]
    (φ : PathAlgebra (ZMod 5) V →ₐ[ZMod 5] KG)
    (haug : ∀ {f : PathAlgebra (ZMod 5) V}, IsLenGe 1 f → aug (φ f) = 0)
    {k : ℕ} {f : PathAlgebra (ZMod 5) V} (hf : IsLenGe k f) : InJPow k (φ f) := by
  have phi_single_inJPow : ∀ {u w : V} (γ : Quiver.Path u w),
      InJPow γ.length (φ (PathAlgebra.single ⟨u, w, γ⟩ 1)) := by
    intro u w γ
    induction γ with
    | nil => simp only [Quiver.Path.length_nil]; exact InJPow.zero _
    | cons p a ih =>
      simp only [Quiver.Path.length_cons]
      have hmul : PathAlgebra.single ⟨u, _, p.cons a⟩ (1 : ZMod 5) =
          PathAlgebra.single ⟨u, _, p⟩ 1 * PathAlgebra.single ⟨_, _, a.toPath⟩ 1 := by
        have hcomp : p.cons a = p.comp a.toPath := rfl
        rw [hcomp, mul_single_same, mul_one]
      rw [hmul, map_mul]
      exact InJPow.mul ih (InJPow.one (haug (isLenGe_single _ _ (by simp))))
  have inJPow_zero : ∀ k : ℕ, InJPow k (0 : KG) := fun k => by
    induction k with
    | zero => exact InJPow.zero 0
    | succ k ih => simpa using InJPow.mul ih (InJPow.one aug_kgX)
  conv_rhs => rw [eq_sum_support f]
  rw [map_sum]
  refine Finset.sum_induction _ (fun u => InJPow k u) (fun _ _ => InJPow.add) (inJPow_zero k) ?_
  intro q hq
  have hq' : k ≤ q.2.2.length := hf q (Finsupp.mem_support_iff.mp hq)
  rcases q with ⟨qu, qw, qg⟩
  have hs : PathAlgebra.single (⟨qu, qw, qg⟩ : AllPath V) (PathAlgebra.coeff f ⟨qu, qw, qg⟩) =
      PathAlgebra.coeff f ⟨qu, qw, qg⟩ • PathAlgebra.single ⟨qu, qw, qg⟩ 1 := by
    rw [smul_single, mul_one]
  rw [hs, map_smul]
  exact InJPow.smul _ (inJPow_le hq' (phi_single_inJPow qg))

private lemma stepB_exists_isLenGe {V : Type} [Fintype V] [Quiver.{0} V] (v₀ : V)
    [∀ u v : V, Fintype (u ⟶ v)]
    (hv_uniq : ∀ v : V, v = v₀)
    (φ : PathAlgebra (ZMod 5) V →ₐ[ZMod 5] KG) (hsurj : Function.Surjective φ)
    (he_phi : φ (PathAlgebra.single (p0 v₀) 1) = 1)
    (haug : ∀ {f : PathAlgebra (ZMod 5) V}, IsLenGe 1 f → aug (φ f) = 0) :
    ∀ {k : ℕ} {u : KG}, InJPow k u → ∃ h : PathAlgebra (ZMod 5) V, IsLenGe k h ∧ φ h = u := by
  intro k u hu
  induction hu with
  | zero u => obtain ⟨h, hh⟩ := hsurj u; exact ⟨h, isLenGe_zero h, hh⟩
  | one haug_u =>
    rename_i u
    obtain ⟨h, hh⟩ := hsurj u
    let c0 := PathAlgebra.coeff h (p0 v₀)
    let h' := h - c0 • PathAlgebra.single (p0 v₀) 1
    have hlen1 : IsLenGe 1 h' := trunc1 v₀ hv_uniq h
    have haug' : aug (φ h') = 0 := haug hlen1
    have hc0 : c0 = 0 := by
      have hphi : φ h' = u - c0 • (1 : KG) := by
        dsimp [h']; rw [map_sub, map_smul, he_phi, hh]
      rw [hphi, map_sub, map_smul, map_one, haug_u, zero_sub, smul_eq_mul, mul_one,
        neg_eq_zero] at haug'
      exact haug'
    refine ⟨h', hlen1, ?_⟩
    dsimp [h']; rw [hc0, zero_smul, sub_zero, hh]
  | mul _ _ iha ihb =>
    obtain ⟨h1, hl1, hp1⟩ := iha
    obtain ⟨h2, hl2, hp2⟩ := ihb
    exact ⟨h1 * h2, isLenGe_mul hl1 hl2, by rw [map_mul, hp1, hp2]⟩
  | add _ _ iha ihb =>
    obtain ⟨h1, hl1, hp1⟩ := iha
    obtain ⟨h2, hl2, hp2⟩ := ihb
    exact ⟨h1 + h2, isLenGe_add hl1 hl2, by rw [map_add, hp1, hp2]⟩
  | smul c _ ih =>
    obtain ⟨h1, hl1, hp1⟩ := ih
    exact ⟨c • h1, isLenGe_smul c hl1, by rw [map_smul, hp1]⟩

private lemma stepD_linear_basis {V : Type} [Fintype V] [Quiver.{0} V] (v₀ : V)
    [∀ u v : V, Fintype (u ⟶ v)]
    (hv_uniq : ∀ v : V, v = v₀) (φ : PathAlgebra (ZMod 5) V →ₐ[ZMod 5] KG)
    (hsurj : Function.Surjective φ)
    (hge2 : ∀ f : PathAlgebra (ZMod 5) V, φ f = 0 → IsLenGe 2 f)
    (he_phi : φ (PathAlgebra.single (p0 v₀) 1) = 1)
    (haug : ∀ {f : PathAlgebra (ZMod 5) V}, IsLenGe 1 f → aug (φ f) = 0)
    (hinJ : ∀ {k : ℕ} {f : PathAlgebra (ZMod 5) V}, IsLenGe k f → InJPow k (φ f))
    (hlift : ∀ {k : ℕ} {u : KG}, InJPow k u → ∃ h : PathAlgebra (ZMod 5) V, IsLenGe k h ∧ φ h = u) :
    ∃ (a₀ a₁ : v₀ ⟶ v₀) (aM bM cM dM : ZMod 5),
      a₀ ≠ a₁ ∧ (∀ a : v₀ ⟶ v₀, a = a₀ ∨ a = a₁) ∧
      (∀ (M : Type) [AddCommMonoid M] (g : (v₀ ⟶ v₀) → M), ∑ a, g a = g a₀ + g a₁) ∧
      (∀ (f : PathAlgebra (ZMod 5) V),
        (rho (φ (mk1 v₀ f))).c1 = 0 → (rho (φ (mk1 v₀ f))).c2 = 0 → mk1 v₀ f = 0) ∧
      let α := (rho (φ (PathAlgebra.single (p1 v₀ a₀) 1))).c1
      let β := (rho (φ (PathAlgebra.single (p1 v₀ a₀) 1))).c2
      let γ := (rho (φ (PathAlgebra.single (p1 v₀ a₁) 1))).c1
      let δ := (rho (φ (PathAlgebra.single (p1 v₀ a₁) 1))).c2
      (aM * α + cM * β = 1 ∧ bM * α + dM * β = 0 ∧
       aM * γ + cM * δ = 0 ∧ bM * γ + dM * δ = 1) := by
  classical
  let A : Type := v₀ ⟶ v₀
  let xA : A → PathAlgebra (ZMod 5) V := fun a => PathAlgebra.single (p1 v₀ a) 1
  let L : (A → ZMod 5) →ₗ[ZMod 5] (ZMod 5 × ZMod 5) :=
    { toFun := fun c =>
        let r := rho (φ (∑ a : A, c a • xA a))
        (r.c1, r.c2)
      map_add' := fun c₁ c₂ => by
        have hsum : ∑ a : A, (c₁ + c₂) a • xA a =
            (∑ a : A, c₁ a • xA a) + (∑ a : A, c₂ a • xA a) := by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        rw [hsum, map_add, map_add]
        rfl
      map_smul' := fun k c => by
        have hsum : ∑ a : A, (k • c) a • xA a = k • (∑ a : A, c a • xA a) := by
          simp only [Pi.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum]
        rw [hsum, map_smul, map_smul]
        ext <;> rfl }
  have hL_surj : Function.Surjective L := by
    rintro ⟨r, s⟩
    obtain ⟨g, hg⟩ := hsurj (r • kgX + s • kgY)
    have haug0 : aug (φ g) = 0 := by
      rw [hg, map_add, map_smul, map_smul, aug_kgX, aug_kgY, smul_zero, smul_zero, add_zero]
    have h1_aug0 : aug (φ (g - mk0 v₀ g)) = 0 := haug (trunc1 v₀ hv_uniq g)
    have h0_aug0 : aug (φ (mk0 v₀ g)) = 0 := by
      have : mk0 v₀ g = g - (g - mk0 v₀ g) := by abel
      rw [this, map_sub, map_sub, haug0, h1_aug0, sub_zero]
    have hc0_0 : PathAlgebra.coeff g (p0 v₀) = 0 := by
      dsimp [mk0] at h0_aug0
      rw [map_smul, map_smul, he_phi, map_one, smul_eq_mul, mul_one] at h0_aug0
      exact h0_aug0
    have hmk0_0 : mk0 v₀ g = 0 := by dsimp [mk0]; rw [hc0_0, zero_smul]
    have hge2_g : IsLenGe 2 (g - mk1 v₀ g) := by
      have := trunc2 v₀ hv_uniq g; rwa [hmk0_0, sub_zero] at this
    have hR2 : R13Ge 2 (rho (φ (g - mk1 v₀ g))) := r13Ge_of_inJPow (hinJ hge2_g)
    obtain ⟨hc1, hc2⟩ := hR2.2.1 (by omega)
    have hrhs : (rho (φ g)).c1 = r ∧ (rho (φ g)).c2 = s := by
      rw [hg, map_add, map_smul, map_smul, rho_kgX, rho_kgY]
      exact ⟨(r13_linear_pair_eq r s).2.1, (r13_linear_pair_eq r s).2.2⟩
    refine ⟨fun a => PathAlgebra.coeff g (p1 v₀ a), ?_⟩
    change ((rho (φ (mk1 v₀ g))).c1, (rho (φ (mk1 v₀ g))).c2) = (r, s)
    have hdiff : (rho (φ g)).c1 - (rho (φ (mk1 v₀ g))).c1 = 0 ∧
        (rho (φ g)).c2 - (rho (φ (mk1 v₀ g))).c2 = 0 := by
      have : rho (φ (g - mk1 v₀ g)) = rho (φ g) - rho (φ (mk1 v₀ g)) := by rw [map_sub, map_sub]
      rw [this, r13_sub_c1] at hc1
      rw [this, r13_sub_c2] at hc2
      exact ⟨hc1, hc2⟩
    ext
    · exact ((sub_eq_zero.mp hdiff.1).symm.trans hrhs.1)
    · exact ((sub_eq_zero.mp hdiff.2).symm.trans hrhs.2)
  have hL_inj : Function.Injective L := by
    intro c₁ c₂ h
    have hc : L (c₁ - c₂) = 0 := by rw [map_sub, h, sub_self]
    let c := c₁ - c₂
    let g := ∑ a : A, c a • xA a
    have hg_len1 : IsLenGe 1 g := by
      intro q hq
      rw [coeff_sum] at hq
      obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
      rw [coeff_smul] at ha
      exact isLenGe_single (p1 v₀ a) 1 (by simp [lp1]) q (right_ne_zero_of_mul ha)
    have haug_g : aug (φ g) = 0 := haug hg_len1
    obtain ⟨α', β', h2'⟩ := inJPow1_decomp haug_g
    have hR2 := r13Ge_of_inJPow h2'
    obtain ⟨hr1, hr2⟩ := hR2.2.1 (by omega)
    have hLc : (rho (φ g)).c1 = 0 ∧ (rho (φ g)).c2 = 0 :=
      ⟨congrArg Prod.fst hc, congrArg Prod.snd hc⟩
    have hα' : α' = 0 := by
      have : (rho (φ g - α' • kgX - β' • kgY)).c1 = (rho (φ g)).c1 - α' := by
        rw [map_sub, map_sub, map_smul, map_smul, rho_kgX, rho_kgY, r13_sub_c1, r13_sub_c1]
        have hx1 : (α' • r13X).c1 = α' := by rw [r13_smul_def]; dsimp [r13Smul, r13X]; ring
        have hy1 : (β' • r13Y).c1 = 0 := by rw [r13_smul_def]; dsimp [r13Smul, r13Y]; ring
        rw [hx1, hy1, sub_zero]
      rw [this, hLc.1, zero_sub, neg_eq_zero] at hr1; exact hr1
    have hβ' : β' = 0 := by
      have : (rho (φ g - α' • kgX - β' • kgY)).c2 = (rho (φ g)).c2 - β' := by
        rw [map_sub, map_sub, map_smul, map_smul, rho_kgX, rho_kgY, r13_sub_c2, r13_sub_c2]
        have hx2 : (α' • r13X).c2 = 0 := by rw [r13_smul_def]; dsimp [r13Smul, r13X]; ring
        have hy2 : (β' • r13Y).c2 = β' := by rw [r13_smul_def]; dsimp [r13Smul, r13Y]; ring
        rw [hx2, hy2, sub_zero]
      rw [this, hLc.2, zero_sub, neg_eq_zero] at hr2; exact hr2
    have h2 : InJPow 2 (φ g) := by simpa [hα', hβ'] using h2'
    obtain ⟨h', hh'2, hφh'⟩ := hlift h2
    have hgh2 : IsLenGe 2 (g - h') := hge2 _ (by rw [map_sub, hφh', sub_self])
    have hc0 : ∀ a : A, c a = 0 := fun a => by
      have ha1 : PathAlgebra.coeff (g - h') (p1 v₀ a) = 0 := by
        by_contra hne; have := hgh2 (p1 v₀ a) hne; simp [lp1] at this
      have ha2 : PathAlgebra.coeff h' (p1 v₀ a) = 0 := by
        by_contra hne; have := hh'2 (p1 v₀ a) hne; simp [lp1] at this
      rw [coeff_sub, ha2, sub_zero] at ha1
      exact (coeff_sum_inj (p1 v₀) (hp1_inj v₀) c a).symm.trans ha1
    funext a; exact sub_eq_zero.mp (hc0 a)
  have hcard25 : Fintype.card (A → ZMod 5) = 25 := by
    rw [Fintype.card_of_bijective ⟨hL_inj, hL_surj⟩, Fintype.card_prod, ZMod.card]
  have hcardA : Fintype.card A = 2 := by
    rw [Fintype.card_fun, ZMod.card] at hcard25
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 5 ^ Fintype.card A ≤ 5 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · have : 5 ^ 3 ≤ 5 ^ Fintype.card A := Nat.pow_le_pow_right (by omega) hgt
      omega
  let eA : Fin 2 ≃ A := ((Fintype.equivFin A).trans (finCongr hcardA)).symm
  let a₀ : A := eA 0
  let a₁ : A := eA 1
  have ha01 : a₀ ≠ a₁ := fun h => by
    have : (0 : Fin 2) = 1 := eA.injective h
    exact absurd this (by decide)
  have ha_cases : ∀ a : A, a = a₀ ∨ a = a₁ := fun a => by
    have hfin : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
    have hsym := eA.apply_symm_apply a
    rcases hfin (eA.symm a) with h | h
    · left; rw [← hsym, h]
    · right; rw [← hsym, h]
  have sum_A_eq : ∀ (M : Type) [AddCommMonoid M] (g : A → M), ∑ a : A, g a = g a₀ + g a₁ := by
    intro M _ g
    rw [← Equiv.sum_comp eA, Fin.sum_univ_two]
  let α : ZMod 5 := (rho (φ (xA a₀))).c1
  let β : ZMod 5 := (rho (φ (xA a₀))).c2
  let γ : ZMod 5 := (rho (φ (xA a₁))).c1
  let δ : ZMod 5 := (rho (φ (xA a₁))).c2
  have L_eq : ∀ c : A → ZMod 5, L c = (c a₀ * α + c a₁ * γ, c a₀ * β + c a₁ * δ) := by
    intro c
    have hsum : ∑ a : A, c a • xA a = c a₀ • xA a₀ + c a₁ • xA a₁ := sum_A_eq _ _
    change ((rho (φ (∑ a : A, c a • xA a))).c1, (rho (φ (∑ a : A, c a • xA a))).c2) = _
    rw [hsum, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
    ext <;> dsimp [α, β, γ, δ] <;>
      simp only [r13_add_def, r13_smul_def] <;>
      dsimp [r13Add, r13Smul] <;> ring
  obtain ⟨c10, hc10⟩ := hL_surj (1, 0)
  obtain ⟨c01, hc01⟩ := hL_surj (0, 1)
  rw [L_eq] at hc10 hc01
  let p := c10 a₀; let q := c10 a₁; let r := c01 a₀; let s := c01 a₁
  have hpq1 : p * α + q * γ = 1 := congrArg Prod.fst hc10
  have hpq0 : p * β + q * δ = 0 := congrArg Prod.snd hc10
  have hrs0 : r * α + s * γ = 0 := congrArg Prod.fst hc01
  have hrs1 : r * β + s * δ = 1 := congrArg Prod.snd hc01
  let d_inv : ZMod 5 := p * s - q * r
  have hdet : d_inv * (α * δ - β * γ) = 1 := by
    calc d_inv * (α * δ - β * γ)
        = (p * α + q * γ) * (r * β + s * δ) - (p * β + q * δ) * (r * α + s * γ) := by
            dsimp [d_inv]; ring
      _ = 1 := by rw [hpq1, hrs1, hpq0, hrs0]; ring
  let aM : ZMod 5 := δ * d_inv
  let bM : ZMod 5 := -β * d_inv
  let cM : ZMod 5 := -γ * d_inv
  let dM : ZMod 5 := α * d_inv
  have hmk1_zero : ∀ f : PathAlgebra (ZMod 5) V,
      (rho (φ (mk1 v₀ f))).c1 = 0 → (rho (φ (mk1 v₀ f))).c2 = 0 → mk1 v₀ f = 0 := by
    intro f hc1 hc2
    have hL0 : L (fun a => PathAlgebra.coeff f (p1 v₀ a)) = 0 := by
      change ((rho (φ (mk1 v₀ f))).c1, (rho (φ (mk1 v₀ f))).c2) = (0, 0)
      rw [hc1, hc2]
    have hc : (fun a => PathAlgebra.coeff f (p1 v₀ a)) = 0 := hL_inj (by rw [hL0, map_zero])
    have hz : ∀ a, PathAlgebra.coeff f (p1 v₀ a) = 0 := fun a => congrFun hc a
    dsimp [mk1]; simp only [hz, zero_smul, Finset.sum_const_zero]
  refine ⟨a₀, a₁, aM, bM, cM, dM, ha01, ha_cases, sum_A_eq, hmk1_zero, ?_, ?_, ?_, ?_⟩
  · calc aM * α + cM * β = d_inv * (α * δ - β * γ) := by dsimp [aM, cM]; ring
      _ = 1 := hdet
  · dsimp [bM, dM]; ring
  · dsimp [aM, cM]; ring
  · calc bM * γ + dM * δ = d_inv * (α * δ - β * γ) := by dsimp [bM, dM]; ring
      _ = 1 := hdet

private lemma stepE_ker_isLenGe3 {V : Type} [Fintype V] [Quiver.{0} V] (v₀ : V)
    [∀ u v : V, Fintype (u ⟶ v)] [DecidableEq (v₀ ⟶ v₀)]
    (hv_uniq : ∀ v : V, v = v₀) (φ : PathAlgebra (ZMod 5) V →ₐ[ZMod 5] KG)
    (he_phi : φ (PathAlgebra.single (p0 v₀) 1) = 1)
    (haug : ∀ {f : PathAlgebra (ZMod 5) V}, IsLenGe 1 f → aug (φ f) = 0)
    (hinJ : ∀ {k : ℕ} {f : PathAlgebra (ZMod 5) V}, IsLenGe k f → InJPow k (φ f))
    (a₀ a₁ : v₀ ⟶ v₀) (aM bM cM dM : ZMod 5)
    (ha01 : a₀ ≠ a₁) (ha_cases : ∀ a : v₀ ⟶ v₀, a = a₀ ∨ a = a₁)
    (sum_A_eq : ∀ (M : Type) [AddCommMonoid M] (g : (v₀ ⟶ v₀) → M), ∑ a, g a = g a₀ + g a₁)
    (hmk1_zero : ∀ f : PathAlgebra (ZMod 5) V,
      (rho (φ (mk1 v₀ f))).c1 = 0 → (rho (φ (mk1 v₀ f))).c2 = 0 → mk1 v₀ f = 0)
    (hinv_00 : aM * (rho (φ (PathAlgebra.single (p1 v₀ a₀) 1))).c1 +
        cM * (rho (φ (PathAlgebra.single (p1 v₀ a₀) 1))).c2 = 1)
    (hinv_01 : bM * (rho (φ (PathAlgebra.single (p1 v₀ a₀) 1))).c1 +
        dM * (rho (φ (PathAlgebra.single (p1 v₀ a₀) 1))).c2 = 0)
    (hinv_10 : aM * (rho (φ (PathAlgebra.single (p1 v₀ a₁) 1))).c1 +
        cM * (rho (φ (PathAlgebra.single (p1 v₀ a₁) 1))).c2 = 0)
    (hinv_11 : bM * (rho (φ (PathAlgebra.single (p1 v₀ a₁) 1))).c1 +
        dM * (rho (φ (PathAlgebra.single (p1 v₀ a₁) 1))).c2 = 1) :
    ∀ f : PathAlgebra (ZMod 5) V, φ f = 0 → IsLenGe 3 f := by
  let A := v₀ ⟶ v₀
  let xA : A → PathAlgebra (ZMod 5) V := fun a => PathAlgebra.single (p1 v₀ a) 1
  let u : KG := φ (xA a₀)
  let v : KG := φ (xA a₁)
  let α : ZMod 5 := (rho u).c1
  let β : ZMod 5 := (rho u).c2
  let γ : ZMod 5 := (rho v).c1
  let δ : ZMod 5 := (rho v).c2
  have hu_ge1 : R13Ge 1 (rho u) := r13Ge_of_rho_aug (haug (isLenGe_single _ _ (by simp [lp1])))
  have hv_ge1 : R13Ge 1 (rho v) := r13Ge_of_rho_aug (haug (isLenGe_single _ _ (by simp [lp1])))
  have hu0 : (rho u).c0 = 0 := hu_ge1.1 (by omega)
  have hv0 : (rho v).c0 = 0 := hv_ge1.1 (by omega)
  let ru : R13 := rho u - (α • r13X + β • r13Y)
  let rv : R13 := rho v - (γ • r13X + δ • r13Y)
  have hru_eq : rho u = α • r13X + β • r13Y + ru := by dsimp [ru]; abel
  have hrv_eq : rho v = γ • r13X + δ • r13Y + rv := by dsimp [rv]; abel
  have hru_ge2 : R13Ge 2 ru := by
    obtain ⟨h0, h1, h2⟩ := r13_linear_pair_eq α β
    refine ⟨fun _ => ?_, fun _ => ⟨?_, ?_⟩, fun h => by omega, fun h => by omega⟩
    · dsimp [ru]; rw [r13_sub_c0, hu0, h0, sub_zero]
    · dsimp [ru]; rw [r13_sub_c1, h1]; dsimp [α]; ring
    · dsimp [ru]; rw [r13_sub_c2, h2]; dsimp [β]; ring
  have hrv_ge2 : R13Ge 2 rv := by
    obtain ⟨h0, h1, h2⟩ := r13_linear_pair_eq γ δ
    refine ⟨fun _ => ?_, fun _ => ⟨?_, ?_⟩, fun h => by omega, fun h => by omega⟩
    · dsimp [rv]; rw [r13_sub_c0, hv0, h0, sub_zero]
    · dsimp [rv]; rw [r13_sub_c1, h1]; dsimp [γ]; ring
    · dsimp [rv]; rw [r13_sub_c2, h2]; dsimp [δ]; ring
  have hu0_ge1 : R13Ge 1 (α • r13X + β • r13Y) :=
    r13Ge_add (r13Ge_smul α r13Ge1_r13X) (r13Ge_smul β r13Ge1_r13Y)
  have hv0_ge1 : R13Ge 1 (γ • r13X + δ • r13Y) :=
    r13Ge_add (r13Ge_smul γ r13Ge1_r13X) (r13Ge_smul δ r13Ge1_r13Y)
  have hdeg2_prod : ∀ b₁ b₂ : A,
      R13Ge 3 (rho (φ (PathAlgebra.single (p2 v₀ (b₁, b₂)) 1)) -
        (if b₁ = a₀ then α • r13X + β • r13Y else γ • r13X + δ • r13Y) *
        (if b₂ = a₀ then α • r13X + β • r13Y else γ • r13X + δ • r13Y)) := by
    intro b₁ b₂
    have hmul_p : PathAlgebra.single (p2 v₀ (b₁, b₂)) (1 : ZMod 5) = xA b₁ * xA b₂ := by
      dsimp [xA, p1, p2]; rw [mul_single_same, mul_one]; rfl
    rw [hmul_p, map_mul, map_mul]
    have hx : ∀ b : A, rho (φ (xA b)) =
        (if b = a₀ then α • r13X + β • r13Y else γ • r13X + δ • r13Y) +
        (if b = a₀ then ru else rv) := fun b => by
      rcases ha_cases b with rfl | rfl
      · simp [u, hru_eq]
      · simp [ha01.symm, v, hrv_eq]
    have hx0 : ∀ b : A, R13Ge 1 (if b = a₀ then α • r13X + β • r13Y else γ • r13X + δ • r13Y) :=
      fun b => by split_ifs <;> assumption
    have hxr : ∀ b : A, R13Ge 2 (if b = a₀ then ru else rv) :=
      fun b => by split_ifs <;> assumption
    have hxb : ∀ b : A, R13Ge 1 (rho (φ (xA b))) := fun b => by
      rcases ha_cases b with rfl | rfl <;> assumption
    set P₁ := if b₁ = a₀ then α • r13X + β • r13Y else γ • r13X + δ • r13Y
    set P₂ := if b₂ = a₀ then α • r13X + β • r13Y else γ • r13X + δ • r13Y
    set R₁ := if b₁ = a₀ then ru else rv
    set R₂ := if b₂ = a₀ then ru else rv
    have heq : rho (φ (xA b₁)) * rho (φ (xA b₂)) - P₁ * P₂ =
        P₁ * R₂ + R₁ * rho (φ (xA b₂)) := by
      rw [hx b₁, hx b₂]; dsimp [P₁, P₂, R₁, R₂]; noncomm_ring
    rw [heq]
    exact r13Ge_add (r13Ge_mul (hx0 b₁) (hxr b₂)) (r13Ge_mul (hxr b₁) (hxb b₂))
  intro f hf
  have hf0 : PathAlgebra.coeff f (p0 v₀) = 0 := by
    have haug0 : aug (φ f) = 0 := by rw [hf, map_zero]
    have h1_aug0 : aug (φ (f - mk0 v₀ f)) = 0 := haug (trunc1 v₀ hv_uniq f)
    have : aug (φ (mk0 v₀ f)) = 0 := by
      have h' : mk0 v₀ f = f - (f - mk0 v₀ f) := by abel
      rw [h', map_sub, map_sub, haug0, h1_aug0, sub_zero]
    dsimp [mk0] at this
    rw [map_smul, map_smul, he_phi, map_one, smul_eq_mul, mul_one] at this
    exact this
  have hmk0 : mk0 v₀ f = 0 := by dsimp [mk0]; rw [hf0, zero_smul]
  have hmk1 : mk1 v₀ f = 0 := by
    have hge2_f : IsLenGe 2 (f - mk1 v₀ f) := by
      have := trunc2 v₀ hv_uniq f; rwa [hmk0, sub_zero] at this
    have hR2 := r13Ge_of_inJPow (hinJ hge2_f)
    obtain ⟨hc1, hc2⟩ := hR2.2.1 (by omega)
    have hrho0 : rho (φ (f - mk1 v₀ f)) = - rho (φ (mk1 v₀ f)) := by
      rw [map_sub, map_sub, hf, map_zero, zero_sub]
    rw [hrho0] at hc1 hc2
    exact hmk1_zero f
      (neg_eq_zero.mp (by change -(rho (φ (mk1 v₀ f))).c1 = 0 at hc1; exact hc1))
      (neg_eq_zero.mp (by change -(rho (φ (mk1 v₀ f))).c2 = 0 at hc2; exact hc2))
  have hge3 : IsLenGe 3 (f - mk2 v₀ f) := by
    have := trunc3 v₀ hv_uniq f; rwa [hmk0, hmk1, sub_zero, sub_zero] at this
  have hR3 : R13Ge 3 (rho (φ (mk2 v₀ f))) := by
    have h := r13Ge_of_inJPow (hinJ hge3)
    have hsub : rho (φ (f - mk2 v₀ f)) = - rho (φ (mk2 v₀ f)) := by
      rw [map_sub, map_sub, hf, map_zero, zero_sub]
    rw [hsub] at h
    have hneg := r13Ge_smul (-1 : ZMod 5) h
    rwa [neg_one_smul, neg_neg] at hneg
  let k2 : Fin 4 → ZMod 5 := fun
    | 0 => PathAlgebra.coeff f (p2 v₀ (a₀, a₀))
    | 1 => PathAlgebra.coeff f (p2 v₀ (a₀, a₁))
    | 2 => PathAlgebra.coeff f (p2 v₀ (a₁, a₀))
    | 3 => PathAlgebra.coeff f (p2 v₀ (a₁, a₁))
  have hmk2_sum : mk2 v₀ f =
      k2 0 • PathAlgebra.single (p2 v₀ (a₀, a₀)) 1 +
      k2 1 • PathAlgebra.single (p2 v₀ (a₀, a₁)) 1 +
      k2 2 • PathAlgebra.single (p2 v₀ (a₁, a₀)) 1 +
      k2 3 • PathAlgebra.single (p2 v₀ (a₁, a₁)) 1 := by
    dsimp [mk2]
    rw [Fintype.sum_prod_type]
    simp only [sum_A_eq]
    dsimp [k2]; abel
  let l2 := applyM2 α β γ δ k2
  let q2 : R13 :=
    l2 0 • (r13X * r13X) + l2 1 • (r13X * r13Y) + l2 2 • (r13Y * r13X) + l2 3 • (r13Y * r13Y)
  have hq2_eq :
      k2 0 • ((α • r13X + β • r13Y) * (α • r13X + β • r13Y)) +
      k2 1 • ((α • r13X + β • r13Y) * (γ • r13X + δ • r13Y)) +
      k2 2 • ((γ • r13X + δ • r13Y) * (α • r13X + β • r13Y)) +
      k2 3 • ((γ • r13X + δ • r13Y) * (γ • r13X + δ • r13Y)) = q2 := by
    apply r13_ext <;> dsimp [q2, l2, applyM2] <;>
      simp only [r13_add_def, r13_smul_def, r13_mul_def] <;>
      dsimp [r13Add, r13Smul, r13Mul, r13X, r13Y] <;> ring
  have hdiff3 : R13Ge 3 (rho (φ (mk2 v₀ f)) - q2) := by
    rw [hmk2_sum, ← hq2_eq]
    simp only [map_add, map_smul]
    have h00 := hdeg2_prod a₀ a₀
    have h01 := hdeg2_prod a₀ a₁
    have h10 := hdeg2_prod a₁ a₀
    have h11 := hdeg2_prod a₁ a₁
    simp only [if_pos rfl, if_neg ha01.symm] at h00 h01 h10 h11
    have hsum :
        (k2 0 • rho (φ (PathAlgebra.single (p2 v₀ (a₀, a₀)) 1)) +
         k2 1 • rho (φ (PathAlgebra.single (p2 v₀ (a₀, a₁)) 1)) +
         k2 2 • rho (φ (PathAlgebra.single (p2 v₀ (a₁, a₀)) 1)) +
         k2 3 • rho (φ (PathAlgebra.single (p2 v₀ (a₁, a₁)) 1))) -
        (k2 0 • ((α • r13X + β • r13Y) * (α • r13X + β • r13Y)) +
         k2 1 • ((α • r13X + β • r13Y) * (γ • r13X + δ • r13Y)) +
         k2 2 • ((γ • r13X + δ • r13Y) * (α • r13X + β • r13Y)) +
         k2 3 • ((γ • r13X + δ • r13Y) * (γ • r13X + δ • r13Y))) =
        k2 0 • (rho (φ (PathAlgebra.single (p2 v₀ (a₀, a₀)) 1)) - (α • r13X + β • r13Y) * (α • r13X + β • r13Y)) +
        k2 1 • (rho (φ (PathAlgebra.single (p2 v₀ (a₀, a₁)) 1)) - (α • r13X + β • r13Y) * (γ • r13X + δ • r13Y)) +
        k2 2 • (rho (φ (PathAlgebra.single (p2 v₀ (a₁, a₀)) 1)) - (γ • r13X + δ • r13Y) * (α • r13X + β • r13Y)) +
        k2 3 • (rho (φ (PathAlgebra.single (p2 v₀ (a₁, a₁)) 1)) - (γ • r13X + δ • r13Y) * (γ • r13X + δ • r13Y)) := by
      simp only [smul_sub]; abel
    rw [hsum]
    exact r13Ge_add (r13Ge_add (r13Ge_add (r13Ge_smul _ h00) (r13Ge_smul _ h01)) (r13Ge_smul _ h10)) (r13Ge_smul _ h11)
  have hq2_ge3 : R13Ge 3 q2 := by
    have : q2 = rho (φ (mk2 v₀ f)) - (rho (φ (mk2 v₀ f)) - q2) := by abel
    rw [this, sub_eq_add_neg]
    exact r13Ge_add hR3 (by simpa using r13Ge_smul (-1) hdiff3)
  obtain ⟨hq3, hq4, hq5, hq6⟩ := hq2_ge3.2.2.1 (by omega)
  have hl2_0 : l2 = 0 := r13_quad_zero_of_coeffs l2 hq3 hq4 hq5 hq6
  have hk2_0 : k2 = 0 := by
    have h1 := congrArg (applyM2 aM bM cM dM) hl2_0
    dsimp [l2] at h1
    rw [applyM2_comp, hinv_00, hinv_01, hinv_10, hinv_11, applyM2_id] at h1
    have h0 : applyM2 aM bM cM dM 0 = 0 := by funext i; fin_cases i <;> simp [applyM2]
    exact h1.trans h0
  have hmk2 : mk2 v₀ f = 0 := by
    rw [hmk2_sum]
    have : k2 0 = 0 ∧ k2 1 = 0 ∧ k2 2 = 0 ∧ k2 3 = 0 :=
      ⟨congrFun hk2_0 0, congrFun hk2_0 1, congrFun hk2_0 2, congrFun hk2_0 3⟩
    rcases this with ⟨z0, z1, z2, z3⟩
    rw [z0, z1, z2, z3]
    simp only [zero_smul, add_zero]
  rwa [hmk2, sub_zero] at hge3

private lemma stepF_s_isLenGe4 {V : Type} [Fintype V] [Quiver.{0} V] (v₀ : V)
    [∀ u v : V, Fintype (u ⟶ v)] [DecidableEq (v₀ ⟶ v₀)]
    (hv_uniq : ∀ v : V, v = v₀) (φ : PathAlgebra (ZMod 5) V →ₐ[ZMod 5] KG)
    (haug : ∀ {f : PathAlgebra (ZMod 5) V}, IsLenGe 1 f → aug (φ f) = 0)
    (hinJ : ∀ {k : ℕ} {f : PathAlgebra (ZMod 5) V}, IsLenGe k f → InJPow k (φ f))
    (S : Set (PathAlgebra (ZMod 5) V))
    (hker : ∀ f : PathAlgebra (ZMod 5) V, φ f = 0 ↔ f ∈ TwoSidedIdeal.span S)
    (hS : ∀ s ∈ S, ∀ q : AllPath V,
      PathAlgebra.coeff s q = -1 ∨ PathAlgebra.coeff s q = 0 ∨ PathAlgebra.coeff s q = 1)
    (hker3 : ∀ f : PathAlgebra (ZMod 5) V, φ f = 0 → IsLenGe 3 f)
    (a₀ a₁ : v₀ ⟶ v₀) (aM bM cM dM : ZMod 5)
    (ha01 : a₀ ≠ a₁) (ha_cases : ∀ a : v₀ ⟶ v₀, a = a₀ ∨ a = a₁)
    (sum_A_eq : ∀ (M : Type) [AddCommMonoid M] (g : (v₀ ⟶ v₀) → M), ∑ a, g a = g a₀ + g a₁)
    (hinv_00 : aM * (rho (φ (PathAlgebra.single (p1 v₀ a₀) 1))).c1 +
        cM * (rho (φ (PathAlgebra.single (p1 v₀ a₀) 1))).c2 = 1)
    (hinv_01 : bM * (rho (φ (PathAlgebra.single (p1 v₀ a₀) 1))).c1 +
        dM * (rho (φ (PathAlgebra.single (p1 v₀ a₀) 1))).c2 = 0)
    (hinv_10 : aM * (rho (φ (PathAlgebra.single (p1 v₀ a₁) 1))).c1 +
        cM * (rho (φ (PathAlgebra.single (p1 v₀ a₁) 1))).c2 = 0)
    (hinv_11 : bM * (rho (φ (PathAlgebra.single (p1 v₀ a₁) 1))).c1 +
        dM * (rho (φ (PathAlgebra.single (p1 v₀ a₁) 1))).c2 = 1) :
    ∀ s ∈ S, IsLenGe 4 s := by
  let A := v₀ ⟶ v₀
  let xA : A → PathAlgebra (ZMod 5) V := fun a => PathAlgebra.single (p1 v₀ a) 1
  let u : KG := φ (xA a₀)
  let v : KG := φ (xA a₁)
  let α : ZMod 5 := (rho u).c1
  let β : ZMod 5 := (rho u).c2
  let γ : ZMod 5 := (rho v).c1
  let δ : ZMod 5 := (rho v).c2
  have hu_ge1 : R13Ge 1 (rho u) := r13Ge_of_rho_aug (haug (isLenGe_single _ _ (by simp [lp1])))
  have hv_ge1 : R13Ge 1 (rho v) := r13Ge_of_rho_aug (haug (isLenGe_single _ _ (by simp [lp1])))
  have hu0 : (rho u).c0 = 0 := hu_ge1.1 (by omega)
  have hv0 : (rho v).c0 = 0 := hv_ge1.1 (by omega)
  let ru : R13 := rho u - (α • r13X + β • r13Y)
  let rv : R13 := rho v - (γ • r13X + δ • r13Y)
  have hru_eq : rho u = α • r13X + β • r13Y + ru := by dsimp [ru]; abel
  have hrv_eq : rho v = γ • r13X + δ • r13Y + rv := by dsimp [rv]; abel
  have hru_ge2 : R13Ge 2 ru := by
    obtain ⟨h0, h1, h2⟩ := r13_linear_pair_eq α β
    refine ⟨fun _ => ?_, fun _ => ⟨?_, ?_⟩, fun h => by omega, fun h => by omega⟩
    · dsimp [ru]; rw [r13_sub_c0, hu0, h0, sub_zero]
    · dsimp [ru]; rw [r13_sub_c1, h1]; dsimp [α]; ring
    · dsimp [ru]; rw [r13_sub_c2, h2]; dsimp [β]; ring
  have hrv_ge2 : R13Ge 2 rv := by
    obtain ⟨h0, h1, h2⟩ := r13_linear_pair_eq γ δ
    refine ⟨fun _ => ?_, fun _ => ⟨?_, ?_⟩, fun h => by omega, fun h => by omega⟩
    · dsimp [rv]; rw [r13_sub_c0, hv0, h0, sub_zero]
    · dsimp [rv]; rw [r13_sub_c1, h1]; dsimp [γ]; ring
    · dsimp [rv]; rw [r13_sub_c2, h2]; dsimp [δ]; ring
  have hu0_ge1 : R13Ge 1 (α • r13X + β • r13Y) :=
    r13Ge_add (r13Ge_smul α r13Ge1_r13X) (r13Ge_smul β r13Ge1_r13Y)
  have hv0_ge1 : R13Ge 1 (γ • r13X + δ • r13Y) :=
    r13Ge_add (r13Ge_smul γ r13Ge1_r13X) (r13Ge_smul δ r13Ge1_r13Y)
  have hdeg3_prod : ∀ b₁ b₂ b₃ : A,
      rho (φ (PathAlgebra.single (p3 v₀ (b₁, b₂, b₃)) 1)) =
        (if b₁ = a₀ then α • r13X + β • r13Y else γ • r13X + δ • r13Y) *
        (if b₂ = a₀ then α • r13X + β • r13Y else γ • r13X + δ • r13Y) *
        (if b₃ = a₀ then α • r13X + β • r13Y else γ • r13X + δ • r13Y) := by
    intro b₁ b₂ b₃
    have hmul_p : PathAlgebra.single (p3 v₀ (b₁, b₂, b₃)) (1 : ZMod 5) = xA b₁ * xA b₂ * xA b₃ := by
      dsimp [xA, p1, p3]; rw [mul_single_same, mul_one, mul_single_same, mul_one]; rfl
    rw [hmul_p, map_mul, map_mul, map_mul, map_mul]
    have hx : ∀ b : A, rho (φ (xA b)) =
        (if b = a₀ then α • r13X + β • r13Y else γ • r13X + δ • r13Y) +
        (if b = a₀ then ru else rv) := fun b => by
      rcases ha_cases b with rfl | rfl
      · simp [u, hru_eq]
      · simp [ha01.symm, v, hrv_eq]
    have hx0 : ∀ b : A, R13Ge 1 (if b = a₀ then α • r13X + β • r13Y else γ • r13X + δ • r13Y) :=
      fun b => by split_ifs <;> assumption
    have hxr : ∀ b : A, R13Ge 2 (if b = a₀ then ru else rv) :=
      fun b => by split_ifs <;> assumption
    have hxb : ∀ b : A, R13Ge 1 (rho (φ (xA b))) := fun b => by
      rcases ha_cases b with rfl | rfl <;> assumption
    set P₁ := if b₁ = a₀ then α • r13X + β • r13Y else γ • r13X + δ • r13Y
    set P₂ := if b₂ = a₀ then α • r13X + β • r13Y else γ • r13X + δ • r13Y
    set P₃ := if b₃ = a₀ then α • r13X + β • r13Y else γ • r13X + δ • r13Y
    set R₁ := if b₁ = a₀ then ru else rv
    set R₂ := if b₂ = a₀ then ru else rv
    set R₃ := if b₃ = a₀ then ru else rv
    have t1 : P₁ * P₂ * R₃ = 0 :=
      (r13Ge_mul (r13Ge_mul (hx0 b₁) (hx0 b₂)) (hxr b₃)).2.2.2 (by omega)
    have t2 : P₁ * R₂ * rho (φ (xA b₃)) = 0 :=
      (r13Ge_mul (r13Ge_mul (hx0 b₁) (hxr b₂)) (hxb b₃)).2.2.2 (by omega)
    have t3 : R₁ * (rho (φ (xA b₂)) * rho (φ (xA b₃))) = 0 :=
      (r13Ge_mul (hxr b₁) (r13Ge_mul (hxb b₂) (hxb b₃))).2.2.2 (by omega)
    calc rho (φ (xA b₁)) * rho (φ (xA b₂)) * rho (φ (xA b₃))
        = P₁ * (rho (φ (xA b₂)) * rho (φ (xA b₃))) + R₁ * (rho (φ (xA b₂)) * rho (φ (xA b₃))) := by
            rw [hx b₁]; noncomm_ring
      _ = P₁ * (rho (φ (xA b₂)) * rho (φ (xA b₃))) := by rw [t3, add_zero]
      _ = P₁ * P₂ * rho (φ (xA b₃)) + P₁ * R₂ * rho (φ (xA b₃)) := by
            conv_lhs => arg 2; arg 1; rw [hx b₂]
            noncomm_ring
      _ = P₁ * P₂ * rho (φ (xA b₃)) := by rw [t2, add_zero]
      _ = P₁ * P₂ * P₃ + P₁ * P₂ * R₃ := by
            conv_lhs => arg 2; rw [hx b₃]
            noncomm_ring
      _ = P₁ * P₂ * P₃ := by rw [t1, add_zero]
  intro s hs
  have hsφ : φ s = 0 := (hker s).mpr (TwoSidedIdeal.subset_span hs)
  have hs3 : IsLenGe 3 s := hker3 s hsφ
  have hcoeff0 : s - mk3 v₀ s = s - mk0 v₀ s - mk1 v₀ s - mk2 v₀ s - mk3 v₀ s := by
    have hm0 : mk0 v₀ s = 0 := by
      dsimp [mk0]
      have : PathAlgebra.coeff s (p0 v₀) = 0 := by
        by_contra hc; have := hs3 (p0 v₀) hc; simp [lp0] at this
      rw [this, zero_smul]
    have hm1 : mk1 v₀ s = 0 := by
      dsimp [mk1]
      exact Finset.sum_eq_zero fun a _ => by
        have : PathAlgebra.coeff s (p1 v₀ a) = 0 := by
          by_contra hc; have := hs3 (p1 v₀ a) hc; simp [lp1] at this
        rw [this, zero_smul]
    have hm2 : mk2 v₀ s = 0 := by
      dsimp [mk2]
      exact Finset.sum_eq_zero fun p _ => by
        have : PathAlgebra.coeff s (p2 v₀ p) = 0 := by
          by_contra hc; have := hs3 (p2 v₀ p) hc; simp [lp2] at this
        rw [this, zero_smul]
    rw [hm0, hm1, hm2, sub_zero, sub_zero, sub_zero]
  have hge4 : IsLenGe 4 (s - mk3 v₀ s) := by rw [hcoeff0]; exact trunc4 v₀ hv_uniq s
  have hR4 : rho (φ (mk3 v₀ s)) = 0 := by
    have h := (r13Ge_of_inJPow (hinJ hge4)).2.2.2 (by omega)
    rw [map_sub, map_sub, hsφ, map_zero, zero_sub, neg_eq_zero] at h
    exact h
  let k3 : Fin 8 → ZMod 5 := fun
    | 0 => PathAlgebra.coeff s (p3 v₀ (a₀, a₀, a₀))
    | 1 => PathAlgebra.coeff s (p3 v₀ (a₀, a₀, a₁))
    | 2 => PathAlgebra.coeff s (p3 v₀ (a₀, a₁, a₀))
    | 3 => PathAlgebra.coeff s (p3 v₀ (a₀, a₁, a₁))
    | 4 => PathAlgebra.coeff s (p3 v₀ (a₁, a₀, a₀))
    | 5 => PathAlgebra.coeff s (p3 v₀ (a₁, a₀, a₁))
    | 6 => PathAlgebra.coeff s (p3 v₀ (a₁, a₁, a₀))
    | 7 => PathAlgebra.coeff s (p3 v₀ (a₁, a₁, a₁))
  have hmk3_sum : mk3 v₀ s =
      k3 0 • PathAlgebra.single (p3 v₀ (a₀, a₀, a₀)) 1 +
      k3 1 • PathAlgebra.single (p3 v₀ (a₀, a₀, a₁)) 1 +
      k3 2 • PathAlgebra.single (p3 v₀ (a₀, a₁, a₀)) 1 +
      k3 3 • PathAlgebra.single (p3 v₀ (a₀, a₁, a₁)) 1 +
      k3 4 • PathAlgebra.single (p3 v₀ (a₁, a₀, a₀)) 1 +
      k3 5 • PathAlgebra.single (p3 v₀ (a₁, a₀, a₁)) 1 +
      k3 6 • PathAlgebra.single (p3 v₀ (a₁, a₁, a₀)) 1 +
      k3 7 • PathAlgebra.single (p3 v₀ (a₁, a₁, a₁)) 1 := by
    dsimp [mk3]
    simp only [Fintype.sum_prod_type, sum_A_eq]
    dsimp [k3]; abel
  let l3 := applyM3 α β γ δ k3
  let q3 : R13 :=
    l3 0 • (r13X * r13X * r13X) + l3 1 • (r13X * r13X * r13Y) +
    l3 2 • (r13X * r13Y * r13X) + l3 3 • (r13X * r13Y * r13Y) +
    l3 4 • (r13Y * r13X * r13X) + l3 5 • (r13Y * r13X * r13Y) +
    l3 6 • (r13Y * r13Y * r13X) + l3 7 • (r13Y * r13Y * r13Y)
  have hq3_eq : rho (φ (mk3 v₀ s)) = q3 := by
    rw [hmk3_sum]
    simp only [map_add, map_smul, hdeg3_prod, if_pos rfl, if_neg ha01.symm]
    exact alg_cubic_applyM3 r13X r13Y α β γ δ k3
  have hq3_0 : q3 = 0 := by rw [← hq3_eq, hR4]
  have hl3_inW : InW l3 := r13_cubic_inW_of_coeffs l3
    (by show q3.c7 = 0; rw [hq3_0]; rfl) (by show q3.c8 = 0; rw [hq3_0]; rfl)
    (by show q3.c9 = 0; rw [hq3_0]; rfl) (by show q3.c10 = 0; rw [hq3_0]; rfl)
    (by show q3.c11 = 0; rw [hq3_0]; rfl) (by show q3.c12 = 0; rw [hq3_0]; rfl)
  have hk3_inW : InW k3 := by
    have hW := applyM3_inW aM bM cM dM hl3_inW
    dsimp [l3] at hW
    rwa [applyM3_comp, hinv_00, hinv_01, hinv_10, hinv_11, applyM3_id] at hW
  have hk_01 : ∀ t : Fin 8, k3 t = -1 ∨ k3 t = 0 ∨ k3 t = 1 := fun t => by
    fin_cases t <;> exact hS s hs _
  rcases hk3_inW with ⟨hz0, hz7, hz14, hz24, hz36, hz56⟩
  have hz4 : k3 4 = 0 := zmod5_m2_zero (k3 4) (hk_01 4) (by rw [← hz24]; exact hk_01 2)
  have hz6 : k3 6 = 0 := zmod5_m2_zero (k3 6) (hk_01 6) (by rw [← hz56]; exact hk_01 5)
  have hz1 : k3 1 = 0 := hz14.trans hz4
  have hz2 : k3 2 = 0 := by rw [hz24, hz4, mul_zero]
  have hz3 : k3 3 = 0 := hz36.trans hz6
  have hz5 : k3 5 = 0 := by rw [hz56, hz6, mul_zero]
  have hmk3_0 : mk3 v₀ s = 0 := by
    rw [hmk3_sum, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7]
    simp only [zero_smul, add_zero]
  rwa [hmk3_0, sub_zero] at hge4

private lemma stepG_contradiction {V : Type} [Fintype V] [Quiver.{0} V] (v₀ : V)
    [∀ u v : V, Fintype (u ⟶ v)]
    (φ : PathAlgebra (ZMod 5) V →ₐ[ZMod 5] KG)
    (S : Set (PathAlgebra (ZMod 5) V))
    (hker : ∀ f : PathAlgebra (ZMod 5) V, φ f = 0 ↔ f ∈ TwoSidedIdeal.span S)
    (haug : ∀ {f : PathAlgebra (ZMod 5) V}, IsLenGe 1 f → aug (φ f) = 0)
    (hlift : ∀ {k : ℕ} {u : KG}, InJPow k u → ∃ h : PathAlgebra (ZMod 5) V, IsLenGe k h ∧ φ h = u)
    (hS4 : ∀ s ∈ S, IsLenGe 4 s) (a₀ a₁ : v₀ ⟶ v₀) (ha01 : a₀ ≠ a₁) : False := by
  have hker_ge4 : ∀ f : PathAlgebra (ZMod 5) V, φ f = 0 → IsLenGe 4 f := by
    intro f hf
    have hmem : f ∈ TwoSidedIdeal.span S := (hker f).mp hf
    have hle : TwoSidedIdeal.span S ≤ lenGeTwoSidedIdeal 4 :=
      TwoSidedIdeal.span_le.mpr fun s hs => (mem_lenGeTwoSidedIdeal 4 s).mpr (hS4 s hs)
    exact (mem_lenGeTwoSidedIdeal 4 f).mp (hle hmem)
  let x₀ : PathAlgebra (ZMod 5) V := PathAlgebra.single (p1 v₀ a₀) 1
  let x₁ : PathAlgebra (ZMod 5) V := PathAlgebra.single (p1 v₀ a₁) 1
  let u : KG := φ x₀
  let v : KG := φ x₁
  let g₃ : PathAlgebra (ZMod 5) V :=
    PathAlgebra.single (p3 v₀ (a₀, a₀, a₁)) 1 -
    (2 : ZMod 5) • PathAlgebra.single (p3 v₀ (a₀, a₁, a₀)) 1 +
    PathAlgebra.single (p3 v₀ (a₁, a₀, a₀)) 1
  have hp001 : PathAlgebra.single (p3 v₀ (a₀, a₀, a₁)) (1 : ZMod 5) = x₀ ^ 2 * x₁ := by
    dsimp [x₀, x₁, p1, p3]; rw [pow_two, mul_single_same, mul_one, mul_single_same, mul_one]; rfl
  have hp010 : PathAlgebra.single (p3 v₀ (a₀, a₁, a₀)) (1 : ZMod 5) = x₀ * x₁ * x₀ := by
    dsimp [x₀, x₁, p1, p3]; rw [mul_single_same, mul_one, mul_single_same, mul_one]; rfl
  have hp100 : PathAlgebra.single (p3 v₀ (a₁, a₀, a₀)) (1 : ZMod 5) = x₁ * x₀ ^ 2 := by
    dsimp [x₀, x₁, p1, p3]; rw [pow_two, mul_single_same, mul_one, mul_single_same, mul_one, ← Quiver.Path.comp_assoc]; rfl
  have hg₃_phi : φ g₃ = u ^ 2 * v - 2 * (u * v * u) + v * u ^ 2 := by
    dsimp [g₃, u, v]
    rw [hp001, hp010, hp100, map_add, map_sub, map_smul, map_mul, map_pow,
      map_mul, map_mul, map_mul, map_pow]
    have h2 : (2 : ZMod 5) • (φ x₀ * φ x₁ * φ x₀) = 2 * (φ x₀ * φ x₁ * φ x₀) := by
      calc (1 + 1 : ZMod 5) • (φ x₀ * φ x₁ * φ x₀)
          = (φ x₀ * φ x₁ * φ x₀) + (φ x₀ * φ x₁ * φ x₀) := by rw [add_smul, one_smul]
        _ = 2 * (φ x₀ * φ x₁ * φ x₀) := (two_mul _).symm
    rw [h2]
  have hg₃_in4 : InJPow 4 (φ g₃) := by
    rw [hg₃_phi]
    exact inJPow4_double_comm u v
      (haug (isLenGe_single _ _ (by simp [lp1])))
      (haug (isLenGe_single _ _ (by simp [lp1])))
  obtain ⟨h, hh4, hφh⟩ := hlift hg₃_in4
  have hgh4 : IsLenGe 4 (g₃ - h) := hker_ge4 _ (by rw [map_sub, hφh, sub_self])
  have hc_h : PathAlgebra.coeff h (p3 v₀ (a₀, a₀, a₁)) = 0 := by
    by_contra hne; have := hh4 (p3 v₀ (a₀, a₀, a₁)) hne; simp [lp3] at this
  have hc_g : PathAlgebra.coeff g₃ (p3 v₀ (a₀, a₀, a₁)) = 1 := by
    dsimp [g₃]
    have h010 : p3 v₀ (a₀, a₁, a₀) ≠ p3 v₀ (a₀, a₀, a₁) := fun h => by
      have := hp3_inj v₀ h; exact ha01 (Prod.ext_iff.mp (Prod.ext_iff.mp this).2).1.symm
    have h100 : p3 v₀ (a₁, a₀, a₀) ≠ p3 v₀ (a₀, a₀, a₁) := fun h => by
      have := hp3_inj v₀ h; exact ha01 (Prod.ext_iff.mp this).1.symm
    rw [coeff_add, coeff_sub, coeff_smul, coeff_single_self, coeff_single_ne h010,
      coeff_single_ne h100, mul_zero, sub_zero, add_zero]
  have hne : PathAlgebra.coeff (g₃ - h) (p3 v₀ (a₀, a₀, a₁)) ≠ 0 := by
    rw [coeff_sub, hc_g, hc_h, sub_zero]
    exact fun h => absurd h (by decide)
  have h43 := hgh4 (p3 v₀ (a₀, a₀, a₁)) hne
  simp [lp3] at h43

section BridgeToMonoidAlgebra

private structure LoopV (d : ℕ) : Type where
  mk ::

private instance (d : ℕ) : Unique (LoopV d) where
  default := LoopV.mk
  uniq | LoopV.mk => rfl

private instance (d : ℕ) : Fintype (LoopV d) := Unique.fintype
private instance (d : ℕ) : DecidableEq (LoopV d) := fun _ _ => isTrue (Subsingleton.elim _ _)
private instance (d : ℕ) : Quiver.{0} (LoopV d) where
  Hom _ _ := Fin d

private instance (d : ℕ) (u v : LoopV d) : Fintype (u ⟶ v) := Fin.fintype d
private instance (d : ℕ) (u v : LoopV d) : DecidableEq (u ⟶ v) := instDecidableEqFin d

private def pathToWord {d : ℕ} : ∀ {u v : LoopV d}, Quiver.Path u v → FreeMonoid (Fin d)
  | _, _, .nil => 1
  | _, _, .cons p a => pathToWord p * FreeMonoid.of a

private def listToPath {d : ℕ} : List (Fin d) → Quiver.Path (LoopV.mk : LoopV d) LoopV.mk :=
  List.foldl (fun p a => Quiver.Path.cons p a) Quiver.Path.nil

private lemma listToPath_append_singleton {d : ℕ} (l : List (Fin d)) (a : Fin d) :
    listToPath (l ++ [a]) = Quiver.Path.cons (listToPath l) a := by
  simp [listToPath, List.foldl_append]

private def wordToPath {d : ℕ} (w : FreeMonoid (Fin d)) :
    Quiver.Path (LoopV.mk : LoopV d) LoopV.mk :=
  listToPath w.toList

private lemma pathToWord_comp {d : ℕ} {u v w : LoopV d}
    (γ : Quiver.Path u v) (δ : Quiver.Path v w) :
    pathToWord (γ.comp δ) = pathToWord γ * pathToWord δ := by
  induction δ with
  | nil => simp [pathToWord]
  | cons δ' a ih =>
    change pathToWord (Quiver.Path.cons (γ.comp δ') a) = pathToWord γ * (pathToWord δ' * FreeMonoid.of a)
    simp only [pathToWord, ih, mul_assoc]

private lemma pathToWord_length {d : ℕ} {u v : LoopV d} (γ : Quiver.Path u v) :
    (pathToWord γ).length = γ.length := by
  induction γ with
  | nil => rfl
  | cons p a ih =>
    simp only [pathToWord, FreeMonoid.length_mul, ih, FreeMonoid.length_of, Quiver.Path.length_cons]

private lemma wordToPath_pathToWord_aux {d : ℕ} {u v : LoopV d} (γ : Quiver.Path u v) :
    (⟨LoopV.mk, LoopV.mk, wordToPath (pathToWord γ)⟩ : AllPath (LoopV d)) = ⟨u, v, γ⟩ := by
  induction γ with
  | nil =>
    cases u; rfl
  | @cons b c p a ih =>
    cases u; cases b; cases c
    have ih' : wordToPath (pathToWord p) = p := by
      simpa using ih
    simp only [wordToPath, pathToWord] at ih' ⊢
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, listToPath_append_singleton, ih']

private lemma pathToWord_wordToPath {d : ℕ} (w : FreeMonoid (Fin d)) :
    pathToWord (wordToPath w) = w := by
  have h : ∀ l : List (Fin d), pathToWord (listToPath l) = FreeMonoid.ofList l := by
    intro l
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l a ih =>
      rw [listToPath_append_singleton]
      simp only [pathToWord, ih, FreeMonoid.ofList_append, FreeMonoid.ofList_singleton]
  simpa [wordToPath] using h w.toList

private def pathEquivWord (d : ℕ) : AllPath (LoopV d) ≃ FreeMonoid (Fin d) where
  toFun q := pathToWord q.2.2
  invFun w := ⟨LoopV.mk, LoopV.mk, wordToPath w⟩
  left_inv q := by
    rcases q with ⟨u, v, γ⟩
    exact wordToPath_pathToWord_aux γ
  right_inv w := pathToWord_wordToPath w

private noncomputable def paToFreeFun (d : ℕ) (f : PathAlgebra (ZMod 5) (LoopV d)) :
    MonoidAlgebra (ZMod 5) (FreeMonoid (Fin d)) :=
  MonoidAlgebra.ofCoeff (Finsupp.equivMapDomain (pathEquivWord d) f.toFinsupp)

private noncomputable def freeToPaFun (d : ℕ) (g : MonoidAlgebra (ZMod 5) (FreeMonoid (Fin d))) :
    PathAlgebra (ZMod 5) (LoopV d) :=
  ⟨Finsupp.equivMapDomain (pathEquivWord d).symm g.coeff⟩

private lemma paToFreeFun_single (d : ℕ) (q : AllPath (LoopV d)) (r : ZMod 5) :
    paToFreeFun d (PathAlgebra.single q r) = MonoidAlgebra.single (pathEquivWord d q) r := by
  unfold paToFreeFun PathAlgebra.single
  rw [Finsupp.equivMapDomain_single, MonoidAlgebra.ofCoeff_single]

private lemma paToFreeFun_add (d : ℕ) (f g : PathAlgebra (ZMod 5) (LoopV d)) :
    paToFreeFun d (f + g) = paToFreeFun d f + paToFreeFun d g := by
  apply MonoidAlgebra.ext
  ext w
  change (Finsupp.equivMapDomain (pathEquivWord d) (f.toFinsupp + g.toFinsupp)) w =
    (Finsupp.equivMapDomain (pathEquivWord d) f.toFinsupp) w +
    (Finsupp.equivMapDomain (pathEquivWord d) g.toFinsupp) w
  simp [Finsupp.equivMapDomain_apply]

private lemma paToFreeFun_zero (d : ℕ) :
    paToFreeFun d 0 = 0 := by
  apply MonoidAlgebra.ext
  ext w
  change (Finsupp.equivMapDomain (pathEquivWord d) (0 : AllPath (LoopV d) →₀ ZMod 5)) w = 0
  simp [Finsupp.equivMapDomain_apply]

private lemma paToFreeFun_smul (d : ℕ) (r : ZMod 5) (f : PathAlgebra (ZMod 5) (LoopV d)) :
    paToFreeFun d (r • f) = r • paToFreeFun d f := by
  apply MonoidAlgebra.ext
  ext w
  change (Finsupp.equivMapDomain (pathEquivWord d) (r • f.toFinsupp)) w =
    r * (Finsupp.equivMapDomain (pathEquivWord d) f.toFinsupp) w
  simp [Finsupp.equivMapDomain_apply]

private lemma paToFreeFun_one (d : ℕ) :
    paToFreeFun d 1 = 1 := by
  rw [one_eq_sum]
  have h1 : (∑ v : LoopV d, PathAlgebra.single (⟨v, v, Quiver.Path.nil⟩ : AllPath (LoopV d)) (1 : ZMod 5)) =
      PathAlgebra.single ⟨LoopV.mk, LoopV.mk, Quiver.Path.nil⟩ 1 := by
    rw [Fintype.sum_unique]
  rw [h1, paToFreeFun_single]
  rfl

private lemma paToFreeFun_mul (d : ℕ) (f g : PathAlgebra (ZMod 5) (LoopV d)) :
    paToFreeFun d (f * g) = paToFreeFun d f * paToFreeFun d g := by
  cases f with | mk fa => cases g with | mk fb =>
  induction fa using Finsupp.induction_linear with
  | zero =>
    change paToFreeFun d ((0 : PathAlgebra (ZMod 5) (LoopV d)) * ⟨fb⟩) =
      paToFreeFun d 0 * paToFreeFun d ⟨fb⟩
    rw [zero_mul, paToFreeFun_zero, zero_mul]
  | add f₁ f₂ ih₁ ih₂ =>
    change paToFreeFun d (((⟨f₁⟩ : PathAlgebra (ZMod 5) (LoopV d)) + ⟨f₂⟩) * ⟨fb⟩) =
      paToFreeFun d ((⟨f₁⟩ : PathAlgebra (ZMod 5) (LoopV d)) + ⟨f₂⟩) * paToFreeFun d ⟨fb⟩
    rw [add_mul, paToFreeFun_add, paToFreeFun_add, add_mul, ih₁, ih₂]
  | single p r =>
    induction fb using Finsupp.induction_linear with
    | zero =>
      change paToFreeFun d (PathAlgebra.single p r * 0) =
        paToFreeFun d (PathAlgebra.single p r) * paToFreeFun d 0
      rw [mul_zero, paToFreeFun_zero, mul_zero]
    | add g₁ g₂ ih₁ ih₂ =>
      change paToFreeFun d (PathAlgebra.single p r * ((⟨g₁⟩ : PathAlgebra (ZMod 5) (LoopV d)) + ⟨g₂⟩)) =
        paToFreeFun d (PathAlgebra.single p r) * paToFreeFun d ((⟨g₁⟩ : PathAlgebra (ZMod 5) (LoopV d)) + ⟨g₂⟩)
      rw [mul_add, paToFreeFun_add, paToFreeFun_add, mul_add]
      exact congrArg₂ (· + ·) ih₁ ih₂
    | single q s =>
      rcases p with ⟨a, b, γ⟩; rcases q with ⟨c, e, δ⟩
      cases a; cases b; cases c; cases e
      change paToFreeFun d (PathAlgebra.single ⟨LoopV.mk, LoopV.mk, γ⟩ r *
          PathAlgebra.single ⟨LoopV.mk, LoopV.mk, δ⟩ s) =
        paToFreeFun d (PathAlgebra.single ⟨LoopV.mk, LoopV.mk, γ⟩ r) *
        paToFreeFun d (PathAlgebra.single ⟨LoopV.mk, LoopV.mk, δ⟩ s)
      rw [mul_single_same, paToFreeFun_single, paToFreeFun_single, paToFreeFun_single,
        MonoidAlgebra.single_mul_single]
      congr 1
      exact pathToWord_comp γ δ

private noncomputable def pathAlgEquivFree (d : ℕ) :
    PathAlgebra (ZMod 5) (LoopV d) ≃ₐ[ZMod 5] MonoidAlgebra (ZMod 5) (FreeMonoid (Fin d)) where
  toFun := paToFreeFun d
  invFun := freeToPaFun d
  left_inv f := by
    cases f with | mk fa =>
    apply pathAlg_ext
    intro q
    simp [freeToPaFun, paToFreeFun, PathAlgebra.coeff, Finsupp.equivMapDomain_apply]
  right_inv g := by
    apply MonoidAlgebra.ext
    ext w
    simp [freeToPaFun, paToFreeFun, Finsupp.equivMapDomain_apply]
  map_mul' := paToFreeFun_mul d
  map_add' := paToFreeFun_add d
  commutes' r := by
    change paToFreeFun d (r • (1 : PathAlgebra (ZMod 5) (LoopV d))) = algebraMap (ZMod 5) _ r
    rw [paToFreeFun_smul, paToFreeFun_one, Algebra.algebraMap_eq_smul_one]

private lemma coeff_symm_pathAlgEquivFree (d : ℕ)
    (g : MonoidAlgebra (ZMod 5) (FreeMonoid (Fin d))) (q : AllPath (LoopV d)) :
    PathAlgebra.coeff ((pathAlgEquivFree d).symm g) q = g.coeff (pathEquivWord d q) := by
  simp [pathAlgEquivFree, freeToPaFun, PathAlgebra.coeff, Finsupp.equivMapDomain_apply]

private lemma ker_ringQuot_mkAlgHom {K : Type} [Field K] {d : ℕ}
    (S : Set (MonoidAlgebra K (FreeMonoid (Fin d))))
    (x : MonoidAlgebra K (FreeMonoid (Fin d))) :
    RingQuot.mkAlgHom K (Rel K d S) x = 0 ↔ x ∈ TwoSidedIdeal.span S := by
  constructor
  · intro hx
    let I := TwoSidedIdeal.span S
    let f : MonoidAlgebra K (FreeMonoid (Fin d)) →+* I.ringCon.Quotient := I.ringCon.mk'
    have hrel : ∀ a b, Rel K d S a b → f a = f b := by
      rintro a b ⟨ha, rfl⟩
      have haI : a ∈ I := TwoSidedIdeal.subset_span ha
      exact Quotient.sound ((TwoSidedIdeal.rel_iff I a 0).mpr (by simpa using haI))
    have hfx : f x = 0 := by
      have h1 : RingQuot.lift (r := Rel K d S) ⟨f, hrel⟩ (RingQuot.mkRingHom (Rel K d S) x) = f x :=
        RingQuot.lift_mkRingHom_apply f hrel x
      have hmk : RingQuot.mkRingHom (Rel K d S) x = 0 := by
        have hcoe : (RingQuot.mkAlgHom K (Rel K d S) :
            MonoidAlgebra K (FreeMonoid (Fin d)) →+* RingQuot (Rel K d S)) =
            RingQuot.mkRingHom (Rel K d S) := RingQuot.mkAlgHom_coe K (Rel K d S)
        exact (congrFun (congrArg DFunLike.coe hcoe) x).symm.trans hx
      rw [← h1, hmk, map_zero]
    have hrc : I.ringCon x 0 := Quotient.exact (hfx.trans (map_zero f).symm)
    have hmem : x - 0 ∈ I := (TwoSidedIdeal.rel_iff I x 0).mp hrc
    simpa [I] using hmem
  · intro hx
    let kerI : TwoSidedIdeal (MonoidAlgebra K (FreeMonoid (Fin d))) :=
      TwoSidedIdeal.mk' {y | RingQuot.mkAlgHom K (Rel K d S) y = 0}
        (map_zero _)
        (fun {a b} ha hb => by
          show RingQuot.mkAlgHom K (Rel K d S) (a + b) = 0
          rw [map_add, ha, hb, add_zero])
        (fun {a} ha => by
          show RingQuot.mkAlgHom K (Rel K d S) (-a) = 0
          rw [map_neg, ha, neg_zero])
        (fun {a b} hb => by
          show RingQuot.mkAlgHom K (Rel K d S) (a * b) = 0
          rw [map_mul, hb, mul_zero])
        (fun {a b} ha => by
          show RingQuot.mkAlgHom K (Rel K d S) (a * b) = 0
          rw [map_mul, ha, zero_mul])
    have hle : TwoSidedIdeal.span S ≤ kerI :=
      TwoSidedIdeal.span_le.mpr fun s hs => by
        show s ∈ kerI
        dsimp only [kerI]
        rw [TwoSidedIdeal.mem_mk']
        show RingQuot.mkAlgHom K (Rel K d S) s = 0
        have := RingQuot.mkAlgHom_rel K (show Rel K d S s 0 from ⟨hs, rfl⟩)
        simpa using this
    have hmem : x ∈ kerI := hle hx
    dsimp only [kerI] at hmem
    rw [TwoSidedIdeal.mem_mk'] at hmem
    exact hmem

private lemma mem_span_image_equiv {A B : Type} [Ring A] [Ring B] (e : A ≃+* B)
    (S : Set B) (f : A) :
    e f ∈ TwoSidedIdeal.span S ↔ f ∈ TwoSidedIdeal.span (e.symm '' S) := by
  constructor
  · intro hf
    let J : TwoSidedIdeal B :=
      TwoSidedIdeal.mk' {y : B | e.symm y ∈ TwoSidedIdeal.span (e.symm '' S)}
        (by show e.symm 0 ∈ TwoSidedIdeal.span (e.symm '' S); rw [map_zero]; exact TwoSidedIdeal.zero_mem _)
        (fun {a b} ha hb => by
          show e.symm (a + b) ∈ TwoSidedIdeal.span (e.symm '' S)
          rw [map_add]; exact (TwoSidedIdeal.span _).add_mem ha hb)
        (fun {a} ha => by
          show e.symm (-a) ∈ TwoSidedIdeal.span (e.symm '' S)
          rw [map_neg]; exact (TwoSidedIdeal.span _).neg_mem ha)
        (fun {a b} hb => by
          show e.symm (a * b) ∈ TwoSidedIdeal.span (e.symm '' S)
          rw [map_mul]; exact (TwoSidedIdeal.span _).mul_mem_left _ _ hb)
        (fun {a b} ha => by
          show e.symm (a * b) ∈ TwoSidedIdeal.span (e.symm '' S)
          rw [map_mul]; exact (TwoSidedIdeal.span _).mul_mem_right _ _ ha)
    have hle : TwoSidedIdeal.span S ≤ J :=
      TwoSidedIdeal.span_le.mpr fun s hs => by
        show s ∈ J; dsimp only [J]; rw [TwoSidedIdeal.mem_mk']
        exact TwoSidedIdeal.subset_span ⟨s, hs, rfl⟩
    have hmem : e f ∈ J := hle hf
    dsimp only [J] at hmem
    rw [TwoSidedIdeal.mem_mk'] at hmem
    simpa using hmem
  · intro hf
    let J : TwoSidedIdeal A :=
      TwoSidedIdeal.mk' {x : A | e x ∈ TwoSidedIdeal.span S}
        (by show e 0 ∈ TwoSidedIdeal.span S; rw [map_zero]; exact TwoSidedIdeal.zero_mem _)
        (fun {a b} ha hb => by
          show e (a + b) ∈ TwoSidedIdeal.span S
          rw [map_add]; exact (TwoSidedIdeal.span S).add_mem ha hb)
        (fun {a} ha => by
          show e (-a) ∈ TwoSidedIdeal.span S
          rw [map_neg]; exact (TwoSidedIdeal.span S).neg_mem ha)
        (fun {a b} hb => by
          show e (a * b) ∈ TwoSidedIdeal.span S
          rw [map_mul]; exact (TwoSidedIdeal.span S).mul_mem_left _ _ hb)
        (fun {a b} ha => by
          show e (a * b) ∈ TwoSidedIdeal.span S
          rw [map_mul]; exact (TwoSidedIdeal.span S).mul_mem_right _ _ ha)
    have hle : TwoSidedIdeal.span (e.symm '' S) ≤ J :=
      TwoSidedIdeal.span_le.mpr fun s' hs' => by
        rcases hs' with ⟨s, hs, rfl⟩
        show e.symm s ∈ J; dsimp only [J]; rw [TwoSidedIdeal.mem_mk']
        show e (e.symm s) ∈ TwoSidedIdeal.span S
        simpa using TwoSidedIdeal.subset_span hs
    have hmem : f ∈ J := hle hf
    dsimp only [J] at hmem
    rw [TwoSidedIdeal.mem_mk'] at hmem
    exact hmem

end BridgeToMonoidAlgebra

end OMA.P_mo_429669

open OMA.S_mo_429669 OMA.P_mo_429669 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429669.main) := by
  intro hstmt
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨d, S, hS_orig, ⟨hAdm1, ⟨m, hAdm2⟩⟩, ⟨e⟩⟩ :=
    hstmt 5 (ZMod 5) Heis5 heis5_isPGroup
  let ePA : PathAlgebra (ZMod 5) (LoopV d) ≃ₐ[ZMod 5] MonoidAlgebra (ZMod 5) (FreeMonoid (Fin d)) :=
    pathAlgEquivFree d
  let mk : MonoidAlgebra (ZMod 5) (FreeMonoid (Fin d)) →ₐ[ZMod 5] RingQuot (Rel (ZMod 5) d S) :=
    RingQuot.mkAlgHom (ZMod 5) (Rel (ZMod 5) d S)
  let φ : PathAlgebra (ZMod 5) (LoopV d) →ₐ[ZMod 5] KG :=
    e.symm.toAlgHom.comp (mk.comp ePA.toAlgHom)
  let S' : Set (PathAlgebra (ZMod 5) (LoopV d)) := ePA.symm '' S
  have hsurj : Function.Surjective φ :=
    e.symm.surjective.comp ((RingQuot.mkAlgHom_surjective (ZMod 5) (Rel (ZMod 5) d S)).comp ePA.surjective)
  have hker : ∀ f : PathAlgebra (ZMod 5) (LoopV d), φ f = 0 ↔ f ∈ TwoSidedIdeal.span S' := by
    intro f
    have h1 : φ f = 0 ↔ mk (ePA f) = 0 := by
      constructor
      · intro h
        apply e.symm.injective
        simpa [φ] using h
      · intro h
        show e.symm (mk (ePA f)) = 0
        rw [h, map_zero]
    rw [h1, ker_ringQuot_mkAlgHom]
    exact mem_span_image_equiv ePA.toRingEquiv S f
  have hS : ∀ s' ∈ S', ∀ q : AllPath (LoopV d),
      PathAlgebra.coeff s' q = -1 ∨ PathAlgebra.coeff s' q = 0 ∨ PathAlgebra.coeff s' q = 1 := by
    rintro s' ⟨s, hs, rfl⟩ q
    rw [coeff_symm_pathAlgEquivFree]
    rcases hS_orig s hs (pathEquivWord d q) with h0 | h1 | hm1
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr h1)
    · exact Or.inl hm1
  have hge2 : ∀ f : PathAlgebra (ZMod 5) (LoopV d), φ f = 0 → IsLenGe 2 f := by
    intro f hf
    have hmem : f ∈ TwoSidedIdeal.span S' := (hker f).mp hf
    have hle : TwoSidedIdeal.span S' ≤ lenGeTwoSidedIdeal 2 :=
      TwoSidedIdeal.span_le.mpr fun s' hs' => by
        rcases hs' with ⟨s, hs, rfl⟩
        show ePA.symm s ∈ lenGeTwoSidedIdeal 2
        rw [mem_lenGeTwoSidedIdeal]
        intro q hq
        rw [coeff_symm_pathAlgEquivFree] at hq
        have hlen := pathToWord_length q.2.2
        by_contra hlt
        have hlt' : (pathEquivWord d q).length < 2 := by
          change (pathToWord q.2.2).length < 2
          omega
        exact hq (hAdm1 s hs (pathEquivWord d q) hlt')
    exact (mem_lenGeTwoSidedIdeal 2 f).mp (hle hmem)
  let N : ℕ := max m 2
  have hnil : ∀ f : PathAlgebra (ZMod 5) (LoopV d), IsLenGe N f → φ f = 0 := by
    intro f hf
    have hf_eq : f = ∑ q ∈ f.toFinsupp.support, PathAlgebra.coeff f q • PathAlgebra.single q 1 := by
      apply pathAlg_ext
      intro t
      rw [coeff_sum]
      classical
      have hterm : ∀ q, PathAlgebra.coeff (PathAlgebra.coeff f q • PathAlgebra.single q (1 : ZMod 5)) t =
          if q = t then PathAlgebra.coeff f q else 0 := by
        intro q
        rw [coeff_smul]
        by_cases hqt : q = t
        · subst hqt; simp [coeff_single_self]
        · simp [coeff_single_ne hqt, hqt]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      split_ifs with ht
      · rfl
      · exact (Finsupp.notMem_support_iff.mp ht)
    rw [hf_eq, map_sum]
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [map_smul]
    have hq_ne : PathAlgebra.coeff f q ≠ 0 := Finsupp.mem_support_iff.mp hq
    have hq_len : N ≤ q.2.2.length := hf q hq_ne
    have hm_len : m ≤ (pathEquivWord d q).length := by
      change m ≤ (pathToWord q.2.2).length
      rw [pathToWord_length]
      exact le_trans (le_max_left m 2) hq_len
    have hmk0 : mk (ePA (PathAlgebra.single q 1)) = 0 := by
      change mk (paToFreeFun d (PathAlgebra.single q 1)) = 0
      rw [paToFreeFun_single]
      exact hAdm2 (pathEquivWord d q) hm_len
    have hphi0 : φ (PathAlgebra.single q 1) = 0 := by
      show e.symm (mk (ePA (PathAlgebra.single q 1))) = 0
      rw [hmk0, map_zero]
    rw [hphi0, smul_zero]
  obtain ⟨he_phi, v₀, hv_uniq⟩ := stepA_unique_vertex φ hge2
  have haug : ∀ {f : PathAlgebra (ZMod 5) (LoopV d)}, IsLenGe 1 f → aug (φ f) = 0 :=
    fun hf => stepB_aug_phi φ N hnil hf
  have hinJ : ∀ {k : ℕ} {f : PathAlgebra (ZMod 5) (LoopV d)}, IsLenGe k f → InJPow k (φ f) :=
    fun hf => stepB_inJPow_phi φ haug hf
  have hlift : ∀ {k : ℕ} {u : KG}, InJPow k u →
      ∃ h : PathAlgebra (ZMod 5) (LoopV d), IsLenGe k h ∧ φ h = u :=
    fun hu => stepB_exists_isLenGe v₀ hv_uniq φ hsurj (he_phi v₀) haug hu
  classical
  obtain ⟨a₀, a₁, aM, bM, cM, dM, ha01, ha_cases, sum_A_eq, hmk1_zero,
      hinv_00, hinv_01, hinv_10, hinv_11⟩ :=
    stepD_linear_basis v₀ hv_uniq φ hsurj hge2 (he_phi v₀) haug hinJ hlift
  have hker3 : ∀ f : PathAlgebra (ZMod 5) (LoopV d), φ f = 0 → IsLenGe 3 f :=
    stepE_ker_isLenGe3 v₀ hv_uniq φ (he_phi v₀) haug hinJ
      a₀ a₁ aM bM cM dM ha01 ha_cases sum_A_eq hmk1_zero hinv_00 hinv_01 hinv_10 hinv_11
  have hS4 : ∀ s ∈ S', IsLenGe 4 s :=
    stepF_s_isLenGe4 v₀ hv_uniq φ haug hinJ S' hker hS hker3
      a₀ a₁ aM bM cM dM ha01 ha_cases sum_A_eq hinv_00 hinv_01 hinv_10 hinv_11
  exact stepG_contradiction v₀ φ S' hker haug hlift hS4 a₀ a₁ ha01
