import Mathlib

/-!
# Can a quiver algebra with acyclic quiver be derived equivalent to a quiver algebra with non-acyclic quiver?

Source: https://mathoverflow.net/questions/311643

In representation theory of finite-dimensional algebras over a field `K`, a bound
quiver algebra is a quotient `KQ / I` of a finite quiver's path algebra by an
admissible two-sided ideal `I` (`J^N ⊆ I ⊆ J^2` for some `N ≥ 2`, where `J` is the
arrow ideal). A quiver is acyclic if it has no oriented cycle of positive length.
Two algebras are derived equivalent if there is a `ℤ`-shift-commuting triangulated
equivalence between the derived categories of their module categories.

As clarified in the question comments, there do exist bound quiver algebras `K Q₁ / I₁`
and `K Q₂ / I₂` (with `I₁, I₂` admissible) that are derived equivalent even though `Q₁`
is acyclic and `Q₂` is non-acyclic.
-/

namespace OMA.S_mo_311643

/-- Paths in a quiver `V`, bundled with their source and target vertices. -/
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
          | insert v s hv ih =>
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
          | insert v s hv ih =>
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
      exact Finsupp.sum_congr fun p _ => by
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

/-- A quiver is acyclic if every oriented cycle has length `0`. -/
def IsAcyclic (V : Type) [Quiver.{0} V] : Prop :=
  ∀ (v : V) (p : Quiver.Path v v), p.length = 0

/-- A two-sided ideal `I` of `PathAlgebra K V` is admissible if `J^N ⊆ I ⊆ J^2`
for some `N ≥ 2`, where `J` is the arrow ideal. -/
def IsAdmissible {K : Type} [CommRing K] {V : Type} [Fintype V] [Quiver.{0} V]
    (I : TwoSidedIdeal (PathAlgebra K V)) : Prop :=
  (∀ f ∈ I, ∀ q : AllPath V, PathAlgebra.coeff f q ≠ 0 → 2 ≤ q.2.2.length) ∧
  (∃ N : ℕ, 2 ≤ N ∧ ∀ f : PathAlgebra K V,
    (∀ q : AllPath V, PathAlgebra.coeff f q ≠ 0 → N ≤ q.2.2.length) → f ∈ I)

theorem main :
    ∀ (K : Type) [Field K],
      ∃ (V₁ : Type) (_ : Fintype V₁) (_ : Quiver.{0} V₁) (_ : ∀ u v : V₁, Fintype (u ⟶ v))
        (I₁ : TwoSidedIdeal (PathAlgebra K V₁))
        (V₂ : Type) (_ : Fintype V₂) (_ : Quiver.{0} V₂) (_ : ∀ u v : V₂, Fintype (u ⟶ v))
        (I₂ : TwoSidedIdeal (PathAlgebra K V₂)),
        IsAcyclic V₁ ∧ ¬ IsAcyclic V₂ ∧ IsAdmissible I₁ ∧ IsAdmissible I₂ ∧
        (letI := _root_.HasDerivedCategory.standard (ModuleCat.{0} I₁.ringCon.Quotient)
         letI := _root_.HasDerivedCategory.standard (ModuleCat.{0} I₂.ringCon.Quotient)
         ∃ (e : _root_.DerivedCategory (ModuleCat.{0} I₁.ringCon.Quotient) ≌
             _root_.DerivedCategory (ModuleCat.{0} I₂.ringCon.Quotient)),
           ∃ (_ : e.functor.CommShift ℤ), e.functor.IsTriangulated) := by
  sorry

end OMA.S_mo_311643
