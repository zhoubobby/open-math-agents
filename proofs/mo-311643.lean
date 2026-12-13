import OMAStatements.S_mo_311643

namespace OMA.P_mo_311643

open OMA.S_mo_311643
open CategoryTheory

section PathAlgebraBasics

variable {K : Type} [CommRing K] {V : Type} [Quiver.{0} V]

private lemma pathAlg_ext {f g : PathAlgebra K V}
    (h : ∀ q : AllPath V, PathAlgebra.coeff f q = PathAlgebra.coeff g q) : f = g := by
  cases f; cases g; congr 1; exact Finsupp.ext h

@[simp]
private lemma coeff_zero (q : AllPath V) : PathAlgebra.coeff (0 : PathAlgebra K V) q = 0 := rfl

@[simp]
private lemma coeff_add (f g : PathAlgebra K V) (q : AllPath V) :
    PathAlgebra.coeff (f + g) q = PathAlgebra.coeff f q + PathAlgebra.coeff g q := rfl

@[simp]
private lemma coeff_neg (f : PathAlgebra K V) (q : AllPath V) :
    PathAlgebra.coeff (-f) q = -PathAlgebra.coeff f q := rfl

@[simp]
private lemma coeff_sub (f g : PathAlgebra K V) (q : AllPath V) :
    PathAlgebra.coeff (f - g) q = PathAlgebra.coeff f q - PathAlgebra.coeff g q := rfl

@[simp]
private lemma coeff_smul (r : K) (f : PathAlgebra K V) (q : AllPath V) :
    PathAlgebra.coeff (r • f) q = r * PathAlgebra.coeff f q := rfl

@[simp]
private lemma coeff_single (p q : AllPath V) (r : K) [DecidableEq (AllPath V)] :
    PathAlgebra.coeff (PathAlgebra.single p r : PathAlgebra K V) q = if p = q then r else 0 := by
  simp [PathAlgebra.coeff, PathAlgebra.single, Finsupp.single_apply]

private lemma coeff_single_self (p : AllPath V) (r : K) :
    PathAlgebra.coeff (PathAlgebra.single p r : PathAlgebra K V) p = r := by
  classical simp [PathAlgebra.coeff, PathAlgebra.single]

private lemma single_zero (p : AllPath V) : (PathAlgebra.single p (0 : K) : PathAlgebra K V) = 0 := by
  apply pathAlg_ext; classical intro q; simp

private lemma single_add (p : AllPath V) (r s : K) :
    (PathAlgebra.single p (r + s) : PathAlgebra K V) =
      PathAlgebra.single p r + PathAlgebra.single p s := by
  apply pathAlg_ext; classical intro q; simp only [coeff_single, coeff_add]; split_ifs <;> simp

private lemma single_smul (p : AllPath V) (r s : K) :
    (PathAlgebra.single p (r * s) : PathAlgebra K V) = r • PathAlgebra.single p s := by
  apply pathAlg_ext; classical intro q; simp only [coeff_single, coeff_smul]; split_ifs <;> simp

private lemma mul_single_single {a b c d : V} (γ : Quiver.Path a b) (δ : Quiver.Path c d) (r s : K) :
    (PathAlgebra.single ⟨a, b, γ⟩ r : PathAlgebra K V) * PathAlgebra.single ⟨c, d, δ⟩ s =
      letI := Classical.propDecidable
      if h : b = c then PathAlgebra.single ⟨a, d, γ.comp (h ▸ δ)⟩ (r * s) else 0 := by
  apply pathAlg_ext
  intro q
  change (PathAlgebra.mulFinsupp (Finsupp.single ⟨a, b, γ⟩ r) (Finsupp.single ⟨c, d, δ⟩ s)) q = _
  unfold PathAlgebra.mulFinsupp
  have h1 : ∀ (q' : AllPath V) (s' : K), PathAlgebra.mulPaths ⟨a, b, γ⟩ q' (0 : K) s' = 0 := fun ⟨u, v, η⟩ s' => by
    dsimp [PathAlgebra.mulPaths]; split_ifs <;> simp
  have h2 : ∀ (p : AllPath V) (r' : K), PathAlgebra.mulPaths p ⟨c, d, δ⟩ r' (0 : K) = 0 := fun ⟨u, v, η⟩ r' => by
    dsimp [PathAlgebra.mulPaths]; split_ifs <;> simp
  have hs1 : (Finsupp.single (⟨a, b, γ⟩ : AllPath V) r).sum
      (fun p r' => (Finsupp.single (⟨c, d, δ⟩ : AllPath V) s).sum fun q' s' => PathAlgebra.mulPaths p q' r' s') =
      (Finsupp.single (⟨c, d, δ⟩ : AllPath V) s).sum fun q' s' => PathAlgebra.mulPaths ⟨a, b, γ⟩ q' r s' := by
    rw [Finsupp.sum_single_index]
    exact Finset.sum_eq_zero fun t _ => by dsimp only; rw [h1 t]
  have hs2 : ((Finsupp.single (⟨c, d, δ⟩ : AllPath V) s).sum fun q' s' => PathAlgebra.mulPaths ⟨a, b, γ⟩ q' r s') =
      PathAlgebra.mulPaths ⟨a, b, γ⟩ ⟨c, d, δ⟩ r s :=
    Finsupp.sum_single_index (h2 ⟨a, b, γ⟩ r)
  rw [hs1, hs2]
  dsimp [PathAlgebra.mulPaths]
  split_ifs <;> rfl

private lemma mul_single_eq {a b c : V} (γ : Quiver.Path a b) (δ : Quiver.Path b c) (r s : K) :
    (PathAlgebra.single ⟨a, b, γ⟩ r : PathAlgebra K V) * PathAlgebra.single ⟨b, c, δ⟩ s =
      PathAlgebra.single ⟨a, c, γ.comp δ⟩ (r * s) := by
  rw [mul_single_single, dif_pos rfl]

private lemma mul_single_ne {a b c d : V} (γ : Quiver.Path a b) (δ : Quiver.Path c d) (r s : K)
    (h : b ≠ c) :
    (PathAlgebra.single ⟨a, b, γ⟩ r : PathAlgebra K V) * PathAlgebra.single ⟨c, d, δ⟩ s = 0 := by
  rw [mul_single_single, dif_neg h]

private lemma coeff_mulFinsupp_len (f g : AllPath V →₀ K) (n : ℕ)
    (h : ∀ p q : AllPath V, f p ≠ 0 → g q ≠ 0 → n ≤ p.2.2.length + q.2.2.length)
    (t : AllPath V) (ht : (PathAlgebra.mulFinsupp f g) t ≠ 0) : n ≤ t.2.2.length := by
  unfold PathAlgebra.mulFinsupp at ht
  rw [Finsupp.sum_apply] at ht
  obtain ⟨p, hp, hpt⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  dsimp only at hpt
  rw [Finsupp.sum_apply] at hpt
  obtain ⟨q, hq, hqpt⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpt
  rcases p with ⟨a, b, γ⟩; rcases q with ⟨c, d, δ⟩
  dsimp [PathAlgebra.mulPaths] at hqpt
  split_ifs at hqpt with hbc
  · subst hbc
    classical rw [Finsupp.single_apply] at hqpt
    split_ifs at hqpt with hteq
    · rw [← hteq]
      dsimp
      rw [Quiver.Path.length_comp]
      exact h ⟨a, b, γ⟩ ⟨b, d, δ⟩ (Finsupp.mem_support_iff.mp hp) (Finsupp.mem_support_iff.mp hq)
    · exact absurd rfl hqpt
  · exact absurd rfl hqpt

private noncomputable def pathLenIdeal [Fintype V] (n : ℕ) : TwoSidedIdeal (PathAlgebra K V) :=
  TwoSidedIdeal.mk' {f : PathAlgebra K V | ∀ q : AllPath V, PathAlgebra.coeff f q ≠ 0 → n ≤ q.2.2.length}
    (fun q h => absurd rfl h)
    (fun {f g} hf hg q hq => by
      by_cases h1 : PathAlgebra.coeff f q = 0
      · apply hg; intro h2; apply hq; rw [coeff_add, h1, h2, add_zero]
      · exact hf q h1)
    (fun {f} hf q hq => hf q (fun h => hq (by rw [coeff_neg, h, neg_zero])))
    (fun {f g} hg q hq => by
      refine coeff_mulFinsupp_len f.toFinsupp g.toFinsupp n (fun p q' _ hq' => ?_) q hq
      exact le_add_of_nonneg_of_le (Nat.zero_le _) (hg q' hq'))
    (fun {f g} hf q hq => by
      refine coeff_mulFinsupp_len f.toFinsupp g.toFinsupp n (fun p q' hp _ => ?_) q hq
      exact le_add_of_le_of_nonneg (hf p hp) (Nat.zero_le _))

private lemma mem_pathLenIdeal [Fintype V] (n : ℕ) (f : PathAlgebra K V) :
    f ∈ pathLenIdeal (K := K) n ↔
      ∀ q : AllPath V, PathAlgebra.coeff f q ≠ 0 → n ≤ q.2.2.length := by
  change (∀ q : AllPath V, PathAlgebra.coeff (f - 0) q ≠ 0 → n ≤ q.2.2.length) ↔ _
  simp only [sub_zero]

private lemma mem_pathLenIdeal_of [Fintype V] (n : ℕ) {f : PathAlgebra K V}
    (h : ∀ q : AllPath V, PathAlgebra.coeff f q ≠ 0 → n ≤ q.2.2.length) :
    f ∈ pathLenIdeal (K := K) n :=
  (mem_pathLenIdeal n f).mpr h

private lemma of_mem_pathLenIdeal [Fintype V] (n : ℕ) {f : PathAlgebra K V}
    (hf : f ∈ pathLenIdeal (K := K) n) :
    ∀ q : AllPath V, PathAlgebra.coeff f q ≠ 0 → n ≤ q.2.2.length :=
  (mem_pathLenIdeal n f).mp hf

private lemma finsupp_sum_single_eq (f : PathAlgebra K V) :
    f = ∑ q ∈ f.toFinsupp.support, PathAlgebra.single q (PathAlgebra.coeff f q) := by
  apply pathAlg_ext
  intro q
  change f.toFinsupp q = (∑ p ∈ f.toFinsupp.support, PathAlgebra.single p (f.toFinsupp p) : PathAlgebra K V).toFinsupp q
  have hsum : ∀ (s : Finset (AllPath V)),
      (∑ p ∈ s, (PathAlgebra.single p (f.toFinsupp p) : PathAlgebra K V)).toFinsupp =
        ∑ p ∈ s, Finsupp.single p (f.toFinsupp p) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp; rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg (Finsupp.single a (f.toFinsupp a) + ·) ih
  rw [hsum]
  change f.toFinsupp q = (f.toFinsupp.sum fun p v => Finsupp.single p v) q
  rw [Finsupp.sum_single]

end PathAlgebraBasics

section QuiversAndIdeals

/-- Vertices of the acyclic quiver `Q₁`. -/
structure Q1V : Type where
  val : Fin 3
  deriving DecidableEq

instance : Fintype Q1V :=
  Fintype.ofEquiv (Fin 3) ⟨Q1V.mk, Q1V.val, fun _ => rfl, fun ⟨_⟩ => rfl⟩

/-- Arrows of `Q₁`: `a : 1 ⟶ 0`, `b : 2 ⟶ 1`, `c : 2 ⟶ 0`. -/
inductive Q1Hom : Q1V → Q1V → Type where
  | a : Q1Hom ⟨1⟩ ⟨0⟩
  | b : Q1Hom ⟨2⟩ ⟨1⟩
  | c : Q1Hom ⟨2⟩ ⟨0⟩
  deriving DecidableEq

instance : Quiver.{0} Q1V := ⟨Q1Hom⟩

instance (u v : Q1V) : Fintype (u ⟶ v) :=
  match u, v with
  | ⟨1⟩, ⟨0⟩ => ⟨{Q1Hom.a}, fun x => by change Q1Hom _ _ at x; cases x; simp⟩
  | ⟨2⟩, ⟨1⟩ => ⟨{Q1Hom.b}, fun x => by change Q1Hom _ _ at x; cases x; simp⟩
  | ⟨2⟩, ⟨0⟩ => ⟨{Q1Hom.c}, fun x => by change Q1Hom _ _ at x; cases x; simp⟩
  | ⟨0⟩, ⟨0⟩ | ⟨0⟩, ⟨1⟩ | ⟨0⟩, ⟨2⟩ | ⟨1⟩, ⟨1⟩ | ⟨1⟩, ⟨2⟩ | ⟨2⟩, ⟨2⟩ =>
    ⟨∅, fun x => by change Q1Hom _ _ at x; cases x⟩

private lemma q1_hom_lt {u v : Q1V} (f : u ⟶ v) : v.val.val < u.val.val := by
  change Q1Hom u v at f
  cases f <;> decide

private lemma q1_path_le {u v : Q1V} (p : Quiver.Path u v) : v.val.val + p.length ≤ u.val.val := by
  induction p with
  | nil => simp
  | cons p f ih =>
    have hlt := q1_hom_lt f
    simp only [Quiver.Path.length_cons]
    omega

private lemma q1_isAcyclic : IsAcyclic Q1V := by
  intro v p
  have h := q1_path_le p
  omega

private lemma q1_path_length_le_two {u v : Q1V} (p : Quiver.Path u v) : p.length ≤ 2 := by
  have h := q1_path_le p
  have hu : u.val.val ≤ 2 := Nat.lt_succ_iff.mp u.val.isLt
  omega

private noncomputable def baElement (K : Type) [Field K] : PathAlgebra K Q1V :=
  PathAlgebra.single ⟨⟨2⟩, ⟨0⟩, (Quiver.Path.cons .nil Q1Hom.b).cons Q1Hom.a⟩ 1

private noncomputable def I1 (K : Type) [Field K] : TwoSidedIdeal (PathAlgebra K Q1V) :=
  TwoSidedIdeal.span {baElement K}

private lemma I1_isAdmissible (K : Type) [Field K] : IsAdmissible (I1 K) := by
  refine ⟨?_, 3, by decide, ?_⟩
  · intro f hf q hq
    have hle : I1 K ≤ pathLenIdeal 2 := by
      refine TwoSidedIdeal.span_le.mpr ?_
      intro x hx
      rcases Set.mem_singleton_iff.mp hx with rfl
      refine mem_pathLenIdeal_of 2 fun q' hq' => ?_
      dsimp [baElement] at hq'
      classical rw [coeff_single] at hq'
      split_ifs at hq' with heq
      · subst heq; decide
      · exact False.elim (hq' rfl)
    exact of_mem_pathLenIdeal 2 (hle hf) q hq
  · intro f hf
    have hf0 : f = 0 := by
      apply pathAlg_ext
      intro q
      by_contra hne
      have hlen := hf q hne
      have hle := q1_path_length_le_two q.2.2
      omega
    rw [hf0]
    exact (I1 K).zero_mem

/-- Vertices of the non-acyclic quiver `Q₂`. -/
structure Q2V : Type where
  val : Fin 3
  deriving DecidableEq

instance : Fintype Q2V :=
  Fintype.ofEquiv (Fin 3) ⟨Q2V.mk, Q2V.val, fun _ => rfl, fun ⟨_⟩ => rfl⟩

/-- Arrows of `Q₂`: `α : 0 ⟶ 2`, `β : 2 ⟶ 0`, `γ : 1 ⟶ 2`. -/
inductive Q2Hom : Q2V → Q2V → Type where
  | alpha : Q2Hom ⟨0⟩ ⟨2⟩
  | beta : Q2Hom ⟨2⟩ ⟨0⟩
  | gamma : Q2Hom ⟨1⟩ ⟨2⟩
  deriving DecidableEq

instance : Quiver.{0} Q2V := ⟨Q2Hom⟩

instance (u v : Q2V) : Fintype (u ⟶ v) :=
  match u, v with
  | ⟨0⟩, ⟨2⟩ => ⟨{Q2Hom.alpha}, fun x => by change Q2Hom _ _ at x; cases x; simp⟩
  | ⟨2⟩, ⟨0⟩ => ⟨{Q2Hom.beta}, fun x => by change Q2Hom _ _ at x; cases x; simp⟩
  | ⟨1⟩, ⟨2⟩ => ⟨{Q2Hom.gamma}, fun x => by change Q2Hom _ _ at x; cases x; simp⟩
  | ⟨0⟩, ⟨0⟩ | ⟨0⟩, ⟨1⟩ | ⟨1⟩, ⟨0⟩ | ⟨1⟩, ⟨1⟩ | ⟨2⟩, ⟨1⟩ | ⟨2⟩, ⟨2⟩ =>
    ⟨∅, fun x => by change Q2Hom _ _ at x; cases x⟩

private lemma q2_not_isAcyclic : ¬ IsAcyclic Q2V := by
  intro h
  let cyc : Quiver.Path (⟨0⟩ : Q2V) ⟨0⟩ := (Quiver.Path.cons .nil Q2Hom.alpha).cons Q2Hom.beta
  have hlen := h ⟨0⟩ cyc
  simp [cyc] at hlen

private noncomputable def alphaBetaPath : Quiver.Path (⟨0⟩ : Q2V) ⟨0⟩ :=
  (Quiver.Path.cons .nil Q2Hom.alpha).cons Q2Hom.beta

private noncomputable def alphaBetaElement (K : Type) [Field K] : PathAlgebra K Q2V :=
  PathAlgebra.single ⟨⟨0⟩, ⟨0⟩, alphaBetaPath⟩ 1

private noncomputable def I2 (K : Type) [Field K] : TwoSidedIdeal (PathAlgebra K Q2V) :=
  TwoSidedIdeal.span {alphaBetaElement K}

private lemma q2_path_factor_alphaBeta {u v : Q2V} (p : Quiver.Path u v) (hp : 4 ≤ p.length) :
    ∃ (p₁ : Quiver.Path u ⟨0⟩) (p₂ : Quiver.Path ⟨0⟩ v),
      p = p₁.comp (alphaBetaPath.comp p₂) := by
  cases p with
  | nil => simp at hp
  | cons p₁ f₁ =>
    cases p₁ with
    | nil => simp at hp
    | cons p₂ f₂ =>
      cases p₂ with
      | nil => simp at hp
      | cons p₃ f₃ =>
        change Q2Hom _ _ at f₁
        cases f₁
        · change Q2Hom _ _ at f₂
          cases f₂
          change Q2Hom _ _ at f₃
          cases f₃
          · exact ⟨p₃, Quiver.Path.cons .nil Q2Hom.alpha, rfl⟩
          · cases p₃ with
            | nil => simp at hp
            | cons p₄ f₄ => change Q2Hom _ _ at f₄; cases f₄
        · change Q2Hom _ _ at f₂
          cases f₂
          · exact ⟨p₃.cons f₃, .nil, rfl⟩
          · change Q2Hom _ _ at f₃
            cases f₃
        · change Q2Hom _ _ at f₂
          cases f₂

private lemma I2_isAdmissible (K : Type) [Field K] : IsAdmissible (I2 K) := by
  refine ⟨?_, 4, by decide, ?_⟩
  · intro f hf q hq
    have hle : I2 K ≤ pathLenIdeal 2 := by
      refine TwoSidedIdeal.span_le.mpr ?_
      intro x hx
      rcases Set.mem_singleton_iff.mp hx with rfl
      refine mem_pathLenIdeal_of 2 fun q' hq' => ?_
      dsimp [alphaBetaElement] at hq'
      classical rw [coeff_single] at hq'
      split_ifs at hq' with heq
      · subst heq; decide
      · exact False.elim (hq' rfl)
    exact of_mem_pathLenIdeal 2 (hle hf) q hq
  · intro f hf
    rw [finsupp_sum_single_eq f]
    refine (I2 K).asIdeal.sum_mem fun q hq => ?_
    rcases q with ⟨u, v, p⟩
    have hlen : 4 ≤ p.length := hf ⟨u, v, p⟩ (Finsupp.mem_support_iff.mp hq)
    obtain ⟨p₁, p₂, hp_eq⟩ := q2_path_factor_alphaBeta p hlen
    have hsingle : PathAlgebra.single ⟨u, v, p⟩ (PathAlgebra.coeff f ⟨u, v, p⟩) =
        PathAlgebra.single ⟨u, ⟨0⟩, p₁⟩ (PathAlgebra.coeff f ⟨u, v, p⟩) *
          (alphaBetaElement K * PathAlgebra.single ⟨⟨0⟩, v, p₂⟩ 1) := by
      rw [hp_eq]
      dsimp [alphaBetaElement]
      rw [mul_single_eq, mul_single_eq, one_mul, mul_one]
    rw [hsingle]
    exact (I2 K).mul_mem_left _ _ ((I2 K).mul_mem_right _ _ (TwoSidedIdeal.subset_span (Set.mem_singleton _)))

end QuiversAndIdeals

section QuiverReps

section GenericEval

variable {K : Type} [Field K] {V : Type} [Fintype V] [Quiver.{0} V]

private def evalPath {M : Type} [AddCommGroup M] [Module K M]
    (P : V → Module.End K M) (E : ∀ u v : V, (u ⟶ v) → Module.End K M)
    {u : V} : ∀ {v : V}, Quiver.Path u v → Module.End K M
  | _, .nil => P u
  | _, .cons p f => evalPath P E p ∘ₗ E _ _ f

omit [Fintype V] in
@[simp]
private lemma evalPath_nil {M : Type} [AddCommGroup M] [Module K M]
    (P : V → Module.End K M) (E : ∀ u v : V, (u ⟶ v) → Module.End K M) (u : V) :
    evalPath P E (Quiver.Path.nil : Quiver.Path u u) = P u := rfl

omit [Fintype V] in
@[simp]
private lemma evalPath_cons {M : Type} [AddCommGroup M] [Module K M]
    (P : V → Module.End K M) (E : ∀ u v : V, (u ⟶ v) → Module.End K M)
    {a b c : V} (p : Quiver.Path a b) (f : b ⟶ c) :
    evalPath P E (p.cons f) = evalPath P E p ∘ₗ E b c f := rfl

omit [Fintype V] in
private lemma evalPath_src {M : Type} [AddCommGroup M] [Module K M]
    (P : V → Module.End K M) (E : ∀ u v : V, (u ⟶ v) → Module.End K M)
    (hP_idem : ∀ u, P u ∘ₗ P u = P u)
    {u v : V} (p : Quiver.Path u v) : P u ∘ₗ evalPath P E p = evalPath P E p := by
  induction p with
  | nil => exact hP_idem u
  | cons p f ih =>
    rw [evalPath_cons, ← LinearMap.comp_assoc, ih]

omit [Fintype V] in
private lemma evalPath_tgt {M : Type} [AddCommGroup M] [Module K M]
    (P : V → Module.End K M) (E : ∀ u v : V, (u ⟶ v) → Module.End K M)
    (hP_idem : ∀ u, P u ∘ₗ P u = P u)
    (hE_tgt : ∀ {u v : V} (f : u ⟶ v), E u v f ∘ₗ P v = E u v f)
    {u v : V} (p : Quiver.Path u v) : evalPath P E p ∘ₗ P v = evalPath P E p := by
  cases p with
  | nil => exact hP_idem _
  | cons p f =>
    rw [evalPath_cons, LinearMap.comp_assoc, hE_tgt f]

omit [Fintype V] in
private lemma evalPath_comp {M : Type} [AddCommGroup M] [Module K M]
    (P : V → Module.End K M) (E : ∀ u v : V, (u ⟶ v) → Module.End K M)
    (hP_idem : ∀ u, P u ∘ₗ P u = P u)
    (hE_tgt : ∀ {u v : V} (f : u ⟶ v), E u v f ∘ₗ P v = E u v f)
    {u v w : V} (p : Quiver.Path u v) (q : Quiver.Path v w) :
    evalPath P E (p.comp q) = evalPath P E p ∘ₗ evalPath P E q := by
  induction q with
  | nil => exact (evalPath_tgt P E hP_idem hE_tgt p).symm
  | cons q f ih =>
    change evalPath P E ((p.comp q).cons f) = _
    rw [evalPath_cons, evalPath_cons, ih, LinearMap.comp_assoc]

omit [Fintype V] in
private lemma evalPath_mul_ne {M : Type} [AddCommGroup M] [Module K M]
    (P : V → Module.End K M) (E : ∀ u v : V, (u ⟶ v) → Module.End K M)
    (hP_idem : ∀ u, P u ∘ₗ P u = P u)
    (hP_orth : ∀ u v, u ≠ v → P u ∘ₗ P v = 0)
    (hE_tgt : ∀ {u v : V} (f : u ⟶ v), E u v f ∘ₗ P v = E u v f)
    {a b c d : V} (p : Quiver.Path a b) (q : Quiver.Path c d) (hbc : b ≠ c) :
    evalPath P E p ∘ₗ evalPath P E q = 0 := by
  rw [← evalPath_tgt P E hP_idem hE_tgt p, ← evalPath_src P E hP_idem q]
  calc (evalPath P E p ∘ₗ P b) ∘ₗ (P c ∘ₗ evalPath P E q)
      = evalPath P E p ∘ₗ ((P b ∘ₗ P c) ∘ₗ evalPath P E q) := by
          simp only [LinearMap.comp_assoc]
    _ = 0 := by rw [hP_orth b c hbc]; simp

private noncomputable def evalLinear {M : Type} [AddCommGroup M] [Module K M]
    (P : V → Module.End K M) (E : ∀ u v : V, (u ⟶ v) → Module.End K M) :
    PathAlgebra K V →ₗ[K] Module.End K M where
  toFun f := Finsupp.linearCombination K (fun q : AllPath V => evalPath P E q.2.2) f.toFinsupp
  map_add' f g := by
    change Finsupp.linearCombination K _ (f.toFinsupp + g.toFinsupp) = _
    rw [map_add]
  map_smul' r f := by
    change Finsupp.linearCombination K _ (r • f.toFinsupp) = _
    rw [map_smul]; rfl

@[simp]
private lemma evalLinear_single {M : Type} [AddCommGroup M] [Module K M]
    (P : V → Module.End K M) (E : ∀ u v : V, (u ⟶ v) → Module.End K M)
    (q : AllPath V) (r : K) :
    evalLinear (K := K) P E (PathAlgebra.single q r) = r • evalPath P E q.2.2 := by
  dsimp [evalLinear, PathAlgebra.single]
  exact Finsupp.linearCombination_single _ _ _

private lemma pathAlgebra_one_eq_sum :
    (1 : PathAlgebra K V) = ∑ v : V, PathAlgebra.single ⟨v, v, Quiver.Path.nil⟩ (1 : K) := by
  apply pathAlg_ext
  intro q
  change PathAlgebra.oneFinsupp q =
    (∑ v : V, PathAlgebra.single (⟨v, v, Quiver.Path.nil⟩ : AllPath V) (1 : K) : PathAlgebra K V).toFinsupp q
  unfold PathAlgebra.oneFinsupp
  have hsum : ∀ (s : Finset V),
      (∑ v ∈ s, (PathAlgebra.single (⟨v, v, Quiver.Path.nil⟩ : AllPath V) (1 : K))).toFinsupp =
        ∑ v ∈ s, Finsupp.single (⟨v, v, Quiver.Path.nil⟩ : AllPath V) (1 : K) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp; rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg (Finsupp.single ⟨a, a, Quiver.Path.nil⟩ (1 : K) + ·) ih
  rw [hsum]

private noncomputable def evalAlgHom {M : Type} [AddCommGroup M] [Module K M]
    (P : V → Module.End K M) (E : ∀ u v : V, (u ⟶ v) → Module.End K M)
    (hP_idem : ∀ u, P u ∘ₗ P u = P u)
    (hP_orth : ∀ u v, u ≠ v → P u ∘ₗ P v = 0)
    (hP_sum : ∑ u : V, P u = 1)
    (hE_tgt : ∀ {u v : V} (f : u ⟶ v), E u v f ∘ₗ P v = E u v f) :
    PathAlgebra K V →ₐ[K] Module.End K M where
  toFun := evalLinear P E
  map_zero' := (evalLinear P E).map_zero
  map_add' := (evalLinear P E).map_add
  map_one' := by
    change evalLinear P E 1 = 1
    rw [pathAlgebra_one_eq_sum, map_sum]
    simp only [evalLinear_single, one_smul, evalPath_nil]
    exact hP_sum
  map_mul' f g := by
    have hmul_single : ∀ (p q : AllPath V) (r s : K),
        evalLinear P E (PathAlgebra.single p r * PathAlgebra.single q s) =
          evalLinear P E (PathAlgebra.single p r) * evalLinear P E (PathAlgebra.single q s) := by
      intro ⟨a, b, γ⟩ ⟨c, d, δ⟩ r s
      rw [mul_single_single]
      split_ifs with hbc
      · subst hbc
        rw [evalLinear_single, evalLinear_single, evalLinear_single]
        dsimp
        rw [evalPath_comp P E hP_idem hE_tgt γ δ]
        change (r * s) • (evalPath P E γ ∘ₗ evalPath P E δ) =
          (r • evalPath P E γ) ∘ₗ (s • evalPath P E δ)
        rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
      · rw [map_zero, evalLinear_single, evalLinear_single]
        change 0 = (r • evalPath P E γ) ∘ₗ (s • evalPath P E δ)
        rw [LinearMap.smul_comp, LinearMap.comp_smul,
          evalPath_mul_ne P E hP_idem hP_orth hE_tgt γ δ hbc, smul_zero, smul_zero]
    conv_lhs => rw [finsupp_sum_single_eq f, finsupp_sum_single_eq g, Finset.sum_mul]
    simp_rw [Finset.mul_sum, map_sum]
    conv_rhs => rw [finsupp_sum_single_eq f, finsupp_sum_single_eq g, map_sum, Finset.sum_mul]
    simp_rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => hmul_single p q _ _
  commutes' r := by
    change evalLinear P E (r • (1 : PathAlgebra K V)) = algebraMap K (Module.End K M) r
    rw [map_smul, show evalLinear P E 1 = 1 by
      rw [pathAlgebra_one_eq_sum, map_sum]
      simp only [evalLinear_single, one_smul, evalPath_nil]
      exact hP_sum]
    ext x
    change (r • (1 : Module.End K M)) x = (algebraMap K (Module.End K M) r) x
    rw [LinearMap.smul_apply, Module.End.one_apply, Module.algebraMap_end_apply]

private lemma ringCon_mk'_mem_ideal_eq_zero {R : Type} [NonAssocRing R] (I : TwoSidedIdeal R)
    {M : Type} [NonAssocRing M] (φ : R →+* M) (hI : ∀ x ∈ I, φ x = 0)
    {a b : R} (hab : I.ringCon a b) : φ a = φ b := by
  have hmem : a - b ∈ I := (TwoSidedIdeal.rel_iff I a b).mp hab
  have hz : φ (a - b) = 0 := hI _ hmem
  rw [map_sub, sub_eq_zero] at hz
  exact hz

private def ringHomKerIdeal {R M : Type} [NonAssocRing R] [NonAssocRing M] (φ : R →+* M) :
    TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {x : R | φ x = 0} φ.map_zero
    (fun {x y} hx hy => by dsimp at hx hy ⊢; rw [map_add, hx, hy, add_zero])
    (fun {x} hx => by dsimp at hx ⊢; rw [map_neg, hx, neg_zero])
    (fun {x y} hy => by dsimp at hy ⊢; rw [map_mul, hy, mul_zero])
    (fun {x y} hx => by dsimp at hx ⊢; rw [map_mul, hx, zero_mul])

private lemma mem_ringHomKerIdeal {R M : Type} [NonAssocRing R] [NonAssocRing M]
    (φ : R →+* M) {x : R} : x ∈ ringHomKerIdeal φ → φ x = 0 := by
  intro hx
  change φ (x - 0) = 0 at hx
  simpa using hx

private noncomputable def evalQuotRingHom {M : Type} [AddCommGroup M] [Module K M]
    (P : V → Module.End K M) (E : ∀ u v : V, (u ⟶ v) → Module.End K M)
    (hP_idem : ∀ u, P u ∘ₗ P u = P u)
    (hP_orth : ∀ u v, u ≠ v → P u ∘ₗ P v = 0)
    (hP_sum : ∑ u : V, P u = 1)
    (hE_tgt : ∀ {u v : V} (f : u ⟶ v), E u v f ∘ₗ P v = E u v f)
    (S : Set (PathAlgebra K V))
    (hS : ∀ s ∈ S, evalLinear P E s = 0) :
    (TwoSidedIdeal.span S).ringCon.Quotient →+* Module.End K M :=
  let φ := (evalAlgHom P E hP_idem hP_orth hP_sum hE_tgt).toRingHom
  (TwoSidedIdeal.span S).ringCon.lift φ fun {a b} hab =>
    ringCon_mk'_mem_ideal_eq_zero _ φ
      (fun x hx => mem_ringHomKerIdeal φ (TwoSidedIdeal.span_le.mpr (fun s hs => by
        change φ (s - 0) = 0
        rw [sub_zero]
        exact hS s hs) hx))
      hab

end GenericEval

abbrev A1 (K : Type) [Field K] : Type := (I1 K).ringCon.Quotient
abbrev A2 (K : Type) [Field K] : Type := (I2 K).ringCon.Quotient

/-- Carrier type for explicit representations of `Q₁` and `Q₂`, avoiding `Prod.module` conflicts. -/
private structure TriRep (M₀ M₁ M₂ : Type) : Type where
  x0 : M₀
  x1 : M₁
  x2 : M₂

private lemma TriRep.ext {M₀ M₁ M₂ : Type} {a b : TriRep M₀ M₁ M₂}
    (h0 : a.x0 = b.x0) (h1 : a.x1 = b.x1) (h2 : a.x2 = b.x2) : a = b := by
  cases a; cases b; cases h0; cases h1; cases h2; rfl

section TriRepAdd

variable {M₀ M₁ M₂ : Type} [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup M₂]

private instance : Zero (TriRep M₀ M₁ M₂) := ⟨⟨0, 0, 0⟩⟩
private instance : Add (TriRep M₀ M₁ M₂) := ⟨fun u v => ⟨u.x0 + v.x0, u.x1 + v.x1, u.x2 + v.x2⟩⟩
private instance : Neg (TriRep M₀ M₁ M₂) := ⟨fun u => ⟨-u.x0, -u.x1, -u.x2⟩⟩
private instance : Sub (TriRep M₀ M₁ M₂) := ⟨fun u v => ⟨u.x0 - v.x0, u.x1 - v.x1, u.x2 - v.x2⟩⟩
private instance : SMul ℕ (TriRep M₀ M₁ M₂) := ⟨fun n u => ⟨n • u.x0, n • u.x1, n • u.x2⟩⟩
private instance : SMul ℤ (TriRep M₀ M₁ M₂) := ⟨fun n u => ⟨n • u.x0, n • u.x1, n • u.x2⟩⟩

@[simp] private lemma tri_zero_x0 : (0 : TriRep M₀ M₁ M₂).x0 = 0 := rfl
@[simp] private lemma tri_zero_x1 : (0 : TriRep M₀ M₁ M₂).x1 = 0 := rfl
@[simp] private lemma tri_zero_x2 : (0 : TriRep M₀ M₁ M₂).x2 = 0 := rfl
@[simp] private lemma tri_add_x0 (u v : TriRep M₀ M₁ M₂) : (u + v).x0 = u.x0 + v.x0 := rfl
@[simp] private lemma tri_add_x1 (u v : TriRep M₀ M₁ M₂) : (u + v).x1 = u.x1 + v.x1 := rfl
@[simp] private lemma tri_add_x2 (u v : TriRep M₀ M₁ M₂) : (u + v).x2 = u.x2 + v.x2 := rfl

private instance : AddCommGroup (TriRep M₀ M₁ M₂) :=
  Function.Injective.addCommGroup (fun u : TriRep M₀ M₁ M₂ => (u.x0, u.x1, u.x2))
    (fun {a b} h => by cases a; cases b; cases h; rfl)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

end TriRepAdd

section A12Elts

variable (K : Type) [Field K]

private noncomputable abbrev U1 : ModuleCat.{0} (A1 K) ⥤ ModuleCat.{0} K :=
  ModuleCat.restrictScalars (algebraMap K (A1 K))

private noncomputable abbrev U2 : ModuleCat.{0} (A2 K) ⥤ ModuleCat.{0} K :=
  ModuleCat.restrictScalars (algebraMap K (A2 K))

private noncomputable def e1 (v : Q1V) : A1 K :=
  (I1 K).ringCon.mk' (PathAlgebra.single ⟨v, v, Quiver.Path.nil⟩ 1)

private noncomputable def a1Elt : A1 K :=
  (I1 K).ringCon.mk' (PathAlgebra.single ⟨⟨1⟩, ⟨0⟩, Quiver.Path.cons .nil Q1Hom.a⟩ 1)

private noncomputable def b1Elt : A1 K :=
  (I1 K).ringCon.mk' (PathAlgebra.single ⟨⟨2⟩, ⟨1⟩, Quiver.Path.cons .nil Q1Hom.b⟩ 1)

private noncomputable def c1Elt : A1 K :=
  (I1 K).ringCon.mk' (PathAlgebra.single ⟨⟨2⟩, ⟨0⟩, Quiver.Path.cons .nil Q1Hom.c⟩ 1)

private noncomputable def e2 (v : Q2V) : A2 K :=
  (I2 K).ringCon.mk' (PathAlgebra.single ⟨v, v, Quiver.Path.nil⟩ 1)

private noncomputable def α2Elt : A2 K :=
  (I2 K).ringCon.mk' (PathAlgebra.single ⟨⟨0⟩, ⟨2⟩, Quiver.Path.cons .nil Q2Hom.alpha⟩ 1)

private noncomputable def β2Elt : A2 K :=
  (I2 K).ringCon.mk' (PathAlgebra.single ⟨⟨2⟩, ⟨0⟩, Quiver.Path.cons .nil Q2Hom.beta⟩ 1)

private noncomputable def γ2Elt : A2 K :=
  (I2 K).ringCon.mk' (PathAlgebra.single ⟨⟨1⟩, ⟨2⟩, Quiver.Path.cons .nil Q2Hom.gamma⟩ 1)

private lemma e_smul_k_comm {R : Type} [Ring R] [Algebra K R] {X : Type} [AddCommGroup X] [Module R X]
    (r : R) (k : K) (x : X) :
    r • ((algebraMap K R k) • x) = (algebraMap K R k) • (r • x) := by
  rw [smul_smul, ← Algebra.commutes, mul_smul]

private noncomputable def modAct {R : Type} [Ring R] [Algebra K R]
    (X : ModuleCat.{0} R) (r : R) :
    (ModuleCat.restrictScalars (algebraMap K R)).obj X ⟶
      (ModuleCat.restrictScalars (algebraMap K R)).obj X :=
  ModuleCat.ofHom (X := (ModuleCat.restrictScalars (algebraMap K R)).obj X)
    (Y := (ModuleCat.restrictScalars (algebraMap K R)).obj X)
    { toFun := fun (x : X) => r • x
      map_add' := fun x y => smul_add r x y
      map_smul' := fun k x => e_smul_k_comm K r k x }

@[simp]
private lemma modAct_apply {R : Type} [Ring R] [Algebra K R]
    (X : ModuleCat.{0} R) (r : R) (x : (ModuleCat.restrictScalars (algebraMap K R)).obj X) :
    modAct K X r x = r • (x : X) := rfl

@[simp]
private lemma modAct_hom_apply {R : Type} [Ring R] [Algebra K R]
    (X : ModuleCat.{0} R) (r : R) (x : (ModuleCat.restrictScalars (algebraMap K R)).obj X) :
    (modAct K X r).hom x = r • (x : X) := rfl

private lemma modAct_mul {R : Type} [Ring R] [Algebra K R]
    (X : ModuleCat.{0} R) (r s : R) (x : (ModuleCat.restrictScalars (algebraMap K R)).obj X) :
    modAct K X r (modAct K X s x) = modAct K X (r * s) x := by
  change r • (s • (x : X)) = (r * s) • (x : X)
  rw [mul_smul]

private lemma modAct_zero {R : Type} [Ring R] [Algebra K R]
    (X : ModuleCat.{0} R) (x : (ModuleCat.restrictScalars (algebraMap K R)).obj X) :
    modAct K X 0 x = 0 := by
  change (0 : R) • (x : X) = 0
  rw [zero_smul]

private lemma modAct_map {R : Type} [Ring R] [Algebra K R]
    {X Y : ModuleCat.{0} R} (f : X ⟶ Y) (r : R)
    (x : (ModuleCat.restrictScalars (algebraMap K R)).obj X) :
    (ModuleCat.restrictScalars (algebraMap K R)).map f (modAct K X r x) =
      modAct K Y r ((ModuleCat.restrictScalars (algebraMap K R)).map f x) := by
  change f (r • (x : X)) = r • f (x : X)
  exact f.hom.map_smul r (x : X)

end A12Elts

namespace TriRepK

scoped instance (K : Type) {M₀ M₁ M₂ : Type}
    [SMul K M₀] [SMul K M₁] [SMul K M₂] : SMul K (TriRep M₀ M₁ M₂) :=
  ⟨fun r u => ⟨r • u.x0, r • u.x1, r • u.x2⟩⟩

@[simp] private lemma smul_x0 {K : Type} {M₀ M₁ M₂ : Type} [SMul K M₀] [SMul K M₁] [SMul K M₂]
    (r : K) (u : TriRep M₀ M₁ M₂) : (r • u).x0 = r • u.x0 := rfl
@[simp] private lemma smul_x1 {K : Type} {M₀ M₁ M₂ : Type} [SMul K M₀] [SMul K M₁] [SMul K M₂]
    (r : K) (u : TriRep M₀ M₁ M₂) : (r • u).x1 = r • u.x1 := rfl
@[simp] private lemma smul_x2 {K : Type} {M₀ M₁ M₂ : Type} [SMul K M₀] [SMul K M₁] [SMul K M₂]
    (r : K) (u : TriRep M₀ M₁ M₂) : (r • u).x2 = r • u.x2 := rfl

scoped instance (K : Type) [Field K] {M₀ M₁ M₂ : Type}
    [AddCommGroup M₀] [Module K M₀] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂] :
    Module K (TriRep M₀ M₁ M₂) :=
  Function.Injective.module K
    { toFun := fun u : TriRep M₀ M₁ M₂ => (u.x0, u.x1, u.x2)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (fun {a b} h => by cases a; cases b; cases h; rfl)
    (fun _ _ => rfl)

end TriRepK

section A12Mods

open scoped TriRepK

private noncomputable def mkA1RingHom (K : Type) [Field K] {M₀ M₁ M₂ : Type}
    [AddCommGroup M₀] [Module K M₀] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (a : M₀ →ₗ[K] M₁) (b : M₁ →ₗ[K] M₂) (c : M₀ →ₗ[K] M₂) (hba : b.comp a = 0) :
    A1 K →+* AddMonoid.End (TriRep M₀ M₁ M₂) :=
  let P : Q1V → Module.End K (TriRep M₀ M₁ M₂) := fun v =>
    match v with
    | ⟨0⟩ =>
      { toFun := fun u => ⟨u.x0, 0, 0⟩
        map_add' := fun x y => TriRep.ext (by simp) (by simp) (by simp)
        map_smul' := fun r x => TriRep.ext rfl (smul_zero r).symm (smul_zero r).symm }
    | ⟨1⟩ =>
      { toFun := fun u => ⟨0, u.x1, 0⟩
        map_add' := fun x y => TriRep.ext (by simp) (by simp) (by simp)
        map_smul' := fun r x => TriRep.ext (smul_zero r).symm rfl (smul_zero r).symm }
    | ⟨2⟩ =>
      { toFun := fun u => ⟨0, 0, u.x2⟩
        map_add' := fun x y => TriRep.ext (by simp) (by simp) (by simp)
        map_smul' := fun r x => TriRep.ext (smul_zero r).symm (smul_zero r).symm rfl }
  let E : ∀ u v : Q1V, (u ⟶ v) → Module.End K (TriRep M₀ M₁ M₂) := fun u v f =>
    match u, v, f with
    | ⟨1⟩, ⟨0⟩, .a =>
      { toFun := fun m => ⟨0, a m.x0, 0⟩
        map_add' := fun x y => TriRep.ext (by simp) (by simp) (by simp)
        map_smul' := fun r x => TriRep.ext (smul_zero r).symm (map_smul a r x.x0) (smul_zero r).symm }
    | ⟨2⟩, ⟨1⟩, .b =>
      { toFun := fun m => ⟨0, 0, b m.x1⟩
        map_add' := fun x y => TriRep.ext (by simp) (by simp) (by simp)
        map_smul' := fun r x => TriRep.ext (smul_zero r).symm (smul_zero r).symm (map_smul b r x.x1) }
    | ⟨2⟩, ⟨0⟩, .c =>
      { toFun := fun m => ⟨0, 0, c m.x0⟩
        map_add' := fun x y => TriRep.ext (by simp) (by simp) (by simp)
        map_smul' := fun r x => TriRep.ext (smul_zero r).symm (smul_zero r).symm (map_smul c r x.x0) }
  let φ : A1 K →+* Module.End K (TriRep M₀ M₁ M₂) :=
    evalQuotRingHom P E
      (fun ⟨u⟩ => by fin_cases u <;> ext m <;> rfl)
      (fun ⟨u⟩ ⟨v⟩ huv => by
        fin_cases u <;> fin_cases v <;>
        first | exact absurd rfl huv | ext m <;> rfl)
      (by
        have hu : (Finset.univ : Finset Q1V) = {⟨0⟩, ⟨1⟩, ⟨2⟩} := by
          ext ⟨v⟩; fin_cases v <;> simp
        rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        refine LinearMap.ext fun m => TriRep.ext ?_ ?_ ?_
        · change m.x0 + (0 + 0) = m.x0; simp
        · change 0 + (m.x1 + 0) = m.x1; simp
        · change 0 + (0 + m.x2) = m.x2; simp)
      (fun {u v} f => by change Q1Hom u v at f; cases f <;> ext m <;> rfl)
      {baElement K}
      (fun s hs => by
        rcases Set.mem_singleton_iff.mp hs with rfl
        dsimp [baElement]
        rw [evalLinear_single, one_smul]
        refine LinearMap.ext fun m => TriRep.ext ?_ ?_ ?_
        · rfl
        · rfl
        · change b (a m.x0) = 0
          exact LinearMap.congr_fun hba m.x0)
  { toFun := fun r => (φ r).toAddMonoidHom
    map_one' := AddMonoidHom.ext fun m => congrArg (fun f : Module.End K (TriRep M₀ M₁ M₂) => f m) φ.map_one
    map_mul' := fun r s => AddMonoidHom.ext fun m => congrArg (fun f : Module.End K (TriRep M₀ M₁ M₂) => f m) (φ.map_mul r s)
    map_zero' := AddMonoidHom.ext fun m => congrArg (fun f : Module.End K (TriRep M₀ M₁ M₂) => f m) φ.map_zero
    map_add' := fun r s => AddMonoidHom.ext fun m => congrArg (fun f : Module.End K (TriRep M₀ M₁ M₂) => f m) (φ.map_add r s) }

private noncomputable def mkA1Mod (K : Type) [Field K] {M₀ M₁ M₂ : Type}
    [AddCommGroup M₀] [Module K M₀] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (a : M₀ →ₗ[K] M₁) (b : M₁ →ₗ[K] M₂) (c : M₀ →ₗ[K] M₂) (hba : b.comp a = 0) :
    ModuleCat.{0} (A1 K) :=
  letI : Module (A1 K) (TriRep M₀ M₁ M₂) := Module.compHom _ (mkA1RingHom K a b c hba)
  ModuleCat.of (A1 K) (TriRep M₀ M₁ M₂)

private noncomputable def mkA2RingHom (K : Type) [Field K] {M₀ M₁ M₂ : Type}
    [AddCommGroup M₀] [Module K M₀] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (α : M₂ →ₗ[K] M₀) (β : M₀ →ₗ[K] M₂) (γ : M₂ →ₗ[K] M₁) (hαβ : α.comp β = 0) :
    A2 K →+* AddMonoid.End (TriRep M₀ M₁ M₂) :=
  let P : Q2V → Module.End K (TriRep M₀ M₁ M₂) := fun v =>
    match v with
    | ⟨0⟩ =>
      { toFun := fun u => ⟨u.x0, 0, 0⟩
        map_add' := fun x y => TriRep.ext (by simp) (by simp) (by simp)
        map_smul' := fun r x => TriRep.ext rfl (smul_zero r).symm (smul_zero r).symm }
    | ⟨1⟩ =>
      { toFun := fun u => ⟨0, u.x1, 0⟩
        map_add' := fun x y => TriRep.ext (by simp) (by simp) (by simp)
        map_smul' := fun r x => TriRep.ext (smul_zero r).symm rfl (smul_zero r).symm }
    | ⟨2⟩ =>
      { toFun := fun u => ⟨0, 0, u.x2⟩
        map_add' := fun x y => TriRep.ext (by simp) (by simp) (by simp)
        map_smul' := fun r x => TriRep.ext (smul_zero r).symm (smul_zero r).symm rfl }
  let E : ∀ u v : Q2V, (u ⟶ v) → Module.End K (TriRep M₀ M₁ M₂) := fun u v f =>
    match u, v, f with
    | ⟨0⟩, ⟨2⟩, .alpha =>
      { toFun := fun m => ⟨α m.x2, 0, 0⟩
        map_add' := fun x y => TriRep.ext (by simp) (by simp) (by simp)
        map_smul' := fun r x => TriRep.ext (map_smul α r x.x2) (smul_zero r).symm (smul_zero r).symm }
    | ⟨2⟩, ⟨0⟩, .beta =>
      { toFun := fun m => ⟨0, 0, β m.x0⟩
        map_add' := fun x y => TriRep.ext (by simp) (by simp) (by simp)
        map_smul' := fun r x => TriRep.ext (smul_zero r).symm (smul_zero r).symm (map_smul β r x.x0) }
    | ⟨1⟩, ⟨2⟩, .gamma =>
      { toFun := fun m => ⟨0, γ m.x2, 0⟩
        map_add' := fun x y => TriRep.ext (by simp) (by simp) (by simp)
        map_smul' := fun r x => TriRep.ext (smul_zero r).symm (map_smul γ r x.x2) (smul_zero r).symm }
  let φ : A2 K →+* Module.End K (TriRep M₀ M₁ M₂) :=
    evalQuotRingHom P E
      (fun ⟨u⟩ => by fin_cases u <;> ext m <;> rfl)
      (fun ⟨u⟩ ⟨v⟩ huv => by
        fin_cases u <;> fin_cases v <;>
        first | exact absurd rfl huv | ext m <;> rfl)
      (by
        have hu : (Finset.univ : Finset Q2V) = {⟨0⟩, ⟨1⟩, ⟨2⟩} := by
          ext ⟨v⟩; fin_cases v <;> simp
        rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        refine LinearMap.ext fun m => TriRep.ext ?_ ?_ ?_
        · change m.x0 + (0 + 0) = m.x0; simp
        · change 0 + (m.x1 + 0) = m.x1; simp
        · change 0 + (0 + m.x2) = m.x2; simp)
      (fun {u v} f => by change Q2Hom u v at f; cases f <;> ext m <;> rfl)
      {alphaBetaElement K}
      (fun s hs => by
        rcases Set.mem_singleton_iff.mp hs with rfl
        dsimp [alphaBetaElement, alphaBetaPath]
        rw [evalLinear_single, one_smul]
        refine LinearMap.ext fun m => TriRep.ext ?_ ?_ ?_
        · change α (β m.x0) = 0
          exact LinearMap.congr_fun hαβ m.x0
        · rfl
        · rfl)
  { toFun := fun r => (φ r).toAddMonoidHom
    map_one' := AddMonoidHom.ext fun m => congrArg (fun f : Module.End K (TriRep M₀ M₁ M₂) => f m) φ.map_one
    map_mul' := fun r s => AddMonoidHom.ext fun m => congrArg (fun f : Module.End K (TriRep M₀ M₁ M₂) => f m) (φ.map_mul r s)
    map_zero' := AddMonoidHom.ext fun m => congrArg (fun f : Module.End K (TriRep M₀ M₁ M₂) => f m) φ.map_zero
    map_add' := fun r s => AddMonoidHom.ext fun m => congrArg (fun f : Module.End K (TriRep M₀ M₁ M₂) => f m) (φ.map_add r s) }

private noncomputable def mkA2Mod (K : Type) [Field K] {M₀ M₁ M₂ : Type}
    [AddCommGroup M₀] [Module K M₀] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (α : M₂ →ₗ[K] M₀) (β : M₀ →ₗ[K] M₂) (γ : M₂ →ₗ[K] M₁) (hαβ : α.comp β = 0) :
    ModuleCat.{0} (A2 K) :=
  letI : Module (A2 K) (TriRep M₀ M₁ M₂) := Module.compHom _ (mkA2RingHom K α β γ hαβ)
  ModuleCat.of (A2 K) (TriRep M₀ M₁ M₂)

private lemma mkA1Mod_smul_k (K : Type) [Field K] {M₀ M₁ M₂ : Type}
    [AddCommGroup M₀] [Module K M₀] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (a : M₀ →ₗ[K] M₁) (b : M₁ →ₗ[K] M₂) (c : M₀ →ₗ[K] M₂) (hba : b.comp a = 0)
    (k : K) (m : TriRep M₀ M₁ M₂) :
    modAct K (mkA1Mod K a b c hba) (algebraMap K (A1 K) k) m =
      (⟨k • m.x0, k • m.x1, k • m.x2⟩ : TriRep M₀ M₁ M₂) := by
  change (mkA1RingHom K a b c hba ((I1 K).ringCon.mk' (k • 1))) m = _
  change (evalLinear _ _ (k • (1 : PathAlgebra K Q1V))) m = _
  have hks : k • (1 : PathAlgebra K Q1V) =
      ∑ v : Q1V, PathAlgebra.single ⟨v, v, Quiver.Path.nil⟩ k := by
    rw [pathAlgebra_one_eq_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← single_smul, mul_one]
  rw [hks, map_sum]
  simp only [evalLinear_single, evalPath_nil]
  have hu : (Finset.univ : Finset Q1V) = {⟨0⟩, ⟨1⟩, ⟨2⟩} := by
    ext ⟨v⟩; fin_cases v <;> simp
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [LinearMap.add_apply, LinearMap.smul_apply]
  refine TriRep.ext ?_ ?_ ?_ <;> simp

private lemma mkA1Mod_e1 (K : Type) [Field K] {M₀ M₁ M₂ : Type}
    [AddCommGroup M₀] [Module K M₀] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (a : M₀ →ₗ[K] M₁) (b : M₁ →ₗ[K] M₂) (c : M₀ →ₗ[K] M₂) (hba : b.comp a = 0)
    (m : TriRep M₀ M₁ M₂) :
    modAct K (mkA1Mod K a b c hba) (e1 K ⟨0⟩) m = ⟨m.x0, 0, 0⟩ ∧
    modAct K (mkA1Mod K a b c hba) (e1 K ⟨1⟩) m = ⟨0, m.x1, 0⟩ ∧
    modAct K (mkA1Mod K a b c hba) (e1 K ⟨2⟩) m = ⟨0, 0, m.x2⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · change (evalLinear _ _ _) m = _
    rw [evalLinear_single, one_smul, evalPath_nil]
    rfl

private lemma mkA1Mod_arrows (K : Type) [Field K] {M₀ M₁ M₂ : Type}
    [AddCommGroup M₀] [Module K M₀] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (a : M₀ →ₗ[K] M₁) (b : M₁ →ₗ[K] M₂) (c : M₀ →ₗ[K] M₂) (hba : b.comp a = 0)
    (m : TriRep M₀ M₁ M₂) :
    modAct K (mkA1Mod K a b c hba) (a1Elt K) m = ⟨0, a m.x0, 0⟩ ∧
    modAct K (mkA1Mod K a b c hba) (b1Elt K) m = ⟨0, 0, b m.x1⟩ ∧
    modAct K (mkA1Mod K a b c hba) (c1Elt K) m = ⟨0, 0, c m.x0⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · change (evalLinear _ _ _) m = _
    rw [evalLinear_single, one_smul, evalPath_cons, evalPath_nil]
    rfl

private lemma mkA2Mod_smul_k (K : Type) [Field K] {M₀ M₁ M₂ : Type}
    [AddCommGroup M₀] [Module K M₀] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (α : M₂ →ₗ[K] M₀) (β : M₀ →ₗ[K] M₂) (γ : M₂ →ₗ[K] M₁) (hαβ : α.comp β = 0)
    (k : K) (m : TriRep M₀ M₁ M₂) :
    modAct K (mkA2Mod K α β γ hαβ) (algebraMap K (A2 K) k) m =
      (⟨k • m.x0, k • m.x1, k • m.x2⟩ : TriRep M₀ M₁ M₂) := by
  change (mkA2RingHom K α β γ hαβ ((I2 K).ringCon.mk' (k • 1))) m = _
  change (evalLinear _ _ (k • (1 : PathAlgebra K Q2V))) m = _
  have hks : k • (1 : PathAlgebra K Q2V) =
      ∑ v : Q2V, PathAlgebra.single ⟨v, v, Quiver.Path.nil⟩ k := by
    rw [pathAlgebra_one_eq_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← single_smul, mul_one]
  rw [hks, map_sum]
  simp only [evalLinear_single, evalPath_nil]
  have hu : (Finset.univ : Finset Q2V) = {⟨0⟩, ⟨1⟩, ⟨2⟩} := by
    ext ⟨v⟩; fin_cases v <;> simp
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [LinearMap.add_apply, LinearMap.smul_apply]
  refine TriRep.ext ?_ ?_ ?_ <;> simp

private lemma mkA2Mod_e2 (K : Type) [Field K] {M₀ M₁ M₂ : Type}
    [AddCommGroup M₀] [Module K M₀] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (α : M₂ →ₗ[K] M₀) (β : M₀ →ₗ[K] M₂) (γ : M₂ →ₗ[K] M₁) (hαβ : α.comp β = 0)
    (m : TriRep M₀ M₁ M₂) :
    modAct K (mkA2Mod K α β γ hαβ) (e2 K ⟨0⟩) m = ⟨m.x0, 0, 0⟩ ∧
    modAct K (mkA2Mod K α β γ hαβ) (e2 K ⟨1⟩) m = ⟨0, m.x1, 0⟩ ∧
    modAct K (mkA2Mod K α β γ hαβ) (e2 K ⟨2⟩) m = ⟨0, 0, m.x2⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · change (evalLinear _ _ _) m = _
    rw [evalLinear_single, one_smul, evalPath_nil]
    rfl

private lemma mkA2Mod_arrows (K : Type) [Field K] {M₀ M₁ M₂ : Type}
    [AddCommGroup M₀] [Module K M₀] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (α : M₂ →ₗ[K] M₀) (β : M₀ →ₗ[K] M₂) (γ : M₂ →ₗ[K] M₁) (hαβ : α.comp β = 0)
    (m : TriRep M₀ M₁ M₂) :
    modAct K (mkA2Mod K α β γ hαβ) (α2Elt K) m = ⟨α m.x2, 0, 0⟩ ∧
    modAct K (mkA2Mod K α β γ hαβ) (β2Elt K) m = ⟨0, 0, β m.x0⟩ ∧
    modAct K (mkA2Mod K α β γ hαβ) (γ2Elt K) m = ⟨0, γ m.x2, 0⟩ := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · change (evalLinear _ _ _) m = _
    rw [evalLinear_single, one_smul, evalPath_cons, evalPath_nil]
    rfl

end A12Mods

section VertexPiecesAndLinearity

variable (K : Type) [Field K]

private lemma e1_idem (v : Q1V) : e1 K v * e1 K v = e1 K v := by
  change (I1 K).ringCon.mk' (_ * _) = (I1 K).ringCon.mk' _
  rw [mul_single_eq, mul_one]; rfl

private lemma e1_orth {u v : Q1V} (h : u ≠ v) : e1 K u * e1 K v = 0 := by
  change (I1 K).ringCon.mk' (_ * _) = (I1 K).ringCon.mk' 0
  rw [mul_single_ne _ _ _ _ h]

private lemma ringCon_mk'_zero {R : Type} [Ring R] (I : TwoSidedIdeal R) {x : R} (hx : x ∈ I) :
    I.ringCon.mk' x = 0 :=
  Quotient.sound (show I.ringCon x 0 from (TwoSidedIdeal.rel_iff I x 0).mpr (by simpa using hx))

private lemma e1_sum : e1 K ⟨0⟩ + e1 K ⟨1⟩ + e1 K ⟨2⟩ = 1 := by
  change (I1 K).ringCon.mk' _ = (I1 K).ringCon.mk' 1
  congr 1
  rw [pathAlgebra_one_eq_sum]
  symm
  have hu : (Finset.univ : Finset Q1V) = {⟨0⟩, ⟨1⟩, ⟨2⟩} := by
    ext ⟨v⟩; fin_cases v <;> simp
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [add_assoc]

private lemma e1_mul_a1 : e1 K ⟨1⟩ * a1Elt K = a1Elt K := by
  change (I1 K).ringCon.mk' (_ * _) = (I1 K).ringCon.mk' _
  rw [mul_single_eq, one_mul]; rfl

private lemma e1_mul_b1 : e1 K ⟨2⟩ * b1Elt K = b1Elt K := by
  change (I1 K).ringCon.mk' (_ * _) = (I1 K).ringCon.mk' _
  rw [mul_single_eq, one_mul]; rfl

private lemma e1_mul_c1 : e1 K ⟨2⟩ * c1Elt K = c1Elt K := by
  change (I1 K).ringCon.mk' (_ * _) = (I1 K).ringCon.mk' _
  rw [mul_single_eq, one_mul]; rfl

private lemma b1_mul_a1 : b1Elt K * a1Elt K = 0 := by
  change (I1 K).ringCon.mk' (_ * _) = 0
  rw [mul_single_eq, mul_one]
  exact ringCon_mk'_zero (I1 K) (TwoSidedIdeal.subset_span (Set.mem_singleton _))

private lemma e2_idem (v : Q2V) : e2 K v * e2 K v = e2 K v := by
  change (I2 K).ringCon.mk' (_ * _) = (I2 K).ringCon.mk' _
  rw [mul_single_eq, mul_one]; rfl

private lemma e2_orth {u v : Q2V} (h : u ≠ v) : e2 K u * e2 K v = 0 := by
  change (I2 K).ringCon.mk' (_ * _) = (I2 K).ringCon.mk' 0
  rw [mul_single_ne _ _ _ _ h]

private lemma e2_sum : e2 K ⟨0⟩ + e2 K ⟨1⟩ + e2 K ⟨2⟩ = 1 := by
  change (I2 K).ringCon.mk' _ = (I2 K).ringCon.mk' 1
  congr 1
  rw [pathAlgebra_one_eq_sum]
  symm
  have hu : (Finset.univ : Finset Q2V) = {⟨0⟩, ⟨1⟩, ⟨2⟩} := by
    ext ⟨v⟩; fin_cases v <;> simp
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [add_assoc]

private lemma e2_mul_α2 : e2 K ⟨0⟩ * α2Elt K = α2Elt K := by
  change (I2 K).ringCon.mk' (_ * _) = (I2 K).ringCon.mk' _
  rw [mul_single_eq, one_mul]; rfl

private lemma e2_mul_β2 : e2 K ⟨2⟩ * β2Elt K = β2Elt K := by
  change (I2 K).ringCon.mk' (_ * _) = (I2 K).ringCon.mk' _
  rw [mul_single_eq, one_mul]; rfl

private lemma e2_mul_γ2 : e2 K ⟨1⟩ * γ2Elt K = γ2Elt K := by
  change (I2 K).ringCon.mk' (_ * _) = (I2 K).ringCon.mk' _
  rw [mul_single_eq, one_mul]; rfl

private lemma α2_mul_β2 : α2Elt K * β2Elt K = 0 := by
  change (I2 K).ringCon.mk' (_ * _) = 0
  rw [mul_single_eq, mul_one]
  exact ringCon_mk'_zero (I2 K) (TwoSidedIdeal.subset_span (Set.mem_singleton _))

private lemma mod_linear_of_gens {V : Type} [Fintype V] [Quiver.{0} V]
    (I : TwoSidedIdeal (PathAlgebra K V))
    (M N : ModuleCat.{0} I.ringCon.Quotient)
    (g : M →+ N)
    (hg_k : ∀ (k : K) (m : M),
      g (algebraMap K I.ringCon.Quotient k • m) =
        algebraMap K I.ringCon.Quotient k • g m)
    (hV : ∀ (v : V) (m : M),
      g (I.ringCon.mk' (PathAlgebra.single ⟨v, v, Quiver.Path.nil⟩ 1) • m) =
        I.ringCon.mk' (PathAlgebra.single ⟨v, v, Quiver.Path.nil⟩ 1) • g m)
    (hE : ∀ {u v : V} (f : u ⟶ v) (m : M),
      g (I.ringCon.mk' (PathAlgebra.single ⟨u, v, Quiver.Path.cons .nil f⟩ 1) • m) =
        I.ringCon.mk' (PathAlgebra.single ⟨u, v, Quiver.Path.cons .nil f⟩ 1) • g m)
    (r : I.ringCon.Quotient) (m : M) :
    g (r • m) = r • g m := by
  obtain ⟨f, rfl⟩ := I.ringCon.mk'_surjective r
  have hpath : ∀ {u v : V} (p : Quiver.Path u v) (x : M),
      g (I.ringCon.mk' (PathAlgebra.single ⟨u, v, p⟩ 1) • x) =
        I.ringCon.mk' (PathAlgebra.single ⟨u, v, p⟩ 1) • g x := by
    intro u v p
    induction p with
    | nil => exact fun x => hV u x
    | cons p e ih =>
      intro x
      have hp' : (PathAlgebra.single ⟨u, _, p.cons e⟩ (1 : K) : PathAlgebra K V) =
          PathAlgebra.single ⟨u, _, p⟩ 1 * PathAlgebra.single ⟨_, _, Quiver.Path.cons .nil e⟩ 1 := by
        rw [mul_single_eq, one_mul]; rfl
      rw [hp']
      have hmul : I.ringCon.mk' (PathAlgebra.single ⟨u, _, p⟩ 1 *
            PathAlgebra.single ⟨_, _, Quiver.Path.cons .nil e⟩ 1) =
          I.ringCon.mk' (PathAlgebra.single ⟨u, _, p⟩ 1) *
            I.ringCon.mk' (PathAlgebra.single ⟨_, _, Quiver.Path.cons .nil e⟩ 1) := rfl
      rw [hmul, mul_smul, mul_smul, ih, hE e]
  conv_lhs => rw [finsupp_sum_single_eq f]
  conv_rhs => rw [finsupp_sum_single_eq f]
  have hmk_sum : ∀ (s : Finset (AllPath V)) (t : AllPath V → PathAlgebra K V),
      I.ringCon.mk' (∑ p ∈ s, t p) = ∑ p ∈ s, I.ringCon.mk' (t p) := fun s t =>
    map_sum I.ringCon.mk' t s
  rw [hmk_sum, Finset.sum_smul, Finset.sum_smul, map_sum]
  refine Finset.sum_congr rfl fun ⟨u, v, p⟩ _ => ?_
  have hs : (I.ringCon.mk' (PathAlgebra.single ⟨u, v, p⟩ (PathAlgebra.coeff f ⟨u, v, p⟩))) =
      algebraMap K I.ringCon.Quotient (PathAlgebra.coeff f ⟨u, v, p⟩) *
        I.ringCon.mk' (PathAlgebra.single ⟨u, v, p⟩ 1) := by
    change I.ringCon.mk' _ = I.ringCon.mk' (PathAlgebra.coeff f ⟨u, v, p⟩ • (1 : PathAlgebra K V)) * I.ringCon.mk' _
    change I.ringCon.mk' _ = I.ringCon.mk' (_ * _)
    congr 1
    rw [smul_mul_assoc, one_mul, ← single_smul, mul_one]
  rw [hs, mul_smul, mul_smul, hg_k, hpath p m]

private noncomputable def mkA1Hom {M₀ M₁ M₂ N₀ N₁ N₂ : Type}
    [AddCommGroup M₀] [Module K M₀] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    [AddCommGroup N₀] [Module K N₀] [AddCommGroup N₁] [Module K N₁] [AddCommGroup N₂] [Module K N₂]
    {a : M₀ →ₗ[K] M₁} {b : M₁ →ₗ[K] M₂} {c : M₀ →ₗ[K] M₂} {hba : b.comp a = 0}
    {a' : N₀ →ₗ[K] N₁} {b' : N₁ →ₗ[K] N₂} {c' : N₀ →ₗ[K] N₂} {hba' : b'.comp a' = 0}
    (f₀ : M₀ →ₗ[K] N₀) (f₁ : M₁ →ₗ[K] N₁) (f₂ : M₂ →ₗ[K] N₂)
    (ha : f₁.comp a = a'.comp f₀) (hb : f₂.comp b = b'.comp f₁) (hc : f₂.comp c = c'.comp f₀) :
    mkA1Mod K a b c hba ⟶ mkA1Mod K a' b' c' hba' :=
  let M := mkA1Mod K a b c hba
  let N := mkA1Mod K a' b' c' hba'
  letI : Module (A1 K) M := M.isModule
  letI : Module (A1 K) N := N.isModule
  let gFun : M → N := fun m => ⟨f₀ m.x0, f₁ m.x1, f₂ m.x2⟩
  let gAdd : M →+ N :=
    { toFun := gFun
      map_zero' := TriRep.ext f₀.map_zero f₁.map_zero f₂.map_zero
      map_add' := fun x y => TriRep.ext (f₀.map_add _ _) (f₁.map_add _ _) (f₂.map_add _ _) }
  ConcreteCategory.ofHom (C := ModuleCat (A1 K)) (X := M) (Y := N)
    { toFun := gAdd
      map_add' := gAdd.map_add
      map_smul' := fun r m => mod_linear_of_gens K (I1 K) M N gAdd
        (fun k x => by
          have hm := mkA1Mod_smul_k K a b c hba k x
          have hn := mkA1Mod_smul_k K a' b' c' hba' k (gFun x)
          change (algebraMap K (A1 K) k) • (x : M) = _ at hm
          change (algebraMap K (A1 K) k) • (gFun x : N) = _ at hn
          change gFun (algebraMap K (A1 K) k • x) = algebraMap K (A1 K) k • gFun x
          rw [hm, hn]
          exact TriRep.ext (f₀.map_smul _ _) (f₁.map_smul _ _) (f₂.map_smul _ _))
        (fun ⟨v⟩ x => by
          have hm := mkA1Mod_e1 K a b c hba x
          have hn := mkA1Mod_e1 K a' b' c' hba' (gFun x)
          change e1 K ⟨0⟩ • (x : M) = _ ∧ e1 K ⟨1⟩ • (x : M) = _ ∧ e1 K ⟨2⟩ • (x : M) = _ at hm
          change e1 K ⟨0⟩ • (gFun x : N) = _ ∧ e1 K ⟨1⟩ • (gFun x : N) = _ ∧ e1 K ⟨2⟩ • (gFun x : N) = _ at hn
          fin_cases v
          · change gFun (e1 K ⟨0⟩ • x) = e1 K ⟨0⟩ • gFun x
            rw [hm.1, hn.1]; exact TriRep.ext rfl f₁.map_zero f₂.map_zero
          · change gFun (e1 K ⟨1⟩ • x) = e1 K ⟨1⟩ • gFun x
            rw [hm.2.1, hn.2.1]; exact TriRep.ext f₀.map_zero rfl f₂.map_zero
          · change gFun (e1 K ⟨2⟩ • x) = e1 K ⟨2⟩ • gFun x
            rw [hm.2.2, hn.2.2]; exact TriRep.ext f₀.map_zero f₁.map_zero rfl)
        (fun {u v} f x => by
          have hm := mkA1Mod_arrows K a b c hba x
          have hn := mkA1Mod_arrows K a' b' c' hba' (gFun x)
          change a1Elt K • (x : M) = _ ∧ b1Elt K • (x : M) = _ ∧ c1Elt K • (x : M) = _ at hm
          change a1Elt K • (gFun x : N) = _ ∧ b1Elt K • (gFun x : N) = _ ∧ c1Elt K • (gFun x : N) = _ at hn
          change Q1Hom u v at f
          cases f
          · change gFun (a1Elt K • x) = a1Elt K • gFun x
            rw [hm.1, hn.1]; exact TriRep.ext f₀.map_zero (LinearMap.congr_fun ha _) f₂.map_zero
          · change gFun (b1Elt K • x) = b1Elt K • gFun x
            rw [hm.2.1, hn.2.1]; exact TriRep.ext f₀.map_zero f₁.map_zero (LinearMap.congr_fun hb _)
          · change gFun (c1Elt K • x) = c1Elt K • gFun x
            rw [hm.2.2, hn.2.2]; exact TriRep.ext f₀.map_zero f₁.map_zero (LinearMap.congr_fun hc _))
        r m }

private noncomputable def mkA2Hom {M₀ M₁ M₂ N₀ N₁ N₂ : Type}
    [AddCommGroup M₀] [Module K M₀] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    [AddCommGroup N₀] [Module K N₀] [AddCommGroup N₁] [Module K N₁] [AddCommGroup N₂] [Module K N₂]
    {α : M₂ →ₗ[K] M₀} {β : M₀ →ₗ[K] M₂} {γ : M₂ →ₗ[K] M₁} {hαβ : α.comp β = 0}
    {α' : N₂ →ₗ[K] N₀} {β' : N₀ →ₗ[K] N₂} {γ' : N₂ →ₗ[K] N₁} {hαβ' : α'.comp β' = 0}
    (g₀ : M₀ →ₗ[K] N₀) (g₁ : M₁ →ₗ[K] N₁) (g₂ : M₂ →ₗ[K] N₂)
    (hα : g₀.comp α = α'.comp g₂) (hβ : g₂.comp β = β'.comp g₀) (hγ : g₁.comp γ = γ'.comp g₂) :
    mkA2Mod K α β γ hαβ ⟶ mkA2Mod K α' β' γ' hαβ' :=
  let M := mkA2Mod K α β γ hαβ
  let N := mkA2Mod K α' β' γ' hαβ'
  letI : Module (A2 K) M := M.isModule
  letI : Module (A2 K) N := N.isModule
  let gFun : M → N := fun m => ⟨g₀ m.x0, g₁ m.x1, g₂ m.x2⟩
  let gAdd : M →+ N :=
    { toFun := gFun
      map_zero' := TriRep.ext g₀.map_zero g₁.map_zero g₂.map_zero
      map_add' := fun x y => TriRep.ext (g₀.map_add _ _) (g₁.map_add _ _) (g₂.map_add _ _) }
  ConcreteCategory.ofHom (C := ModuleCat (A2 K)) (X := M) (Y := N)
    { toFun := gAdd
      map_add' := gAdd.map_add
      map_smul' := fun r m => mod_linear_of_gens K (I2 K) M N gAdd
        (fun k x => by
          have hm := mkA2Mod_smul_k K α β γ hαβ k x
          have hn := mkA2Mod_smul_k K α' β' γ' hαβ' k (gFun x)
          change (algebraMap K (A2 K) k) • (x : M) = _ at hm
          change (algebraMap K (A2 K) k) • (gFun x : N) = _ at hn
          change gFun (algebraMap K (A2 K) k • x) = algebraMap K (A2 K) k • gFun x
          rw [hm, hn]
          exact TriRep.ext (g₀.map_smul _ _) (g₁.map_smul _ _) (g₂.map_smul _ _))
        (fun ⟨v⟩ x => by
          have hm := mkA2Mod_e2 K α β γ hαβ x
          have hn := mkA2Mod_e2 K α' β' γ' hαβ' (gFun x)
          change e2 K ⟨0⟩ • (x : M) = _ ∧ e2 K ⟨1⟩ • (x : M) = _ ∧ e2 K ⟨2⟩ • (x : M) = _ at hm
          change e2 K ⟨0⟩ • (gFun x : N) = _ ∧ e2 K ⟨1⟩ • (gFun x : N) = _ ∧ e2 K ⟨2⟩ • (gFun x : N) = _ at hn
          fin_cases v
          · change gFun (e2 K ⟨0⟩ • x) = e2 K ⟨0⟩ • gFun x
            rw [hm.1, hn.1]; exact TriRep.ext rfl g₁.map_zero g₂.map_zero
          · change gFun (e2 K ⟨1⟩ • x) = e2 K ⟨1⟩ • gFun x
            rw [hm.2.1, hn.2.1]; exact TriRep.ext g₀.map_zero rfl g₂.map_zero
          · change gFun (e2 K ⟨2⟩ • x) = e2 K ⟨2⟩ • gFun x
            rw [hm.2.2, hn.2.2]; exact TriRep.ext g₀.map_zero g₁.map_zero rfl)
        (fun {u v} f x => by
          have hm := mkA2Mod_arrows K α β γ hαβ x
          have hn := mkA2Mod_arrows K α' β' γ' hαβ' (gFun x)
          change α2Elt K • (x : M) = _ ∧ β2Elt K • (x : M) = _ ∧ γ2Elt K • (x : M) = _ at hm
          change α2Elt K • (gFun x : N) = _ ∧ β2Elt K • (gFun x : N) = _ ∧ γ2Elt K • (gFun x : N) = _ at hn
          change Q2Hom u v at f
          cases f
          · change gFun (α2Elt K • x) = α2Elt K • gFun x
            rw [hm.1, hn.1]; exact TriRep.ext (LinearMap.congr_fun hα _) g₁.map_zero g₂.map_zero
          · change gFun (β2Elt K • x) = β2Elt K • gFun x
            rw [hm.2.1, hn.2.1]; exact TriRep.ext g₀.map_zero g₁.map_zero (LinearMap.congr_fun hβ _)
          · change gFun (γ2Elt K • x) = γ2Elt K • gFun x
            rw [hm.2.2, hn.2.2]; exact TriRep.ext g₀.map_zero (LinearMap.congr_fun hγ _) g₂.map_zero)
        r m }

private noncomputable def piece1 (v : Q1V) : ModuleCat.{0} (A1 K) ⥤ ModuleCat.{0} K where
  obj X := ModuleCat.of K (LinearMap.range (modAct K X (e1 K v)).hom)
  map {X Y} f :=
    ConcreteCategory.ofHom (C := ModuleCat K)
      { toFun := fun x => ⟨(U1 K).map f x.1, by
          rcases x.2 with ⟨x', hx'⟩
          refine ⟨(U1 K).map f x', ?_⟩
          change modAct K Y (e1 K v) ((U1 K).map f x') = (U1 K).map f x.1
          change modAct K X (e1 K v) x' = x.1 at hx'
          rw [← modAct_map K f (e1 K v) x', hx']⟩
        map_add' := fun x y => Subtype.ext (((U1 K).map f).hom.map_add x.1 y.1)
        map_smul' := fun k x => Subtype.ext (((U1 K).map f).hom.map_smul k x.1) }
  map_id _ := rfl
  map_comp _ _ := rfl

private noncomputable def piece2 (v : Q2V) : ModuleCat.{0} (A2 K) ⥤ ModuleCat.{0} K where
  obj Y := ModuleCat.of K (LinearMap.range (modAct K Y (e2 K v)).hom)
  map {Y Z} g :=
    ConcreteCategory.ofHom (C := ModuleCat K)
      { toFun := fun y => ⟨(U2 K).map g y.1, by
          rcases y.2 with ⟨y', hy'⟩
          refine ⟨(U2 K).map g y', ?_⟩
          change modAct K Z (e2 K v) ((U2 K).map g y') = (U2 K).map g y.1
          change modAct K Y (e2 K v) y' = y.1 at hy'
          rw [← modAct_map K g (e2 K v) y', hy']⟩
        map_add' := fun x y => Subtype.ext (((U2 K).map g).hom.map_add x.1 y.1)
        map_smul' := fun k x => Subtype.ext (((U2 K).map g).hom.map_smul k x.1) }
  map_id _ := rfl
  map_comp _ _ := rfl

private noncomputable def incl1 (v : Q1V) : piece1 K v ⟶ U1 K where
  app _ := ConcreteCategory.ofHom (C := ModuleCat K)
    { toFun := fun x => x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ _ := rfl

private noncomputable def proj1 (v : Q1V) : U1 K ⟶ piece1 K v where
  app X := ConcreteCategory.ofHom (C := ModuleCat K)
    { toFun := fun x => ⟨modAct K X (e1 K v) x, x, rfl⟩
      map_add' := fun x y => Subtype.ext ((modAct K X (e1 K v)).hom.map_add x y)
      map_smul' := fun k x => Subtype.ext ((modAct K X (e1 K v)).hom.map_smul k x) }
  naturality _ _ f := by
    ext x
    apply Subtype.ext
    exact (modAct_map K f (e1 K v) x).symm

private lemma incl1_proj1 (v : Q1V) : incl1 K v ≫ proj1 K v = 𝟙 (piece1 K v) := by
  ext X ⟨x, hx⟩
  apply Subtype.ext
  obtain ⟨x', rfl⟩ := hx
  change modAct K X (e1 K v) (modAct K X (e1 K v) x') = modAct K X (e1 K v) x'
  rw [modAct_mul, e1_idem]

private noncomputable def incl2 (v : Q2V) : piece2 K v ⟶ U2 K where
  app _ := ConcreteCategory.ofHom (C := ModuleCat K)
    { toFun := fun y => y.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  naturality _ _ _ := rfl

private noncomputable def proj2 (v : Q2V) : U2 K ⟶ piece2 K v where
  app Y := ConcreteCategory.ofHom (C := ModuleCat K)
    { toFun := fun y => ⟨modAct K Y (e2 K v) y, y, rfl⟩
      map_add' := fun x y => Subtype.ext ((modAct K Y (e2 K v)).hom.map_add x y)
      map_smul' := fun k y => Subtype.ext ((modAct K Y (e2 K v)).hom.map_smul k y) }
  naturality _ _ g := by
    ext y
    apply Subtype.ext
    exact (modAct_map K g (e2 K v) y).symm

private lemma incl2_proj2 (v : Q2V) : incl2 K v ≫ proj2 K v = 𝟙 (piece2 K v) := by
  ext Y ⟨y, hy⟩
  apply Subtype.ext
  obtain ⟨y', rfl⟩ := hy
  change modAct K Y (e2 K v) (modAct K Y (e2 K v) y') = modAct K Y (e2 K v) y'
  rw [modAct_mul, e2_idem]

private noncomputable def a1Nat : piece1 K ⟨0⟩ ⟶ piece1 K ⟨1⟩ where
  app X := ConcreteCategory.ofHom (C := ModuleCat K)
    { toFun := fun x =>
        ⟨modAct K X (a1Elt K) x.1, modAct K X (a1Elt K) x.1, by
          change modAct K X (e1 K ⟨1⟩) (modAct K X (a1Elt K) x.1) = modAct K X (a1Elt K) x.1
          rw [modAct_mul, e1_mul_a1]⟩
      map_add' := fun x y => Subtype.ext ((modAct K X (a1Elt K)).hom.map_add x.1 y.1)
      map_smul' := fun k x => Subtype.ext ((modAct K X (a1Elt K)).hom.map_smul k x.1) }
  naturality _ _ f := by ext x; apply Subtype.ext; exact (modAct_map K f (a1Elt K) x.1).symm

private noncomputable def b1Nat : piece1 K ⟨1⟩ ⟶ piece1 K ⟨2⟩ where
  app X := ConcreteCategory.ofHom (C := ModuleCat K)
    { toFun := fun x =>
        ⟨modAct K X (b1Elt K) x.1, modAct K X (b1Elt K) x.1, by
          change modAct K X (e1 K ⟨2⟩) (modAct K X (b1Elt K) x.1) = modAct K X (b1Elt K) x.1
          rw [modAct_mul, e1_mul_b1]⟩
      map_add' := fun x y => Subtype.ext ((modAct K X (b1Elt K)).hom.map_add x.1 y.1)
      map_smul' := fun k x => Subtype.ext ((modAct K X (b1Elt K)).hom.map_smul k x.1) }
  naturality _ _ f := by ext x; apply Subtype.ext; exact (modAct_map K f (b1Elt K) x.1).symm

private noncomputable def c1Nat : piece1 K ⟨0⟩ ⟶ piece1 K ⟨2⟩ where
  app X := ConcreteCategory.ofHom (C := ModuleCat K)
    { toFun := fun x =>
        ⟨modAct K X (c1Elt K) x.1, modAct K X (c1Elt K) x.1, by
          change modAct K X (e1 K ⟨2⟩) (modAct K X (c1Elt K) x.1) = modAct K X (c1Elt K) x.1
          rw [modAct_mul, e1_mul_c1]⟩
      map_add' := fun x y => Subtype.ext ((modAct K X (c1Elt K)).hom.map_add x.1 y.1)
      map_smul' := fun k x => Subtype.ext ((modAct K X (c1Elt K)).hom.map_smul k x.1) }
  naturality _ _ f := by ext x; apply Subtype.ext; exact (modAct_map K f (c1Elt K) x.1).symm

private lemma a1Nat_comp_b1Nat : a1Nat K ≫ b1Nat K = 0 := by
  ext X x
  apply Subtype.ext
  change modAct K X (b1Elt K) (modAct K X (a1Elt K) x.1) = 0
  rw [modAct_mul, b1_mul_a1, modAct_zero]

private noncomputable def α2Nat : piece2 K ⟨2⟩ ⟶ piece2 K ⟨0⟩ where
  app Y := ConcreteCategory.ofHom (C := ModuleCat K)
    { toFun := fun y =>
        ⟨modAct K Y (α2Elt K) y.1, modAct K Y (α2Elt K) y.1, by
          change modAct K Y (e2 K ⟨0⟩) (modAct K Y (α2Elt K) y.1) = modAct K Y (α2Elt K) y.1
          rw [modAct_mul, e2_mul_α2]⟩
      map_add' := fun x y => Subtype.ext ((modAct K Y (α2Elt K)).hom.map_add x.1 y.1)
      map_smul' := fun k x => Subtype.ext ((modAct K Y (α2Elt K)).hom.map_smul k x.1) }
  naturality _ _ g := by ext y; apply Subtype.ext; exact (modAct_map K g (α2Elt K) y.1).symm

private noncomputable def β2Nat : piece2 K ⟨0⟩ ⟶ piece2 K ⟨2⟩ where
  app Y := ConcreteCategory.ofHom (C := ModuleCat K)
    { toFun := fun y =>
        ⟨modAct K Y (β2Elt K) y.1, modAct K Y (β2Elt K) y.1, by
          change modAct K Y (e2 K ⟨2⟩) (modAct K Y (β2Elt K) y.1) = modAct K Y (β2Elt K) y.1
          rw [modAct_mul, e2_mul_β2]⟩
      map_add' := fun x y => Subtype.ext ((modAct K Y (β2Elt K)).hom.map_add x.1 y.1)
      map_smul' := fun k x => Subtype.ext ((modAct K Y (β2Elt K)).hom.map_smul k x.1) }
  naturality _ _ g := by ext y; apply Subtype.ext; exact (modAct_map K g (β2Elt K) y.1).symm

private noncomputable def γ2Nat : piece2 K ⟨2⟩ ⟶ piece2 K ⟨1⟩ where
  app Y := ConcreteCategory.ofHom (C := ModuleCat K)
    { toFun := fun y =>
        ⟨modAct K Y (γ2Elt K) y.1, modAct K Y (γ2Elt K) y.1, by
          change modAct K Y (e2 K ⟨1⟩) (modAct K Y (γ2Elt K) y.1) = modAct K Y (γ2Elt K) y.1
          rw [modAct_mul, e2_mul_γ2]⟩
      map_add' := fun x y => Subtype.ext ((modAct K Y (γ2Elt K)).hom.map_add x.1 y.1)
      map_smul' := fun k x => Subtype.ext ((modAct K Y (γ2Elt K)).hom.map_smul k x.1) }
  naturality _ _ g := by ext y; apply Subtype.ext; exact (modAct_map K g (γ2Elt K) y.1).symm

private lemma β2Nat_comp_α2Nat : β2Nat K ≫ α2Nat K = 0 := by
  ext Y y
  apply Subtype.ext
  change modAct K Y (α2Elt K) (modAct K Y (β2Elt K) y.1) = 0
  rw [modAct_mul, α2_mul_β2, modAct_zero]

end VertexPiecesAndLinearity

end QuiverReps

section ShiftCastHelper

private noncomputable def shiftCast {C : Type*} [Category* C] [Preadditive C]
    (M : CochainComplex C ℤ) {i j : ℤ} (h : i = j) : M.X i ⟶ M.X j :=
  (M.XIsoOfEq h).hom

@[simp]
private lemma shiftCast_rfl {C : Type*} [Category* C] [Preadditive C]
    (M : CochainComplex C ℤ) (i : ℤ) :
    shiftCast M (rfl : i = i) = 𝟙 (M.X i) := by
  simp [shiftCast]

@[simp]
private lemma shiftCast_comp {C : Type*} [Category* C] [Preadditive C]
    (M : CochainComplex C ℤ) {i j k : ℤ} (h₁ : i = j) (h₂ : j = k) :
    shiftCast M h₁ ≫ shiftCast M h₂ = shiftCast M (h₁.trans h₂) := by
  subst h₁ h₂; simp

private lemma shiftCast_naturality {C : Type*} [Category* C] [Preadditive C]
    {M N : CochainComplex C ℤ} (f : M ⟶ N) {i j : ℤ} (h : i = j) :
    shiftCast M h ≫ f.f j = f.f i ≫ shiftCast N h := by
  subst h; simp

private lemma shiftCast_d {C : Type*} [Category* C] [Preadditive C] (M : CochainComplex C ℤ)
    {i j i' j' : ℤ} (hi : i = i') (hj : j = j') :
    M.d i j ≫ shiftCast M hj = shiftCast M hi ≫ M.d i' j' := by
  subst hi hj; simp

end ShiftCastHelper

section DerivedFunctorsCh

variable (K : Type) [Field K]

private noncomputable abbrev V1 (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (v : Q1V) (n : ℤ) : Type :=
  (piece1 K v).obj (X.X n)

private noncomputable abbrev V2 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (v : Q2V) (n : ℤ) : Type :=
  (piece2 K v).obj (Y.X n)

private noncomputable def p1Map {A B : ModuleCat.{0} (A1 K)} (v : Q1V) (f : A ⟶ B) :
    (piece1 K v).obj A →ₗ[K] (piece1 K v).obj B :=
  ((piece1 K v).map f).hom

private noncomputable def p2Map {A B : ModuleCat.{0} (A2 K)} (v : Q2V) (g : A ⟶ B) :
    (piece2 K v).obj A →ₗ[K] (piece2 K v).obj B :=
  ((piece2 K v).map g).hom

private lemma p1Map_val {A B : ModuleCat.{0} (A1 K)} (v : Q1V) (f : A ⟶ B)
    (x : (piece1 K v).obj A) : ((p1Map K v f x).1 : B) = f (x.1 : A) := rfl

private lemma p2Map_val {A B : ModuleCat.{0} (A2 K)} (v : Q2V) (g : A ⟶ B)
    (y : (piece2 K v).obj A) : ((p2Map K v g y).1 : B) = g (y.1 : A) := rfl

private lemma p1Map_id {A : ModuleCat.{0} (A1 K)} (v : Q1V) :
    p1Map K v (𝟙 A) = LinearMap.id := by
  ext x; apply Subtype.ext; rfl

private lemma p2Map_id {A : ModuleCat.{0} (A2 K)} (v : Q2V) :
    p2Map K v (𝟙 A) = LinearMap.id := by
  ext x; apply Subtype.ext; rfl

private lemma p1Map_comp {A B C : ModuleCat.{0} (A1 K)} (v : Q1V) (f : A ⟶ B) (g : B ⟶ C) :
    p1Map K v (f ≫ g) = (p1Map K v g).comp (p1Map K v f) := by
  ext x; apply Subtype.ext; rfl

private lemma p2Map_comp {A B C : ModuleCat.{0} (A2 K)} (v : Q2V) (f : A ⟶ B) (g : B ⟶ C) :
    p2Map K v (f ≫ g) = (p2Map K v g).comp (p2Map K v f) := by
  ext x; apply Subtype.ext; rfl

private lemma p1Map_zero {A B : ModuleCat.{0} (A1 K)} (v : Q1V) :
    p1Map K v (0 : A ⟶ B) = 0 := by
  ext x; apply Subtype.ext; rfl

private lemma p2Map_zero {A B : ModuleCat.{0} (A2 K)} (v : Q2V) :
    p2Map K v (0 : A ⟶ B) = 0 := by
  ext x; apply Subtype.ext; rfl

private lemma p1Map_add {A B : ModuleCat.{0} (A1 K)} (v : Q1V) (f g : A ⟶ B) :
    p1Map K v (f + g) = p1Map K v f + p1Map K v g := by
  ext x; apply Subtype.ext; rfl

private lemma p2Map_add {A B : ModuleCat.{0} (A2 K)} (v : Q2V) (f g : A ⟶ B) :
    p2Map K v (f + g) = p2Map K v f + p2Map K v g := by
  ext x; apply Subtype.ext; rfl

private lemma p1Map_neg {A B : ModuleCat.{0} (A1 K)} (v : Q1V) (f : A ⟶ B) :
    p1Map K v (-f) = -p1Map K v f := by
  ext x; apply Subtype.ext; rfl

private lemma p2Map_neg {A B : ModuleCat.{0} (A2 K)} (v : Q2V) (f : A ⟶ B) :
    p2Map K v (-f) = -p2Map K v f := by
  ext x; apply Subtype.ext; rfl

private lemma p1Map_zsmul {A B : ModuleCat.{0} (A1 K)} (v : Q1V) (z : ℤ) (f : A ⟶ B) :
    p1Map K v (z • f) = z • p1Map K v f := by
  ext x; apply Subtype.ext; rfl

private lemma p2Map_zsmul {A B : ModuleCat.{0} (A2 K)} (v : Q2V) (z : ℤ) (f : A ⟶ B) :
    p2Map K v (z • f) = z • p2Map K v f := by
  ext x; apply Subtype.ext; rfl

private noncomputable def a1Map (A : ModuleCat.{0} (A1 K)) :
    (piece1 K ⟨0⟩).obj A →ₗ[K] (piece1 K ⟨1⟩).obj A := ((a1Nat K).app A).hom
private noncomputable def b1Map (A : ModuleCat.{0} (A1 K)) :
    (piece1 K ⟨1⟩).obj A →ₗ[K] (piece1 K ⟨2⟩).obj A := ((b1Nat K).app A).hom
private noncomputable def c1Map (A : ModuleCat.{0} (A1 K)) :
    (piece1 K ⟨0⟩).obj A →ₗ[K] (piece1 K ⟨2⟩).obj A := ((c1Nat K).app A).hom

private noncomputable def α2Map (B : ModuleCat.{0} (A2 K)) :
    (piece2 K ⟨2⟩).obj B →ₗ[K] (piece2 K ⟨0⟩).obj B := ((α2Nat K).app B).hom
private noncomputable def β2Map (B : ModuleCat.{0} (A2 K)) :
    (piece2 K ⟨0⟩).obj B →ₗ[K] (piece2 K ⟨2⟩).obj B := ((β2Nat K).app B).hom
private noncomputable def γ2Map (B : ModuleCat.{0} (A2 K)) :
    (piece2 K ⟨2⟩).obj B →ₗ[K] (piece2 K ⟨1⟩).obj B := ((γ2Nat K).app B).hom

private lemma a1Map_val (A : ModuleCat.{0} (A1 K)) (x : (piece1 K ⟨0⟩).obj A) :
    ((a1Map K A x).1 : A) = a1Elt K • (x.1 : A) := rfl
private lemma b1Map_val (A : ModuleCat.{0} (A1 K)) (x : (piece1 K ⟨1⟩).obj A) :
    ((b1Map K A x).1 : A) = b1Elt K • (x.1 : A) := rfl
private lemma c1Map_val (A : ModuleCat.{0} (A1 K)) (x : (piece1 K ⟨0⟩).obj A) :
    ((c1Map K A x).1 : A) = c1Elt K • (x.1 : A) := rfl

private lemma α2Map_val (B : ModuleCat.{0} (A2 K)) (y : (piece2 K ⟨2⟩).obj B) :
    ((α2Map K B y).1 : B) = α2Elt K • (y.1 : B) := rfl
private lemma β2Map_val (B : ModuleCat.{0} (A2 K)) (y : (piece2 K ⟨0⟩).obj B) :
    ((β2Map K B y).1 : B) = β2Elt K • (y.1 : B) := rfl
private lemma γ2Map_val (B : ModuleCat.{0} (A2 K)) (y : (piece2 K ⟨2⟩).obj B) :
    ((γ2Map K B y).1 : B) = γ2Elt K • (y.1 : B) := rfl

private lemma b1Map_comp_a1Map (A : ModuleCat.{0} (A1 K)) :
    (b1Map K A).comp (a1Map K A) = 0 := by
  have h := congrArg (fun τ : piece1 K ⟨0⟩ ⟶ piece1 K ⟨2⟩ => (τ.app A).hom) (a1Nat_comp_b1Nat K)
  simpa [a1Map, b1Map] using h

private lemma α2Map_comp_β2Map (B : ModuleCat.{0} (A2 K)) :
    (α2Map K B).comp (β2Map K B) = 0 := by
  have h := congrArg (fun τ : piece2 K ⟨0⟩ ⟶ piece2 K ⟨0⟩ => (τ.app B).hom) (β2Nat_comp_α2Nat K)
  simpa [α2Map, β2Map] using h

private lemma a1Map_nat {A B : ModuleCat.{0} (A1 K)} (f : A ⟶ B) :
    (p1Map K ⟨1⟩ f).comp (a1Map K A) = (a1Map K B).comp (p1Map K ⟨0⟩ f) :=
  congrArg ModuleCat.Hom.hom ((a1Nat K).naturality f).symm

private lemma b1Map_nat {A B : ModuleCat.{0} (A1 K)} (f : A ⟶ B) :
    (p1Map K ⟨2⟩ f).comp (b1Map K A) = (b1Map K B).comp (p1Map K ⟨1⟩ f) :=
  congrArg ModuleCat.Hom.hom ((b1Nat K).naturality f).symm

private lemma c1Map_nat {A B : ModuleCat.{0} (A1 K)} (f : A ⟶ B) :
    (p1Map K ⟨2⟩ f).comp (c1Map K A) = (c1Map K B).comp (p1Map K ⟨0⟩ f) :=
  congrArg ModuleCat.Hom.hom ((c1Nat K).naturality f).symm

private lemma α2Map_nat {A B : ModuleCat.{0} (A2 K)} (g : A ⟶ B) :
    (p2Map K ⟨0⟩ g).comp (α2Map K A) = (α2Map K B).comp (p2Map K ⟨2⟩ g) :=
  congrArg ModuleCat.Hom.hom ((α2Nat K).naturality g).symm

private lemma β2Map_nat {A B : ModuleCat.{0} (A2 K)} (g : A ⟶ B) :
    (p2Map K ⟨2⟩ g).comp (β2Map K A) = (β2Map K B).comp (p2Map K ⟨0⟩ g) :=
  congrArg ModuleCat.Hom.hom ((β2Nat K).naturality g).symm

private lemma γ2Map_nat {A B : ModuleCat.{0} (A2 K)} (g : A ⟶ B) :
    (p2Map K ⟨1⟩ g).comp (γ2Map K A) = (γ2Map K B).comp (p2Map K ⟨2⟩ g) :=
  congrArg ModuleCat.Hom.hom ((γ2Nat K).naturality g).symm

private lemma decomp1 (A : ModuleCat.{0} (A1 K)) (x : A) :
    (((proj1 K ⟨0⟩).app A x).1 : A) + (((proj1 K ⟨1⟩).app A x).1 : A) +
      (((proj1 K ⟨2⟩).app A x).1 : A) = x := by
  change e1 K ⟨0⟩ • x + e1 K ⟨1⟩ • x + e1 K ⟨2⟩ • x = x
  rw [← add_smul, ← add_smul, e1_sum, one_smul]

private lemma decomp2 (B : ModuleCat.{0} (A2 K)) (y : B) :
    (((proj2 K ⟨0⟩).app B y).1 : B) + (((proj2 K ⟨1⟩).app B y).1 : B) +
      (((proj2 K ⟨2⟩).app B y).1 : B) = y := by
  change e2 K ⟨0⟩ • y + e2 K ⟨1⟩ • y + e2 K ⟨2⟩ • y = y
  rw [← add_smul, ← add_smul, e2_sum, one_smul]

private lemma p1Map_comp_apply {A B C : ModuleCat.{0} (A1 K)} (v : Q1V)
    (f : A ⟶ B) (g : B ⟶ C) (x : ((piece1 K v).obj A)) :
    p1Map K v g (p1Map K v f x) = p1Map K v (f ≫ g) x := by
  rw [← LinearMap.comp_apply, ← p1Map_comp]

private lemma p2Map_comp_apply {A B C : ModuleCat.{0} (A2 K)} (v : Q2V)
    (f : A ⟶ B) (g : B ⟶ C) (x : ((piece2 K v).obj A)) :
    p2Map K v g (p2Map K v f x) = p2Map K v (f ≫ g) x := by
  rw [← LinearMap.comp_apply, ← p2Map_comp]

private noncomputable def F_objX (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (n : ℤ) :
    ModuleCat.{0} (A2 K) :=
  mkA2Mod K
    (LinearMap.fst K (V1 K X ⟨0⟩ n) (V1 K X ⟨1⟩ n × V1 K X ⟨2⟩ (n - 1)))
    (LinearMap.prod 0 (LinearMap.prod (a1Map K (X.X n)) 0))
    ((LinearMap.fst K (V1 K X ⟨1⟩ n) (V1 K X ⟨2⟩ (n - 1))).comp
      (LinearMap.snd K (V1 K X ⟨0⟩ n) (V1 K X ⟨1⟩ n × V1 K X ⟨2⟩ (n - 1))))
    rfl

private noncomputable def F_objD_pos (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) : F_objX K X i ⟶ F_objX K X j :=
  let sc : V1 K X ⟨2⟩ i →ₗ[K] V1 K X ⟨2⟩ (j - 1) :=
    p1Map K ⟨2⟩ (shiftCast X (by omega : i = j - 1))
  let d₀ : V1 K X ⟨0⟩ i →ₗ[K] V1 K X ⟨0⟩ j := p1Map K ⟨0⟩ (X.d i j)
  let d₁ : V1 K X ⟨1⟩ i →ₗ[K] V1 K X ⟨1⟩ j := p1Map K ⟨1⟩ (X.d i j)
  let d₂ : V1 K X ⟨0⟩ i × V1 K X ⟨1⟩ i × V1 K X ⟨2⟩ (i - 1) →ₗ[K]
      V1 K X ⟨0⟩ j × V1 K X ⟨1⟩ j × V1 K X ⟨2⟩ (j - 1) :=
    { toFun := fun ⟨u₀, u₁, u₂⟩ =>
        (d₀ u₀, d₁ u₁,
          sc (c1Map K (X.X i) u₀ + b1Map K (X.X i) u₁) -
            p1Map K ⟨2⟩ (X.d (i - 1) (j - 1)) u₂)
      map_add' := fun ⟨a₀, a₁, a₂⟩ ⟨b₀, b₁, b₂⟩ =>
        Prod.ext (map_add d₀ a₀ b₀)
          (Prod.ext (map_add d₁ a₁ b₁)
            (by simp only [Prod.mk_add_mk, map_add]; abel))
      map_smul' := fun r ⟨u₀, u₁, u₂⟩ =>
        Prod.ext (map_smul d₀ r u₀)
          (Prod.ext (map_smul d₁ r u₁)
            (by simp only [Prod.smul_mk, RingHom.id_apply, map_smul, map_add, smul_add, smul_sub])) }
  mkA2Hom K d₀ d₁ d₂ rfl
    (by
      refine LinearMap.ext fun x₀ => Prod.ext (map_zero d₀) (Prod.ext ?_ ?_)
      · simpa [d₂, d₁, d₀] using LinearMap.congr_fun (a1Map_nat K (X.d i j)) x₀
      · change sc (c1Map K (X.X i) 0 + b1Map K (X.X i) (a1Map K (X.X i) x₀)) -
          p1Map K ⟨2⟩ (X.d (i - 1) (j - 1)) 0 = 0
        have hba := LinearMap.congr_fun (b1Map_comp_a1Map K (X.X i)) x₀
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hba
        rw [map_zero, zero_add, hba, map_zero, map_zero, sub_self])
    rfl

private noncomputable def F_objD (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (i j : ℤ) :
    F_objX K X i ⟶ F_objX K X j :=
  if h : i + 1 = j then F_objD_pos K X h else 0

private lemma F_objD_eq (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) {i j : ℤ} (h : i + 1 = j) :
    F_objD K X i j = F_objD_pos K X h :=
  dif_pos h

private noncomputable def F_obj (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) :
    CochainComplex (ModuleCat.{0} (A2 K)) ℤ where
  X n := F_objX K X n
  d i j := F_objD K X i j
  shape i j hij := by dsimp [F_objD]; exact dif_neg hij
  d_comp_d' i j k hij hjk := by
    change i + 1 = j at hij
    change j + 1 = k at hjk
    rw [F_objD_eq K X hij, F_objD_eq K X hjk]
    refine ModuleCat.hom_ext (LinearMap.ext fun m => TriRep.ext ?_ ?_ ?_)
    · change (p1Map K ⟨0⟩ (X.d j k)) ((p1Map K ⟨0⟩ (X.d i j)) m.x0) = 0
      rw [← LinearMap.comp_apply, ← p1Map_comp, X.d_comp_d i j k, p1Map_zero, LinearMap.zero_apply]
    · change (p1Map K ⟨1⟩ (X.d j k)) ((p1Map K ⟨1⟩ (X.d i j)) m.x1) = 0
      rw [← LinearMap.comp_apply, ← p1Map_comp, X.d_comp_d i j k, p1Map_zero, LinearMap.zero_apply]
    · rcases m with ⟨x₀, x₁, ⟨u₀, u₁, u₂⟩⟩
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change (p1Map K ⟨0⟩ (X.d j k)) ((p1Map K ⟨0⟩ (X.d i j)) u₀) = 0
        rw [← LinearMap.comp_apply, ← p1Map_comp, X.d_comp_d i j k, p1Map_zero, LinearMap.zero_apply]
      · change (p1Map K ⟨1⟩ (X.d j k)) ((p1Map K ⟨1⟩ (X.d i j)) u₁) = 0
        rw [← LinearMap.comp_apply, ← p1Map_comp, X.d_comp_d i j k, p1Map_zero, LinearMap.zero_apply]
      · change (p1Map K ⟨2⟩ (shiftCast X (by omega : j = k - 1)))
            (c1Map K (X.X j) ((p1Map K ⟨0⟩ (X.d i j)) u₀) +
              b1Map K (X.X j) ((p1Map K ⟨1⟩ (X.d i j)) u₁)) -
          (p1Map K ⟨2⟩ (X.d (j - 1) (k - 1)))
            ((p1Map K ⟨2⟩ (shiftCast X (by omega : i = j - 1)))
                (c1Map K (X.X i) u₀ + b1Map K (X.X i) u₁) -
              (p1Map K ⟨2⟩ (X.d (i - 1) (j - 1))) u₂) = 0
        have hnat_c := LinearMap.congr_fun (c1Map_nat K (X.d i j)) u₀
        have hnat_b := LinearMap.congr_fun (b1Map_nat K (X.d i j)) u₁
        have hdd : (p1Map K ⟨2⟩ (X.d (j - 1) (k - 1))) ((p1Map K ⟨2⟩ (X.d (i - 1) (j - 1))) u₂) = 0 := by
          rw [← LinearMap.comp_apply, ← p1Map_comp, X.d_comp_d _ _ _, p1Map_zero, LinearMap.zero_apply]
        have hscd : (p1Map K ⟨2⟩ (shiftCast X (by omega : j = k - 1))) ((p1Map K ⟨2⟩ (X.d i j)) (c1Map K (X.X i) u₀ + b1Map K (X.X i) u₁)) =
            (p1Map K ⟨2⟩ (X.d (j - 1) (k - 1))) ((p1Map K ⟨2⟩ (shiftCast X (by omega : i = j - 1))) (c1Map K (X.X i) u₀ + b1Map K (X.X i) u₁)) := by
          rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← p1Map_comp, ← p1Map_comp,
            shiftCast_d X (by omega : i = j - 1) (by omega : j = k - 1)]
        simp only [LinearMap.comp_apply] at hnat_c hnat_b
        rw [← hnat_c, ← hnat_b, ← map_add, hscd, map_sub, hdd, sub_zero, sub_self]

private noncomputable def F_map_f {X Y : CochainComplex (ModuleCat.{0} (A1 K)) ℤ} (f : X ⟶ Y) (n : ℤ) :
    F_objX K X n ⟶ F_objX K Y n :=
  let g₀ := p1Map K ⟨0⟩ (f.f n)
  let g₁ := p1Map K ⟨1⟩ (f.f n)
  let g₂ : V1 K X ⟨0⟩ n × V1 K X ⟨1⟩ n × V1 K X ⟨2⟩ (n - 1) →ₗ[K]
      V1 K Y ⟨0⟩ n × V1 K Y ⟨1⟩ n × V1 K Y ⟨2⟩ (n - 1) :=
    { toFun := fun ⟨u₀, u₁, u₂⟩ => (g₀ u₀, g₁ u₁, p1Map K ⟨2⟩ (f.f (n - 1)) u₂)
      map_add' := fun ⟨a₀, a₁, a₂⟩ ⟨b₀, b₁, b₂⟩ =>
        Prod.ext (map_add _ _ _) (Prod.ext (map_add _ _ _) (map_add _ _ _))
      map_smul' := fun r ⟨u₀, u₁, u₂⟩ =>
        Prod.ext (map_smul _ _ _) (Prod.ext (map_smul _ _ _) (map_smul _ _ _)) }
  mkA2Hom K g₀ g₁ g₂ rfl
    (by
      refine LinearMap.ext fun x₀ => Prod.ext (map_zero g₀) (Prod.ext ?_ ?_)
      · simpa [g₂, g₁, g₀] using LinearMap.congr_fun (a1Map_nat K (f.f n)) x₀
      · change p1Map K ⟨2⟩ (f.f (n - 1)) 0 = 0; exact map_zero _)
    rfl

private noncomputable def F_map {X Y : CochainComplex (ModuleCat.{0} (A1 K)) ℤ} (f : X ⟶ Y) :
    F_obj K X ⟶ F_obj K Y where
  f n := F_map_f K f n
  comm' i j hij := by
    change i + 1 = j at hij
    dsimp [F_obj]
    rw [F_objD_eq K X hij, F_objD_eq K Y hij]
    refine ModuleCat.hom_ext (LinearMap.ext fun m => TriRep.ext ?_ ?_ ?_)
    · change (p1Map K ⟨0⟩ (Y.d i j)) ((p1Map K ⟨0⟩ (f.f i)) m.x0) =
        (p1Map K ⟨0⟩ (f.f j)) ((p1Map K ⟨0⟩ (X.d i j)) m.x0)
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← p1Map_comp, ← p1Map_comp, f.comm i j]
    · change (p1Map K ⟨1⟩ (Y.d i j)) ((p1Map K ⟨1⟩ (f.f i)) m.x1) =
        (p1Map K ⟨1⟩ (f.f j)) ((p1Map K ⟨1⟩ (X.d i j)) m.x1)
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← p1Map_comp, ← p1Map_comp, f.comm i j]
    · rcases m with ⟨x₀, x₁, ⟨u₀, u₁, u₂⟩⟩
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change (p1Map K ⟨0⟩ (Y.d i j)) ((p1Map K ⟨0⟩ (f.f i)) u₀) =
          (p1Map K ⟨0⟩ (f.f j)) ((p1Map K ⟨0⟩ (X.d i j)) u₀)
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← p1Map_comp, ← p1Map_comp, f.comm i j]
      · change (p1Map K ⟨1⟩ (Y.d i j)) ((p1Map K ⟨1⟩ (f.f i)) u₁) =
          (p1Map K ⟨1⟩ (f.f j)) ((p1Map K ⟨1⟩ (X.d i j)) u₁)
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← p1Map_comp, ← p1Map_comp, f.comm i j]
      · change (p1Map K ⟨2⟩ (shiftCast Y (by omega : i = j - 1)))
              (c1Map K (Y.X i) ((p1Map K ⟨0⟩ (f.f i)) u₀) +
                b1Map K (Y.X i) ((p1Map K ⟨1⟩ (f.f i)) u₁)) -
            (p1Map K ⟨2⟩ (Y.d (i - 1) (j - 1))) ((p1Map K ⟨2⟩ (f.f (i - 1))) u₂) =
          (p1Map K ⟨2⟩ (f.f (j - 1)))
            ((p1Map K ⟨2⟩ (shiftCast X (by omega : i = j - 1)))
                (c1Map K (X.X i) u₀ + b1Map K (X.X i) u₁) -
              (p1Map K ⟨2⟩ (X.d (i - 1) (j - 1))) u₂)
        have hc := LinearMap.congr_fun (c1Map_nat K (f.f i)) u₀
        have hb := LinearMap.congr_fun (b1Map_nat K (f.f i)) u₁
        have hsc : (p1Map K ⟨2⟩ (shiftCast Y (by omega : i = j - 1)))
              ((p1Map K ⟨2⟩ (f.f i)) (c1Map K (X.X i) u₀ + b1Map K (X.X i) u₁)) =
            (p1Map K ⟨2⟩ (f.f (j - 1)))
              ((p1Map K ⟨2⟩ (shiftCast X (by omega : i = j - 1))) (c1Map K (X.X i) u₀ + b1Map K (X.X i) u₁)) := by
          rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← p1Map_comp, ← p1Map_comp,
            shiftCast_naturality f (by omega : i = j - 1)]
        have hd : (p1Map K ⟨2⟩ (Y.d (i - 1) (j - 1))) ((p1Map K ⟨2⟩ (f.f (i - 1))) u₂) =
            (p1Map K ⟨2⟩ (f.f (j - 1))) ((p1Map K ⟨2⟩ (X.d (i - 1) (j - 1))) u₂) := by
          rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← p1Map_comp, ← p1Map_comp, f.comm _ _]
        simp only [LinearMap.comp_apply] at hc hb
        rw [← hc, ← hb, ← map_add, hsc, hd, map_sub]

private noncomputable def F_ch :
    CochainComplex (ModuleCat.{0} (A1 K)) ℤ ⥤ CochainComplex (ModuleCat.{0} (A2 K)) ℤ where
  obj X := F_obj K X
  map f := F_map K f
  map_id X := by
    refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun m => TriRep.ext ?_ ?_ ?_)
    · change (p1Map K ⟨0⟩ (𝟙 (X.X n))) m.x0 = m.x0
      rw [p1Map_id, LinearMap.id_apply]
    · change (p1Map K ⟨1⟩ (𝟙 (X.X n))) m.x1 = m.x1
      rw [p1Map_id, LinearMap.id_apply]
    · rcases m with ⟨x₀, x₁, ⟨u₀, u₁, u₂⟩⟩
      dsimp only [F_map, F_map_f, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        (change (p1Map K _ (𝟙 _)) _ = _; rw [p1Map_id, LinearMap.id_apply]; rfl)
  map_comp f g := by
    refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun m => TriRep.ext ?_ ?_ ?_)
    · change (p1Map K ⟨0⟩ (f.f n ≫ g.f n)) m.x0 =
        (p1Map K ⟨0⟩ (g.f n)) ((p1Map K ⟨0⟩ (f.f n)) m.x0)
      rw [← LinearMap.comp_apply, ← p1Map_comp]
    · change (p1Map K ⟨1⟩ (f.f n ≫ g.f n)) m.x1 =
        (p1Map K ⟨1⟩ (g.f n)) ((p1Map K ⟨1⟩ (f.f n)) m.x1)
      rw [← LinearMap.comp_apply, ← p1Map_comp]
    · rcases m with ⟨x₀, x₁, ⟨u₀, u₁, u₂⟩⟩
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        (change (p1Map K _ (_ ≫ _)) _ = (p1Map K _ _) ((p1Map K _ _) _)
         rw [← LinearMap.comp_apply, ← p1Map_comp])

private noncomputable def G_objX (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ) :
    ModuleCat.{0} (A1 K) :=
  let aG : V2 K Y ⟨0⟩ n →ₗ[K] V2 K Y ⟨1⟩ n × V2 K Y ⟨0⟩ n × V2 K Y ⟨0⟩ (n + 1) :=
    LinearMap.prod ((γ2Map K (Y.X n)).comp (β2Map K (Y.X n))) (LinearMap.prod (-LinearMap.id) 0)
  let bG : V2 K Y ⟨1⟩ n × V2 K Y ⟨0⟩ n × V2 K Y ⟨0⟩ (n + 1) →ₗ[K]
      V2 K Y ⟨2⟩ (n + 1) × V2 K Y ⟨0⟩ n × V2 K Y ⟨1⟩ n :=
    LinearMap.prod ((β2Map K (Y.X (n + 1))).comp ((LinearMap.snd K _ _).comp (LinearMap.snd K _ _)))
      (LinearMap.prod 0 (LinearMap.fst K _ _ +
        ((γ2Map K (Y.X n)).comp (β2Map K (Y.X n))).comp ((LinearMap.fst K _ _).comp (LinearMap.snd K _ _))))
  let cG : V2 K Y ⟨0⟩ n →ₗ[K] V2 K Y ⟨2⟩ (n + 1) × V2 K Y ⟨0⟩ n × V2 K Y ⟨1⟩ n :=
    LinearMap.prod 0 (LinearMap.prod LinearMap.id 0)
  mkA1Mod K aG bG cG (by
    ext y₀
    · simp [aG, bG]
    · simp [aG, bG]
    · simp [aG, bG])

private noncomputable def G_objD_pos (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) : G_objX K Y i ⟶ G_objX K Y j :=
  let sc₀ : V2 K Y ⟨0⟩ (i + 1) →ₗ[K] V2 K Y ⟨0⟩ j := p2Map K ⟨0⟩ (shiftCast Y h)
  let sc₁ : V2 K Y ⟨1⟩ (i + 1) →ₗ[K] V2 K Y ⟨1⟩ j := p2Map K ⟨1⟩ (shiftCast Y h)
  let d₀ : V2 K Y ⟨0⟩ i →ₗ[K] V2 K Y ⟨0⟩ j := p2Map K ⟨0⟩ (Y.d i j)
  let d₁ : V2 K Y ⟨1⟩ i × V2 K Y ⟨0⟩ i × V2 K Y ⟨0⟩ (i + 1) →ₗ[K]
      V2 K Y ⟨1⟩ j × V2 K Y ⟨0⟩ j × V2 K Y ⟨0⟩ (j + 1) :=
    { toFun := fun ⟨y₁, u₀, v₀⟩ =>
        (p2Map K ⟨1⟩ (Y.d i j) y₁, d₀ u₀ + sc₀ v₀, -(p2Map K ⟨0⟩ (Y.d (i + 1) (j + 1)) v₀))
      map_add' := fun ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩ =>
        Prod.ext (map_add _ _ _) (Prod.ext (by simp only [Prod.mk_add_mk, map_add]; abel)
          (by simp only [Prod.mk_add_mk, map_add]; abel))
      map_smul' := fun r ⟨y₁, u₀, v₀⟩ =>
        Prod.ext (map_smul _ _ _)
          (Prod.ext (by simp only [Prod.smul_mk, RingHom.id_apply, map_smul, smul_add])
            (by simp only [Prod.smul_mk, RingHom.id_apply, map_smul, smul_neg])) }
  let d₂ : V2 K Y ⟨2⟩ (i + 1) × V2 K Y ⟨0⟩ i × V2 K Y ⟨1⟩ i →ₗ[K]
      V2 K Y ⟨2⟩ (j + 1) × V2 K Y ⟨0⟩ j × V2 K Y ⟨1⟩ j :=
    { toFun := fun ⟨y₂, z₀, z₁⟩ =>
        (-(p2Map K ⟨2⟩ (Y.d (i + 1) (j + 1)) y₂),
          sc₀ (α2Map K (Y.X (i + 1)) y₂) + d₀ z₀,
          sc₁ (γ2Map K (Y.X (i + 1)) y₂) + p2Map K ⟨1⟩ (Y.d i j) z₁)
      map_add' := fun ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩ =>
        Prod.ext (by simp only [Prod.mk_add_mk, map_add]; abel)
          (Prod.ext (by simp only [Prod.mk_add_mk, map_add]; abel)
            (by simp only [Prod.mk_add_mk, map_add]; abel))
      map_smul' := fun r ⟨y₂, z₀, z₁⟩ =>
        Prod.ext (by simp only [Prod.smul_mk, RingHom.id_apply, map_smul, smul_neg])
          (Prod.ext (by simp only [Prod.smul_mk, RingHom.id_apply, map_smul, smul_add])
            (by simp only [Prod.smul_mk, RingHom.id_apply, map_smul, smul_add])) }
  mkA1Hom K d₀ d₁ d₂
    (by
      refine LinearMap.ext fun y₀ => Prod.ext ?_ (Prod.ext ?_ ?_)
      · change p2Map K ⟨1⟩ (Y.d i j) (γ2Map K (Y.X i) (β2Map K (Y.X i) y₀)) =
          γ2Map K (Y.X j) (β2Map K (Y.X j) (d₀ y₀))
        have h1 := LinearMap.congr_fun (γ2Map_nat K (Y.d i j)) (β2Map K (Y.X i) y₀)
        have h2 := LinearMap.congr_fun (β2Map_nat K (Y.d i j)) y₀
        exact h1.trans (congrArg (γ2Map K (Y.X j)) h2)
      · change d₀ (-y₀) + sc₀ 0 = -(d₀ y₀)
        rw [map_neg, map_zero, add_zero]
      · change -(p2Map K ⟨0⟩ (Y.d (i + 1) (j + 1)) 0) = 0
        rw [map_zero, neg_zero])
    (by
      refine LinearMap.ext fun ⟨y₁, u₀, v₀⟩ => Prod.ext ?_ (Prod.ext ?_ ?_)
      · change -(p2Map K ⟨2⟩ (Y.d (i + 1) (j + 1)) (β2Map K (Y.X (i + 1)) v₀)) =
          β2Map K (Y.X (j + 1)) (-(p2Map K ⟨0⟩ (Y.d (i + 1) (j + 1)) v₀))
        have hβ := LinearMap.congr_fun (β2Map_nat K (Y.d (i + 1) (j + 1))) v₀
        simp only [LinearMap.comp_apply] at hβ
        rw [map_neg, hβ]
      · change sc₀ (α2Map K (Y.X (i + 1)) (β2Map K (Y.X (i + 1)) v₀)) + d₀ 0 = 0
        have hαβ := LinearMap.congr_fun (α2Map_comp_β2Map K (Y.X (i + 1))) v₀
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hαβ
        rw [hαβ, map_zero, map_zero, add_zero]
      · change sc₁ (γ2Map K (Y.X (i + 1)) (β2Map K (Y.X (i + 1)) v₀)) +
            p2Map K ⟨1⟩ (Y.d i j) (y₁ + γ2Map K (Y.X i) (β2Map K (Y.X i) u₀)) =
          p2Map K ⟨1⟩ (Y.d i j) y₁ + γ2Map K (Y.X j) (β2Map K (Y.X j) (d₀ u₀ + sc₀ v₀))
        have h1 := LinearMap.congr_fun (γ2Map_nat K (Y.d i j)) (β2Map K (Y.X i) u₀)
        have h2 := LinearMap.congr_fun (β2Map_nat K (Y.d i j)) u₀
        have h3 := LinearMap.congr_fun (γ2Map_nat K (shiftCast Y h)) (β2Map K (Y.X (i + 1)) v₀)
        have h4 := LinearMap.congr_fun (β2Map_nat K (shiftCast Y h)) v₀
        simp only [LinearMap.comp_apply] at h1 h2 h3 h4
        rw [map_add, h1, h2, h3, h4, map_add, map_add]
        abel)
    (by
      refine LinearMap.ext fun y₀ => Prod.ext ?_ (Prod.ext ?_ ?_)
      · change -(p2Map K ⟨2⟩ (Y.d (i + 1) (j + 1)) 0) = 0; rw [map_zero, neg_zero]
      · change sc₀ (α2Map K (Y.X (i + 1)) 0) + d₀ y₀ = d₀ y₀; rw [map_zero, map_zero, zero_add]
      · change sc₁ (γ2Map K (Y.X (i + 1)) 0) + p2Map K ⟨1⟩ (Y.d i j) 0 = 0
        rw [map_zero, map_zero, map_zero, add_zero])

private noncomputable def G_objD (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (i j : ℤ) :
    G_objX K Y i ⟶ G_objX K Y j :=
  if h : i + 1 = j then G_objD_pos K Y h else 0

private lemma G_objD_eq (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) {i j : ℤ} (h : i + 1 = j) :
    G_objD K Y i j = G_objD_pos K Y h :=
  dif_pos h

private noncomputable def G_obj (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) :
    CochainComplex (ModuleCat.{0} (A1 K)) ℤ where
  X n := G_objX K Y n
  d i j := G_objD K Y i j
  shape i j hij := by dsimp [G_objD]; exact dif_neg hij
  d_comp_d' i j k hij hjk := by
    change i + 1 = j at hij
    change j + 1 = k at hjk
    rw [G_objD_eq K Y hij, G_objD_eq K Y hjk]
    refine ModuleCat.hom_ext (LinearMap.ext fun m => TriRep.ext ?_ ?_ ?_)
    · change (p2Map K ⟨0⟩ (Y.d j k)) ((p2Map K ⟨0⟩ (Y.d i j)) m.x0) = 0
      rw [← LinearMap.comp_apply, ← p2Map_comp, Y.d_comp_d i j k, p2Map_zero, LinearMap.zero_apply]
    · rcases m with ⟨x₀, ⟨y₁, u₀, v₀⟩, x₂⟩
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change (p2Map K ⟨1⟩ (Y.d j k)) ((p2Map K ⟨1⟩ (Y.d i j)) y₁) = 0
        rw [← LinearMap.comp_apply, ← p2Map_comp, Y.d_comp_d i j k, p2Map_zero, LinearMap.zero_apply]
      · change (p2Map K ⟨0⟩ (Y.d j k)) ((p2Map K ⟨0⟩ (Y.d i j)) u₀ +
            (p2Map K ⟨0⟩ (shiftCast Y hij)) v₀) +
          (p2Map K ⟨0⟩ (shiftCast Y hjk)) (-(p2Map K ⟨0⟩ (Y.d (i + 1) (j + 1))) v₀) = 0
        have hdd : (p2Map K ⟨0⟩ (Y.d j k)) ((p2Map K ⟨0⟩ (Y.d i j)) u₀) = 0 := by
          rw [← LinearMap.comp_apply, ← p2Map_comp, Y.d_comp_d i j k, p2Map_zero, LinearMap.zero_apply]
        have hsc : (p2Map K ⟨0⟩ (Y.d j k)) ((p2Map K ⟨0⟩ (shiftCast Y hij)) v₀) =
            (p2Map K ⟨0⟩ (shiftCast Y hjk)) ((p2Map K ⟨0⟩ (Y.d (i + 1) (j + 1))) v₀) := by
          rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← p2Map_comp, ← p2Map_comp,
            (shiftCast_d Y hij hjk).symm]
        rw [map_add, map_neg, hdd, zero_add, hsc, add_neg_cancel]
      · change -(p2Map K ⟨0⟩ (Y.d (j + 1) (k + 1))) (-(p2Map K ⟨0⟩ (Y.d (i + 1) (j + 1))) v₀) = 0
        rw [map_neg, neg_neg, ← LinearMap.comp_apply, ← p2Map_comp,
          Y.d_comp_d (i + 1) (j + 1) (k + 1), p2Map_zero, LinearMap.zero_apply]
    · rcases m with ⟨x₀, x₁, ⟨y₂, z₀, z₁⟩⟩
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change -(p2Map K ⟨2⟩ (Y.d (j + 1) (k + 1))) (-(p2Map K ⟨2⟩ (Y.d (i + 1) (j + 1))) y₂) = 0
        rw [map_neg, neg_neg, ← LinearMap.comp_apply, ← p2Map_comp,
          Y.d_comp_d (i + 1) (j + 1) (k + 1), p2Map_zero, LinearMap.zero_apply]
      · change (p2Map K ⟨0⟩ (shiftCast Y hjk)) (α2Map K (Y.X (j + 1)) (-(p2Map K ⟨2⟩ (Y.d (i + 1) (j + 1))) y₂)) +
          (p2Map K ⟨0⟩ (Y.d j k)) ((p2Map K ⟨0⟩ (shiftCast Y hij)) (α2Map K (Y.X (i + 1)) y₂) +
            (p2Map K ⟨0⟩ (Y.d i j)) z₀) = 0
        have hnat := LinearMap.congr_fun (α2Map_nat K (Y.d (i + 1) (j + 1))) y₂
        simp only [LinearMap.comp_apply] at hnat
        have hsc : (p2Map K ⟨0⟩ (shiftCast Y hjk)) ((p2Map K ⟨0⟩ (Y.d (i + 1) (j + 1))) (α2Map K (Y.X (i + 1)) y₂)) =
            (p2Map K ⟨0⟩ (Y.d j k)) ((p2Map K ⟨0⟩ (shiftCast Y hij)) (α2Map K (Y.X (i + 1)) y₂)) := by
          rw [p2Map_comp_apply, p2Map_comp_apply, shiftCast_d Y hij hjk]
        have hdd : (p2Map K ⟨0⟩ (Y.d j k)) ((p2Map K ⟨0⟩ (Y.d i j)) z₀) = 0 := by
          rw [← LinearMap.comp_apply, ← p2Map_comp, Y.d_comp_d i j k, p2Map_zero, LinearMap.zero_apply]
        rw [map_neg, map_neg, ← hnat, hsc, map_add, hdd, add_zero, neg_add_cancel]
      · change (p2Map K ⟨1⟩ (shiftCast Y hjk)) (γ2Map K (Y.X (j + 1)) (-(p2Map K ⟨2⟩ (Y.d (i + 1) (j + 1))) y₂)) +
          (p2Map K ⟨1⟩ (Y.d j k)) ((p2Map K ⟨1⟩ (shiftCast Y hij)) (γ2Map K (Y.X (i + 1)) y₂) +
            (p2Map K ⟨1⟩ (Y.d i j)) z₁) = 0
        have hnat := LinearMap.congr_fun (γ2Map_nat K (Y.d (i + 1) (j + 1))) y₂
        simp only [LinearMap.comp_apply] at hnat
        have hsc : (p2Map K ⟨1⟩ (shiftCast Y hjk)) ((p2Map K ⟨1⟩ (Y.d (i + 1) (j + 1))) (γ2Map K (Y.X (i + 1)) y₂)) =
            (p2Map K ⟨1⟩ (Y.d j k)) ((p2Map K ⟨1⟩ (shiftCast Y hij)) (γ2Map K (Y.X (i + 1)) y₂)) := by
          rw [p2Map_comp_apply, p2Map_comp_apply, shiftCast_d Y hij hjk]
        have hdd : (p2Map K ⟨1⟩ (Y.d j k)) ((p2Map K ⟨1⟩ (Y.d i j)) z₁) = 0 := by
          rw [← LinearMap.comp_apply, ← p2Map_comp, Y.d_comp_d i j k, p2Map_zero, LinearMap.zero_apply]
        rw [map_neg, map_neg, ← hnat, hsc, map_add, hdd, add_zero, neg_add_cancel]

private noncomputable def G_map_f {Y₁ Y₂ : CochainComplex (ModuleCat.{0} (A2 K)) ℤ}
    (g : Y₁ ⟶ Y₂) (n : ℤ) : G_objX K Y₁ n ⟶ G_objX K Y₂ n :=
  let f₀ := p2Map K ⟨0⟩ (g.f n)
  let f₁ : V2 K Y₁ ⟨1⟩ n × V2 K Y₁ ⟨0⟩ n × V2 K Y₁ ⟨0⟩ (n + 1) →ₗ[K]
      V2 K Y₂ ⟨1⟩ n × V2 K Y₂ ⟨0⟩ n × V2 K Y₂ ⟨0⟩ (n + 1) :=
    { toFun := fun ⟨y₁, u₀, v₀⟩ => (p2Map K ⟨1⟩ (g.f n) y₁, f₀ u₀, p2Map K ⟨0⟩ (g.f (n + 1)) v₀)
      map_add' := fun ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩ =>
        Prod.ext (map_add _ _ _) (Prod.ext (map_add _ _ _) (map_add _ _ _))
      map_smul' := fun r ⟨y₁, u₀, v₀⟩ =>
        Prod.ext (map_smul _ _ _) (Prod.ext (map_smul _ _ _) (map_smul _ _ _)) }
  let f₂ : V2 K Y₁ ⟨2⟩ (n + 1) × V2 K Y₁ ⟨0⟩ n × V2 K Y₁ ⟨1⟩ n →ₗ[K]
      V2 K Y₂ ⟨2⟩ (n + 1) × V2 K Y₂ ⟨0⟩ n × V2 K Y₂ ⟨1⟩ n :=
    { toFun := fun ⟨y₂, z₀, z₁⟩ => (p2Map K ⟨2⟩ (g.f (n + 1)) y₂, f₀ z₀, p2Map K ⟨1⟩ (g.f n) z₁)
      map_add' := fun ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩ =>
        Prod.ext (map_add _ _ _) (Prod.ext (map_add _ _ _) (map_add _ _ _))
      map_smul' := fun r ⟨y₂, z₀, z₁⟩ =>
        Prod.ext (map_smul _ _ _) (Prod.ext (map_smul _ _ _) (map_smul _ _ _)) }
  mkA1Hom K f₀ f₁ f₂
    (by
      refine LinearMap.ext fun y₀ => Prod.ext ?_ (Prod.ext ?_ ?_)
      · change p2Map K ⟨1⟩ (g.f n) (γ2Map K (Y₁.X n) (β2Map K (Y₁.X n) y₀)) =
          γ2Map K (Y₂.X n) (β2Map K (Y₂.X n) (f₀ y₀))
        have h1 := LinearMap.congr_fun (γ2Map_nat K (g.f n)) (β2Map K (Y₁.X n) y₀)
        have h2 := LinearMap.congr_fun (β2Map_nat K (g.f n)) y₀
        exact h1.trans (congrArg (γ2Map K (Y₂.X n)) h2)
      · change f₀ (-y₀) = -(f₀ y₀); exact map_neg f₀ y₀
      · change p2Map K ⟨0⟩ (g.f (n + 1)) 0 = 0; exact map_zero _)
    (by
      refine LinearMap.ext fun ⟨y₁, u₀, v₀⟩ => Prod.ext ?_ (Prod.ext ?_ ?_)
      · change p2Map K ⟨2⟩ (g.f (n + 1)) (β2Map K (Y₁.X (n + 1)) v₀) =
          β2Map K (Y₂.X (n + 1)) (p2Map K ⟨0⟩ (g.f (n + 1)) v₀)
        exact LinearMap.congr_fun (β2Map_nat K (g.f (n + 1))) v₀
      · change f₀ 0 = 0; exact map_zero f₀
      · change p2Map K ⟨1⟩ (g.f n) (y₁ + γ2Map K (Y₁.X n) (β2Map K (Y₁.X n) u₀)) =
          p2Map K ⟨1⟩ (g.f n) y₁ + γ2Map K (Y₂.X n) (β2Map K (Y₂.X n) (f₀ u₀))
        have h1 := LinearMap.congr_fun (γ2Map_nat K (g.f n)) (β2Map K (Y₁.X n) u₀)
        have h2 := LinearMap.congr_fun (β2Map_nat K (g.f n)) u₀
        simp only [LinearMap.comp_apply] at h1 h2
        rw [map_add, h1, h2])
    (by
      refine LinearMap.ext fun y₀ => Prod.ext ?_ (Prod.ext rfl ?_)
      · change p2Map K ⟨2⟩ (g.f (n + 1)) 0 = 0; exact map_zero _
      · change p2Map K ⟨1⟩ (g.f n) 0 = 0; exact map_zero _)

private noncomputable def G_map {Y₁ Y₂ : CochainComplex (ModuleCat.{0} (A2 K)) ℤ} (g : Y₁ ⟶ Y₂) :
    G_obj K Y₁ ⟶ G_obj K Y₂ where
  f n := G_map_f K g n
  comm' i j hij := by
    change i + 1 = j at hij
    dsimp [G_obj]
    rw [G_objD_eq K Y₁ hij, G_objD_eq K Y₂ hij]
    refine ModuleCat.hom_ext (LinearMap.ext fun m => TriRep.ext ?_ ?_ ?_)
    · change (p2Map K ⟨0⟩ (Y₂.d i j)) ((p2Map K ⟨0⟩ (g.f i)) m.x0) =
        (p2Map K ⟨0⟩ (g.f j)) ((p2Map K ⟨0⟩ (Y₁.d i j)) m.x0)
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← p2Map_comp, ← p2Map_comp, g.comm i j]
    · rcases m with ⟨x₀, ⟨y₁, u₀, v₀⟩, x₂⟩
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change (p2Map K ⟨1⟩ (Y₂.d i j)) ((p2Map K ⟨1⟩ (g.f i)) y₁) =
          (p2Map K ⟨1⟩ (g.f j)) ((p2Map K ⟨1⟩ (Y₁.d i j)) y₁)
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← p2Map_comp, ← p2Map_comp, g.comm i j]
      · change (p2Map K ⟨0⟩ (Y₂.d i j)) ((p2Map K ⟨0⟩ (g.f i)) u₀) +
            (p2Map K ⟨0⟩ (shiftCast Y₂ hij)) ((p2Map K ⟨0⟩ (g.f (i + 1))) v₀) =
          (p2Map K ⟨0⟩ (g.f j)) ((p2Map K ⟨0⟩ (Y₁.d i j)) u₀ +
            (p2Map K ⟨0⟩ (shiftCast Y₁ hij)) v₀)
        have hd : (p2Map K ⟨0⟩ (Y₂.d i j)) ((p2Map K ⟨0⟩ (g.f i)) u₀) =
            (p2Map K ⟨0⟩ (g.f j)) ((p2Map K ⟨0⟩ (Y₁.d i j)) u₀) := by
          rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← p2Map_comp, ← p2Map_comp, g.comm i j]
        have hsc : (p2Map K ⟨0⟩ (shiftCast Y₂ hij)) ((p2Map K ⟨0⟩ (g.f (i + 1))) v₀) =
            (p2Map K ⟨0⟩ (g.f j)) ((p2Map K ⟨0⟩ (shiftCast Y₁ hij)) v₀) := by
          rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← p2Map_comp, ← p2Map_comp,
            shiftCast_naturality g hij]
        rw [hd, hsc, map_add]
      · change -(p2Map K ⟨0⟩ (Y₂.d (i + 1) (j + 1))) ((p2Map K ⟨0⟩ (g.f (i + 1))) v₀) =
          (p2Map K ⟨0⟩ (g.f (j + 1))) (-(p2Map K ⟨0⟩ (Y₁.d (i + 1) (j + 1))) v₀)
        have hd : (p2Map K ⟨0⟩ (Y₂.d (i + 1) (j + 1))) ((p2Map K ⟨0⟩ (g.f (i + 1))) v₀) =
            (p2Map K ⟨0⟩ (g.f (j + 1))) ((p2Map K ⟨0⟩ (Y₁.d (i + 1) (j + 1))) v₀) := by
          rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← p2Map_comp, ← p2Map_comp, g.comm _ _]
        rw [hd, map_neg]
    · rcases m with ⟨x₀, x₁, ⟨y₂, z₀, z₁⟩⟩
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change -(p2Map K ⟨2⟩ (Y₂.d (i + 1) (j + 1))) ((p2Map K ⟨2⟩ (g.f (i + 1))) y₂) =
          (p2Map K ⟨2⟩ (g.f (j + 1))) (-(p2Map K ⟨2⟩ (Y₁.d (i + 1) (j + 1))) y₂)
        have hd : (p2Map K ⟨2⟩ (Y₂.d (i + 1) (j + 1))) ((p2Map K ⟨2⟩ (g.f (i + 1))) y₂) =
            (p2Map K ⟨2⟩ (g.f (j + 1))) ((p2Map K ⟨2⟩ (Y₁.d (i + 1) (j + 1))) y₂) := by
          rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← p2Map_comp, ← p2Map_comp, g.comm _ _]
        rw [hd, map_neg]
      · change (p2Map K ⟨0⟩ (shiftCast Y₂ hij)) (α2Map K (Y₂.X (i + 1)) ((p2Map K ⟨2⟩ (g.f (i + 1))) y₂)) +
            (p2Map K ⟨0⟩ (Y₂.d i j)) ((p2Map K ⟨0⟩ (g.f i)) z₀) =
          (p2Map K ⟨0⟩ (g.f j)) ((p2Map K ⟨0⟩ (shiftCast Y₁ hij)) (α2Map K (Y₁.X (i + 1)) y₂) +
            (p2Map K ⟨0⟩ (Y₁.d i j)) z₀)
        have hα := LinearMap.congr_fun (α2Map_nat K (g.f (i + 1))) y₂
        simp only [LinearMap.comp_apply] at hα
        have hsc : (p2Map K ⟨0⟩ (shiftCast Y₂ hij)) ((p2Map K ⟨0⟩ (g.f (i + 1))) (α2Map K (Y₁.X (i + 1)) y₂)) =
            (p2Map K ⟨0⟩ (g.f j)) ((p2Map K ⟨0⟩ (shiftCast Y₁ hij)) (α2Map K (Y₁.X (i + 1)) y₂)) := by
          rw [p2Map_comp_apply, p2Map_comp_apply, shiftCast_naturality g hij]
        have hd : (p2Map K ⟨0⟩ (Y₂.d i j)) ((p2Map K ⟨0⟩ (g.f i)) z₀) =
            (p2Map K ⟨0⟩ (g.f j)) ((p2Map K ⟨0⟩ (Y₁.d i j)) z₀) := by
          rw [p2Map_comp_apply, p2Map_comp_apply, g.comm i j]
        rw [← hα, hsc, hd, map_add]
      · change (p2Map K ⟨1⟩ (shiftCast Y₂ hij)) (γ2Map K (Y₂.X (i + 1)) ((p2Map K ⟨2⟩ (g.f (i + 1))) y₂)) +
            (p2Map K ⟨1⟩ (Y₂.d i j)) ((p2Map K ⟨1⟩ (g.f i)) z₁) =
          (p2Map K ⟨1⟩ (g.f j)) ((p2Map K ⟨1⟩ (shiftCast Y₁ hij)) (γ2Map K (Y₁.X (i + 1)) y₂) +
            (p2Map K ⟨1⟩ (Y₁.d i j)) z₁)
        have hγ := LinearMap.congr_fun (γ2Map_nat K (g.f (i + 1))) y₂
        simp only [LinearMap.comp_apply] at hγ
        have hsc : (p2Map K ⟨1⟩ (shiftCast Y₂ hij)) ((p2Map K ⟨1⟩ (g.f (i + 1))) (γ2Map K (Y₁.X (i + 1)) y₂)) =
            (p2Map K ⟨1⟩ (g.f j)) ((p2Map K ⟨1⟩ (shiftCast Y₁ hij)) (γ2Map K (Y₁.X (i + 1)) y₂)) := by
          rw [p2Map_comp_apply, p2Map_comp_apply, shiftCast_naturality g hij]
        have hd : (p2Map K ⟨1⟩ (Y₂.d i j)) ((p2Map K ⟨1⟩ (g.f i)) z₁) =
            (p2Map K ⟨1⟩ (g.f j)) ((p2Map K ⟨1⟩ (Y₁.d i j)) z₁) := by
          rw [p2Map_comp_apply, p2Map_comp_apply, g.comm i j]
        rw [← hγ, hsc, hd, map_add]

private noncomputable def G_ch :
    CochainComplex (ModuleCat.{0} (A2 K)) ℤ ⥤ CochainComplex (ModuleCat.{0} (A1 K)) ℤ where
  obj Y := G_obj K Y
  map g := G_map K g
  map_id Y := by
    refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun m => TriRep.ext ?_ ?_ ?_)
    · change (p2Map K ⟨0⟩ (𝟙 (Y.X n))) m.x0 = m.x0
      rw [p2Map_id, LinearMap.id_apply]
    · rcases m with ⟨x₀, ⟨y₁, u₀, v₀⟩, x₂⟩
      dsimp only [G_map, G_map_f, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        (change (p2Map K _ (𝟙 _)) _ = _; rw [p2Map_id, LinearMap.id_apply]; rfl)
    · rcases m with ⟨x₀, x₁, ⟨y₂, z₀, z₁⟩⟩
      dsimp only [G_map, G_map_f, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        (change (p2Map K _ (𝟙 _)) _ = _; rw [p2Map_id, LinearMap.id_apply]; rfl)
  map_comp f g := by
    refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun m => TriRep.ext ?_ ?_ ?_)
    · change (p2Map K ⟨0⟩ (f.f n ≫ g.f n)) m.x0 =
        (p2Map K ⟨0⟩ (g.f n)) ((p2Map K ⟨0⟩ (f.f n)) m.x0)
      rw [← LinearMap.comp_apply, ← p2Map_comp]
    · rcases m with ⟨x₀, ⟨y₁, u₀, v₀⟩, x₂⟩
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        (change (p2Map K _ (_ ≫ _)) _ = (p2Map K _ _) ((p2Map K _ _) _)
         rw [← LinearMap.comp_apply, ← p2Map_comp])
    · rcases m with ⟨x₀, x₁, ⟨y₂, z₀, z₁⟩⟩
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        (change (p2Map K _ (_ ≫ _)) _ = (p2Map K _ _) ((p2Map K _ _) _)
         rw [← LinearMap.comp_apply, ← p2Map_comp])

private noncomputable def Z_objX (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ) :
    ModuleCat.{0} (A2 K) :=
  let T := V2 K Y ⟨1⟩ n × V2 K Y ⟨2⟩ n × V2 K Y ⟨0⟩ (n - 1) × V2 K Y ⟨1⟩ (n - 1)
  let αZ : V2 K Y ⟨0⟩ n × T →ₗ[K] V2 K Y ⟨0⟩ n := LinearMap.fst K (V2 K Y ⟨0⟩ n) T
  let βZ : V2 K Y ⟨0⟩ n →ₗ[K] V2 K Y ⟨0⟩ n × T :=
    LinearMap.prod 0
      (LinearMap.prod ((γ2Map K (Y.X n)).comp (β2Map K (Y.X n)))
        (LinearMap.prod (β2Map K (Y.X n)) (LinearMap.prod 0 0)))
  let γZ : V2 K Y ⟨0⟩ n × T →ₗ[K] V2 K Y ⟨1⟩ n :=
    (LinearMap.fst K (V2 K Y ⟨1⟩ n) (V2 K Y ⟨2⟩ n × V2 K Y ⟨0⟩ (n - 1) × V2 K Y ⟨1⟩ (n - 1))).comp
      (LinearMap.snd K (V2 K Y ⟨0⟩ n) T)
  mkA2Mod K αZ βZ γZ rfl

private noncomputable def Z_objD_pos (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) : Z_objX K Y i ⟶ Z_objX K Y j :=
  let sc₀ : V2 K Y ⟨0⟩ i →ₗ[K] V2 K Y ⟨0⟩ (j - 1) :=
    p2Map K ⟨0⟩ (shiftCast Y (by omega : i = j - 1))
  let sc₁ : V2 K Y ⟨1⟩ i →ₗ[K] V2 K Y ⟨1⟩ (j - 1) :=
    p2Map K ⟨1⟩ (shiftCast Y (by omega : i = j - 1))
  let d₀ : V2 K Y ⟨0⟩ i →ₗ[K] V2 K Y ⟨0⟩ j := p2Map K ⟨0⟩ (Y.d i j)
  let d₁ : V2 K Y ⟨1⟩ i →ₗ[K] V2 K Y ⟨1⟩ j := p2Map K ⟨1⟩ (Y.d i j)
  let d₂ : V2 K Y ⟨0⟩ i × V2 K Y ⟨1⟩ i × V2 K Y ⟨2⟩ i × V2 K Y ⟨0⟩ (i - 1) × V2 K Y ⟨1⟩ (i - 1) →ₗ[K]
      V2 K Y ⟨0⟩ j × V2 K Y ⟨1⟩ j × V2 K Y ⟨2⟩ j × V2 K Y ⟨0⟩ (j - 1) × V2 K Y ⟨1⟩ (j - 1) :=
    { toFun := fun ⟨w₀, y₁, y₂, z₀, z₁⟩ =>
        (d₀ w₀, d₁ y₁, p2Map K ⟨2⟩ (Y.d i j) y₂,
          sc₀ (w₀ - α2Map K (Y.X i) y₂) - p2Map K ⟨0⟩ (Y.d (i - 1) (j - 1)) z₀,
          sc₁ (y₁ - γ2Map K (Y.X i) y₂) - p2Map K ⟨1⟩ (Y.d (i - 1) (j - 1)) z₁)
      map_add' := fun ⟨a₀, a₁, a₂, b₀, b₁⟩ ⟨a₀', a₁', a₂', b₀', b₁'⟩ =>
        Prod.ext (map_add _ _ _) (Prod.ext (map_add _ _ _) (Prod.ext (map_add _ _ _)
          (Prod.ext (by simp only [Prod.mk_add_mk, map_add, map_sub]; abel)
            (by simp only [Prod.mk_add_mk, map_add, map_sub]; abel))))
      map_smul' := fun r ⟨w₀, y₁, y₂, z₀, z₁⟩ =>
        Prod.ext (map_smul _ _ _) (Prod.ext (map_smul _ _ _) (Prod.ext (map_smul _ _ _)
          (Prod.ext (by simp only [Prod.smul_mk, RingHom.id_apply, map_smul, map_sub, smul_sub])
            (by simp only [Prod.smul_mk, RingHom.id_apply, map_smul, map_sub, smul_sub])))) }
  mkA2Hom K d₀ d₁ d₂ rfl
    (by
      refine LinearMap.ext fun w₀ => Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
      · change d₀ 0 = 0; exact map_zero d₀
      · exact (LinearMap.congr_fun (γ2Map_nat K (Y.d i j)) (β2Map K (Y.X i) w₀)).trans
          (congrArg (γ2Map K (Y.X j)) (LinearMap.congr_fun (β2Map_nat K (Y.d i j)) w₀))
      · exact LinearMap.congr_fun (β2Map_nat K (Y.d i j)) w₀
      · have hαβ := LinearMap.congr_fun (α2Map_comp_β2Map K (Y.X i)) w₀
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hαβ
        change sc₀ (0 - α2Map K (Y.X i) (β2Map K (Y.X i) w₀)) -
          p2Map K ⟨0⟩ (Y.d (i - 1) (j - 1)) 0 = 0
        rw [hαβ, sub_zero, map_zero, map_zero, sub_self]
      · change sc₁ (γ2Map K (Y.X i) (β2Map K (Y.X i) w₀) - γ2Map K (Y.X i) (β2Map K (Y.X i) w₀)) -
          p2Map K ⟨1⟩ (Y.d (i - 1) (j - 1)) 0 = 0
        rw [sub_self, map_zero, map_zero, sub_self])
    rfl

private noncomputable def Z_objD (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (i j : ℤ) :
    Z_objX K Y i ⟶ Z_objX K Y j :=
  if h : i + 1 = j then Z_objD_pos K Y h else 0

private lemma Z_objD_eq (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) {i j : ℤ} (h : i + 1 = j) :
    Z_objD K Y i j = Z_objD_pos K Y h :=
  dif_pos h

private noncomputable def Z_obj (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) :
    CochainComplex (ModuleCat.{0} (A2 K)) ℤ where
  X n := Z_objX K Y n
  d i j := Z_objD K Y i j
  shape i j hij := by dsimp [Z_objD]; exact dif_neg hij
  d_comp_d' i j k hij hjk := by
    change i + 1 = j at hij
    change j + 1 = k at hjk
    rw [Z_objD_eq K Y hij, Z_objD_eq K Y hjk]
    refine ModuleCat.hom_ext (LinearMap.ext fun m => TriRep.ext ?_ ?_ ?_)
    · change (p2Map K ⟨0⟩ (Y.d j k)) ((p2Map K ⟨0⟩ (Y.d i j)) m.x0) = 0
      rw [← LinearMap.comp_apply, ← p2Map_comp, Y.d_comp_d i j k, p2Map_zero, LinearMap.zero_apply]
    · change (p2Map K ⟨1⟩ (Y.d j k)) ((p2Map K ⟨1⟩ (Y.d i j)) m.x1) = 0
      rw [← LinearMap.comp_apply, ← p2Map_comp, Y.d_comp_d i j k, p2Map_zero, LinearMap.zero_apply]
    · rcases m with ⟨x₀, x₁, ⟨w₀, y₁, y₂, z₀, z₁⟩⟩
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
      · change (p2Map K ⟨0⟩ (Y.d j k)) ((p2Map K ⟨0⟩ (Y.d i j)) w₀) = 0
        rw [← LinearMap.comp_apply, ← p2Map_comp, Y.d_comp_d i j k, p2Map_zero, LinearMap.zero_apply]
      · change (p2Map K ⟨1⟩ (Y.d j k)) ((p2Map K ⟨1⟩ (Y.d i j)) y₁) = 0
        rw [← LinearMap.comp_apply, ← p2Map_comp, Y.d_comp_d i j k, p2Map_zero, LinearMap.zero_apply]
      · change (p2Map K ⟨2⟩ (Y.d j k)) ((p2Map K ⟨2⟩ (Y.d i j)) y₂) = 0
        rw [← LinearMap.comp_apply, ← p2Map_comp, Y.d_comp_d i j k, p2Map_zero, LinearMap.zero_apply]
      · change (p2Map K ⟨0⟩ (shiftCast Y (by omega : j = k - 1)))
            ((p2Map K ⟨0⟩ (Y.d i j)) w₀ - α2Map K (Y.X j) ((p2Map K ⟨2⟩ (Y.d i j)) y₂)) -
          (p2Map K ⟨0⟩ (Y.d (j - 1) (k - 1)))
            ((p2Map K ⟨0⟩ (shiftCast Y (by omega : i = j - 1))) (w₀ - α2Map K (Y.X i) y₂) -
              (p2Map K ⟨0⟩ (Y.d (i - 1) (j - 1))) z₀) = 0
        have hα := LinearMap.congr_fun (α2Map_nat K (Y.d i j)) y₂
        simp only [LinearMap.comp_apply] at hα
        have hscd : (p2Map K ⟨0⟩ (shiftCast Y (by omega : j = k - 1))) ((p2Map K ⟨0⟩ (Y.d i j)) (w₀ - α2Map K (Y.X i) y₂)) =
            (p2Map K ⟨0⟩ (Y.d (j - 1) (k - 1))) ((p2Map K ⟨0⟩ (shiftCast Y (by omega : i = j - 1))) (w₀ - α2Map K (Y.X i) y₂)) := by
          rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← p2Map_comp, ← p2Map_comp,
            shiftCast_d Y (by omega : i = j - 1) (by omega : j = k - 1)]
        have hdd : (p2Map K ⟨0⟩ (Y.d (j - 1) (k - 1))) ((p2Map K ⟨0⟩ (Y.d (i - 1) (j - 1))) z₀) = 0 := by
          rw [← LinearMap.comp_apply, ← p2Map_comp, Y.d_comp_d _ _ _, p2Map_zero, LinearMap.zero_apply]
        rw [← hα, ← map_sub, hscd, map_sub (p2Map K ⟨0⟩ (Y.d (j - 1) (k - 1))), hdd, sub_zero, sub_self]
      · change (p2Map K ⟨1⟩ (shiftCast Y (by omega : j = k - 1)))
            ((p2Map K ⟨1⟩ (Y.d i j)) y₁ - γ2Map K (Y.X j) ((p2Map K ⟨2⟩ (Y.d i j)) y₂)) -
          (p2Map K ⟨1⟩ (Y.d (j - 1) (k - 1)))
            ((p2Map K ⟨1⟩ (shiftCast Y (by omega : i = j - 1))) (y₁ - γ2Map K (Y.X i) y₂) -
              (p2Map K ⟨1⟩ (Y.d (i - 1) (j - 1))) z₁) = 0
        have hγ := LinearMap.congr_fun (γ2Map_nat K (Y.d i j)) y₂
        simp only [LinearMap.comp_apply] at hγ
        have hscd : (p2Map K ⟨1⟩ (shiftCast Y (by omega : j = k - 1))) ((p2Map K ⟨1⟩ (Y.d i j)) (y₁ - γ2Map K (Y.X i) y₂)) =
            (p2Map K ⟨1⟩ (Y.d (j - 1) (k - 1))) ((p2Map K ⟨1⟩ (shiftCast Y (by omega : i = j - 1))) (y₁ - γ2Map K (Y.X i) y₂)) := by
          rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← p2Map_comp, ← p2Map_comp,
            shiftCast_d Y (by omega : i = j - 1) (by omega : j = k - 1)]
        have hdd : (p2Map K ⟨1⟩ (Y.d (j - 1) (k - 1))) ((p2Map K ⟨1⟩ (Y.d (i - 1) (j - 1))) z₁) = 0 := by
          rw [← LinearMap.comp_apply, ← p2Map_comp, Y.d_comp_d _ _ _, p2Map_zero, LinearMap.zero_apply]
        rw [← hγ, ← map_sub, hscd, map_sub (p2Map K ⟨1⟩ (Y.d (j - 1) (k - 1))), hdd, sub_zero, sub_self]

private noncomputable def Z_map_f {Y₁ Y₂ : CochainComplex (ModuleCat.{0} (A2 K)) ℤ}
    (g : Y₁ ⟶ Y₂) (n : ℤ) : Z_objX K Y₁ n ⟶ Z_objX K Y₂ n :=
  let g₀ := p2Map K ⟨0⟩ (g.f n)
  let g₁ := p2Map K ⟨1⟩ (g.f n)
  let g₂ : V2 K Y₁ ⟨0⟩ n × V2 K Y₁ ⟨1⟩ n × V2 K Y₁ ⟨2⟩ n × V2 K Y₁ ⟨0⟩ (n - 1) × V2 K Y₁ ⟨1⟩ (n - 1) →ₗ[K]
      V2 K Y₂ ⟨0⟩ n × V2 K Y₂ ⟨1⟩ n × V2 K Y₂ ⟨2⟩ n × V2 K Y₂ ⟨0⟩ (n - 1) × V2 K Y₂ ⟨1⟩ (n - 1) :=
    { toFun := fun ⟨w₀, y₁, y₂, z₀, z₁⟩ =>
        (g₀ w₀, g₁ y₁, p2Map K ⟨2⟩ (g.f n) y₂,
          p2Map K ⟨0⟩ (g.f (n - 1)) z₀, p2Map K ⟨1⟩ (g.f (n - 1)) z₁)
      map_add' := fun ⟨a₀, a₁, a₂, b₀, b₁⟩ ⟨a₀', a₁', a₂', b₀', b₁'⟩ =>
        Prod.ext (map_add _ _ _) (Prod.ext (map_add _ _ _) (Prod.ext (map_add _ _ _)
          (Prod.ext (map_add _ _ _) (map_add _ _ _))))
      map_smul' := fun r ⟨w₀, y₁, y₂, z₀, z₁⟩ =>
        Prod.ext (map_smul _ _ _) (Prod.ext (map_smul _ _ _) (Prod.ext (map_smul _ _ _)
          (Prod.ext (map_smul _ _ _) (map_smul _ _ _)))) }
  mkA2Hom K g₀ g₁ g₂ rfl
    (by
      refine LinearMap.ext fun w₀ => Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
      · change g₀ 0 = 0; exact map_zero g₀
      · exact (LinearMap.congr_fun (γ2Map_nat K (g.f n)) (β2Map K (Y₁.X n) w₀)).trans
          (congrArg (γ2Map K (Y₂.X n)) (LinearMap.congr_fun (β2Map_nat K (g.f n)) w₀))
      · exact LinearMap.congr_fun (β2Map_nat K (g.f n)) w₀
      · change p2Map K ⟨0⟩ (g.f (n - 1)) 0 = 0; exact map_zero _
      · change p2Map K ⟨1⟩ (g.f (n - 1)) 0 = 0; exact map_zero _)
    rfl

private noncomputable def Z_map {Y₁ Y₂ : CochainComplex (ModuleCat.{0} (A2 K)) ℤ} (g : Y₁ ⟶ Y₂) :
    Z_obj K Y₁ ⟶ Z_obj K Y₂ where
  f n := Z_map_f K g n
  comm' i j hij := by
    change i + 1 = j at hij
    dsimp [Z_obj]
    rw [Z_objD_eq K Y₁ hij, Z_objD_eq K Y₂ hij]
    refine ModuleCat.hom_ext (LinearMap.ext fun m => TriRep.ext ?_ ?_ ?_)
    · change (p2Map K ⟨0⟩ (Y₂.d i j)) ((p2Map K ⟨0⟩ (g.f i)) m.x0) =
        (p2Map K ⟨0⟩ (g.f j)) ((p2Map K ⟨0⟩ (Y₁.d i j)) m.x0)
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← p2Map_comp, ← p2Map_comp, g.comm i j]
    · change (p2Map K ⟨1⟩ (Y₂.d i j)) ((p2Map K ⟨1⟩ (g.f i)) m.x1) =
        (p2Map K ⟨1⟩ (g.f j)) ((p2Map K ⟨1⟩ (Y₁.d i j)) m.x1)
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← p2Map_comp, ← p2Map_comp, g.comm i j]
    · rcases m with ⟨x₀, x₁, ⟨w₀, y₁, y₂, z₀, z₁⟩⟩
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
      · change (p2Map K ⟨0⟩ (Y₂.d i j)) ((p2Map K ⟨0⟩ (g.f i)) w₀) =
          (p2Map K ⟨0⟩ (g.f j)) ((p2Map K ⟨0⟩ (Y₁.d i j)) w₀)
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← p2Map_comp, ← p2Map_comp, g.comm i j]
      · change (p2Map K ⟨1⟩ (Y₂.d i j)) ((p2Map K ⟨1⟩ (g.f i)) y₁) =
          (p2Map K ⟨1⟩ (g.f j)) ((p2Map K ⟨1⟩ (Y₁.d i j)) y₁)
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← p2Map_comp, ← p2Map_comp, g.comm i j]
      · change (p2Map K ⟨2⟩ (Y₂.d i j)) ((p2Map K ⟨2⟩ (g.f i)) y₂) =
          (p2Map K ⟨2⟩ (g.f j)) ((p2Map K ⟨2⟩ (Y₁.d i j)) y₂)
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← p2Map_comp, ← p2Map_comp, g.comm i j]
      · change (p2Map K ⟨0⟩ (shiftCast Y₂ (by omega : i = j - 1)))
              ((p2Map K ⟨0⟩ (g.f i)) w₀ - α2Map K (Y₂.X i) ((p2Map K ⟨2⟩ (g.f i)) y₂)) -
            (p2Map K ⟨0⟩ (Y₂.d (i - 1) (j - 1))) ((p2Map K ⟨0⟩ (g.f (i - 1))) z₀) =
          (p2Map K ⟨0⟩ (g.f (j - 1)))
            ((p2Map K ⟨0⟩ (shiftCast Y₁ (by omega : i = j - 1))) (w₀ - α2Map K (Y₁.X i) y₂) -
              (p2Map K ⟨0⟩ (Y₁.d (i - 1) (j - 1))) z₀)
        have hα := LinearMap.congr_fun (α2Map_nat K (g.f i)) y₂
        simp only [LinearMap.comp_apply] at hα
        have hsc : (p2Map K ⟨0⟩ (shiftCast Y₂ (by omega : i = j - 1)))
              ((p2Map K ⟨0⟩ (g.f i)) (w₀ - α2Map K (Y₁.X i) y₂)) =
            (p2Map K ⟨0⟩ (g.f (j - 1)))
              ((p2Map K ⟨0⟩ (shiftCast Y₁ (by omega : i = j - 1))) (w₀ - α2Map K (Y₁.X i) y₂)) := by
          rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← p2Map_comp, ← p2Map_comp,
            shiftCast_naturality g (by omega : i = j - 1)]
        have hd : (p2Map K ⟨0⟩ (Y₂.d (i - 1) (j - 1))) ((p2Map K ⟨0⟩ (g.f (i - 1))) z₀) =
            (p2Map K ⟨0⟩ (g.f (j - 1))) ((p2Map K ⟨0⟩ (Y₁.d (i - 1) (j - 1))) z₀) := by
          rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← p2Map_comp, ← p2Map_comp, g.comm _ _]
        rw [← hα, ← map_sub, hsc, hd, ← map_sub]
      · change (p2Map K ⟨1⟩ (shiftCast Y₂ (by omega : i = j - 1)))
              ((p2Map K ⟨1⟩ (g.f i)) y₁ - γ2Map K (Y₂.X i) ((p2Map K ⟨2⟩ (g.f i)) y₂)) -
            (p2Map K ⟨1⟩ (Y₂.d (i - 1) (j - 1))) ((p2Map K ⟨1⟩ (g.f (i - 1))) z₁) =
          (p2Map K ⟨1⟩ (g.f (j - 1)))
            ((p2Map K ⟨1⟩ (shiftCast Y₁ (by omega : i = j - 1))) (y₁ - γ2Map K (Y₁.X i) y₂) -
              (p2Map K ⟨1⟩ (Y₁.d (i - 1) (j - 1))) z₁)
        have hγ := LinearMap.congr_fun (γ2Map_nat K (g.f i)) y₂
        simp only [LinearMap.comp_apply] at hγ
        have hsc : (p2Map K ⟨1⟩ (shiftCast Y₂ (by omega : i = j - 1)))
              ((p2Map K ⟨1⟩ (g.f i)) (y₁ - γ2Map K (Y₁.X i) y₂)) =
            (p2Map K ⟨1⟩ (g.f (j - 1)))
              ((p2Map K ⟨1⟩ (shiftCast Y₁ (by omega : i = j - 1))) (y₁ - γ2Map K (Y₁.X i) y₂)) := by
          rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← p2Map_comp, ← p2Map_comp,
            shiftCast_naturality g (by omega : i = j - 1)]
        have hd : (p2Map K ⟨1⟩ (Y₂.d (i - 1) (j - 1))) ((p2Map K ⟨1⟩ (g.f (i - 1))) z₁) =
            (p2Map K ⟨1⟩ (g.f (j - 1))) ((p2Map K ⟨1⟩ (Y₁.d (i - 1) (j - 1))) z₁) := by
          rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← p2Map_comp, ← p2Map_comp, g.comm _ _]
        rw [← hγ, ← map_sub, hsc, hd, ← map_sub]

private noncomputable def Z_ch :
    CochainComplex (ModuleCat.{0} (A2 K)) ℤ ⥤ CochainComplex (ModuleCat.{0} (A2 K)) ℤ where
  obj Y := Z_obj K Y
  map g := Z_map K g
  map_id Y := by
    refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun m => TriRep.ext ?_ ?_ ?_)
    · change (p2Map K ⟨0⟩ (𝟙 (Y.X n))) m.x0 = m.x0
      rw [p2Map_id, LinearMap.id_apply]
    · change (p2Map K ⟨1⟩ (𝟙 (Y.X n))) m.x1 = m.x1
      rw [p2Map_id, LinearMap.id_apply]
    · rcases m with ⟨x₀, x₁, ⟨w₀, y₁, y₂, z₀, z₁⟩⟩
      dsimp only [Z_map, Z_map_f, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
        (change (p2Map K _ (𝟙 _)) _ = _; rw [p2Map_id, LinearMap.id_apply]; rfl)
  map_comp f g := by
    refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun m => TriRep.ext ?_ ?_ ?_)
    · change (p2Map K ⟨0⟩ (f.f n ≫ g.f n)) m.x0 =
        (p2Map K ⟨0⟩ (g.f n)) ((p2Map K ⟨0⟩ (f.f n)) m.x0)
      rw [← LinearMap.comp_apply, ← p2Map_comp]
    · change (p2Map K ⟨1⟩ (f.f n ≫ g.f n)) m.x1 =
        (p2Map K ⟨1⟩ (g.f n)) ((p2Map K ⟨1⟩ (f.f n)) m.x1)
      rw [← LinearMap.comp_apply, ← p2Map_comp]
    · rcases m with ⟨x₀, x₁, ⟨w₀, y₁, y₂, z₀, z₁⟩⟩
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
        (change (p2Map K _ (_ ≫ _)) _ = (p2Map K _ _) ((p2Map K _ _) _)
         rw [← LinearMap.comp_apply, ← p2Map_comp])

end DerivedFunctorsCh

section EquivCounitUnit

variable (K : Type) [Field K]

scoped instance : (U1 K).PreservesHomology where

scoped instance : (U2 K).PreservesHomology where

private lemma a1_mul_e1_ne (v : Q1V) (hv : v ≠ ⟨0⟩) : a1Elt K * e1 K v = 0 := by
  change (I1 K).ringCon.mk' (_ * _) = (I1 K).ringCon.mk' 0
  rw [mul_single_ne _ _ _ _ hv.symm]

private lemma b1_mul_e1_ne (v : Q1V) (hv : v ≠ ⟨1⟩) : b1Elt K * e1 K v = 0 := by
  change (I1 K).ringCon.mk' (_ * _) = (I1 K).ringCon.mk' 0
  rw [mul_single_ne _ _ _ _ hv.symm]

private lemma c1_mul_e1_ne (v : Q1V) (hv : v ≠ ⟨0⟩) : c1Elt K * e1 K v = 0 := by
  change (I1 K).ringCon.mk' (_ * _) = (I1 K).ringCon.mk' 0
  rw [mul_single_ne _ _ _ _ hv.symm]

private lemma α2_mul_e2_ne (v : Q2V) (hv : v ≠ ⟨2⟩) : α2Elt K * e2 K v = 0 := by
  change (I2 K).ringCon.mk' (_ * _) = (I2 K).ringCon.mk' 0
  rw [mul_single_ne _ _ _ _ hv.symm]

private lemma β2_mul_e2_ne (v : Q2V) (hv : v ≠ ⟨0⟩) : β2Elt K * e2 K v = 0 := by
  change (I2 K).ringCon.mk' (_ * _) = (I2 K).ringCon.mk' 0
  rw [mul_single_ne _ _ _ _ hv.symm]

private lemma γ2_mul_e2_ne (v : Q2V) (hv : v ≠ ⟨2⟩) : γ2Elt K * e2 K v = 0 := by
  change (I2 K).ringCon.mk' (_ * _) = (I2 K).ringCon.mk' 0
  rw [mul_single_ne _ _ _ _ hv.symm]

private lemma e1_smul_V1 (A : ModuleCat.{0} (A1 K)) (u v : Q1V) (x : (piece1 K u).obj A) :
    e1 K v • (x.1 : A) = if v = u then (x.1 : A) else 0 := by
  obtain ⟨x', hx'⟩ := x.2
  change modAct K A (e1 K v) x.1 = _
  change modAct K A (e1 K u) x' = x.1 at hx'
  rw [← hx', modAct_mul]
  by_cases h : v = u
  · subst h; rw [e1_idem, if_pos rfl]
  · rw [e1_orth K h, if_neg h, modAct_zero]

private lemma e2_smul_V2 (B : ModuleCat.{0} (A2 K)) (u v : Q2V) (y : (piece2 K u).obj B) :
    e2 K v • (y.1 : B) = if v = u then (y.1 : B) else 0 := by
  obtain ⟨y', hy'⟩ := y.2
  change modAct K B (e2 K v) y.1 = _
  change modAct K B (e2 K u) y' = y.1 at hy'
  rw [← hy', modAct_mul]
  by_cases h : v = u
  · subst h; rw [e2_idem, if_pos rfl]
  · rw [e2_orth K h, if_neg h, modAct_zero]

private lemma a1_smul_V1_ne (A : ModuleCat.{0} (A1 K)) {u : Q1V} (hu : u ≠ ⟨0⟩)
    (x : (piece1 K u).obj A) : a1Elt K • (x.1 : A) = 0 := by
  obtain ⟨x', hx'⟩ := x.2
  change modAct K A (a1Elt K) x.1 = 0
  change modAct K A (e1 K u) x' = x.1 at hx'
  rw [← hx', modAct_mul, a1_mul_e1_ne K u hu, modAct_zero]

private lemma b1_smul_V1_ne (A : ModuleCat.{0} (A1 K)) {u : Q1V} (hu : u ≠ ⟨1⟩)
    (x : (piece1 K u).obj A) : b1Elt K • (x.1 : A) = 0 := by
  obtain ⟨x', hx'⟩ := x.2
  change modAct K A (b1Elt K) x.1 = 0
  change modAct K A (e1 K u) x' = x.1 at hx'
  rw [← hx', modAct_mul, b1_mul_e1_ne K u hu, modAct_zero]

private lemma c1_smul_V1_ne (A : ModuleCat.{0} (A1 K)) {u : Q1V} (hu : u ≠ ⟨0⟩)
    (x : (piece1 K u).obj A) : c1Elt K • (x.1 : A) = 0 := by
  obtain ⟨x', hx'⟩ := x.2
  change modAct K A (c1Elt K) x.1 = 0
  change modAct K A (e1 K u) x' = x.1 at hx'
  rw [← hx', modAct_mul, c1_mul_e1_ne K u hu, modAct_zero]

private lemma α2_smul_V2_ne (B : ModuleCat.{0} (A2 K)) {u : Q2V} (hu : u ≠ ⟨2⟩)
    (y : (piece2 K u).obj B) : α2Elt K • (y.1 : B) = 0 := by
  obtain ⟨y', hy'⟩ := y.2
  change modAct K B (α2Elt K) y.1 = 0
  change modAct K B (e2 K u) y' = y.1 at hy'
  rw [← hy', modAct_mul, α2_mul_e2_ne K u hu, modAct_zero]

private lemma β2_smul_V2_ne (B : ModuleCat.{0} (A2 K)) {u : Q2V} (hu : u ≠ ⟨0⟩)
    (y : (piece2 K u).obj B) : β2Elt K • (y.1 : B) = 0 := by
  obtain ⟨y', hy'⟩ := y.2
  change modAct K B (β2Elt K) y.1 = 0
  change modAct K B (e2 K u) y' = y.1 at hy'
  rw [← hy', modAct_mul, β2_mul_e2_ne K u hu, modAct_zero]

private lemma γ2_smul_V2_ne (B : ModuleCat.{0} (A2 K)) {u : Q2V} (hu : u ≠ ⟨2⟩)
    (y : (piece2 K u).obj B) : γ2Elt K • (y.1 : B) = 0 := by
  obtain ⟨y', hy'⟩ := y.2
  change modAct K B (γ2Elt K) y.1 = 0
  change modAct K B (e2 K u) y' = y.1 at hy'
  rw [← hy', modAct_mul, γ2_mul_e2_ne K u hu, modAct_zero]

private lemma mkA1Mod_v0_x12 {M₀ M₁ M₂ : Type}
    [AddCommGroup M₀] [Module K M₀] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (a : M₀ →ₗ[K] M₁) (b : M₁ →ₗ[K] M₂) (c : M₀ →ₗ[K] M₂) (hba : b.comp a = 0)
    (x : (piece1 K ⟨0⟩).obj (mkA1Mod K a b c hba)) :
    x.1.x1 = 0 ∧ x.1.x2 = 0 := by
  obtain ⟨x', hx'⟩ := x.2
  have h0 : x.1 = ⟨x'.x0, 0, 0⟩ := by
    change modAct K (mkA1Mod K a b c hba) (e1 K ⟨0⟩) x' = x.1 at hx'
    rw [← hx']; exact (mkA1Mod_e1 K a b c hba x').1
  exact ⟨congrArg TriRep.x1 h0, congrArg TriRep.x2 h0⟩

private lemma mkA1Mod_v1_x02 {M₀ M₁ M₂ : Type}
    [AddCommGroup M₀] [Module K M₀] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (a : M₀ →ₗ[K] M₁) (b : M₁ →ₗ[K] M₂) (c : M₀ →ₗ[K] M₂) (hba : b.comp a = 0)
    (x : (piece1 K ⟨1⟩).obj (mkA1Mod K a b c hba)) :
    x.1.x0 = 0 ∧ x.1.x2 = 0 := by
  obtain ⟨x', hx'⟩ := x.2
  have h1 : x.1 = ⟨0, x'.x1, 0⟩ := by
    change modAct K (mkA1Mod K a b c hba) (e1 K ⟨1⟩) x' = x.1 at hx'
    rw [← hx']; exact (mkA1Mod_e1 K a b c hba x').2.1
  exact ⟨congrArg TriRep.x0 h1, congrArg TriRep.x2 h1⟩

private lemma mkA1Mod_v2_x01 {M₀ M₁ M₂ : Type}
    [AddCommGroup M₀] [Module K M₀] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (a : M₀ →ₗ[K] M₁) (b : M₁ →ₗ[K] M₂) (c : M₀ →ₗ[K] M₂) (hba : b.comp a = 0)
    (x : (piece1 K ⟨2⟩).obj (mkA1Mod K a b c hba)) :
    x.1.x0 = 0 ∧ x.1.x1 = 0 := by
  obtain ⟨x', hx'⟩ := x.2
  have h2 : x.1 = ⟨0, 0, x'.x2⟩ := by
    change modAct K (mkA1Mod K a b c hba) (e1 K ⟨2⟩) x' = x.1 at hx'
    rw [← hx']; exact (mkA1Mod_e1 K a b c hba x').2.2
  exact ⟨congrArg TriRep.x0 h2, congrArg TriRep.x1 h2⟩

private lemma mkA2Mod_v0_x12 {M₀ M₁ M₂ : Type}
    [AddCommGroup M₀] [Module K M₀] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (α : M₂ →ₗ[K] M₀) (β : M₀ →ₗ[K] M₂) (γ : M₂ →ₗ[K] M₁) (hαβ : α.comp β = 0)
    (y : (piece2 K ⟨0⟩).obj (mkA2Mod K α β γ hαβ)) :
    y.1.x1 = 0 ∧ y.1.x2 = 0 := by
  obtain ⟨y', hy'⟩ := y.2
  have h0 : y.1 = ⟨y'.x0, 0, 0⟩ := by
    change modAct K (mkA2Mod K α β γ hαβ) (e2 K ⟨0⟩) y' = y.1 at hy'
    rw [← hy']; exact (mkA2Mod_e2 K α β γ hαβ y').1
  exact ⟨congrArg TriRep.x1 h0, congrArg TriRep.x2 h0⟩

private lemma mkA2Mod_v1_x02 {M₀ M₁ M₂ : Type}
    [AddCommGroup M₀] [Module K M₀] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (α : M₂ →ₗ[K] M₀) (β : M₀ →ₗ[K] M₂) (γ : M₂ →ₗ[K] M₁) (hαβ : α.comp β = 0)
    (y : (piece2 K ⟨1⟩).obj (mkA2Mod K α β γ hαβ)) :
    y.1.x0 = 0 ∧ y.1.x2 = 0 := by
  obtain ⟨y', hy'⟩ := y.2
  have h1 : y.1 = ⟨0, y'.x1, 0⟩ := by
    change modAct K (mkA2Mod K α β γ hαβ) (e2 K ⟨1⟩) y' = y.1 at hy'
    rw [← hy']; exact (mkA2Mod_e2 K α β γ hαβ y').2.1
  exact ⟨congrArg TriRep.x0 h1, congrArg TriRep.x2 h1⟩

private lemma mkA2Mod_v2_x01 {M₀ M₁ M₂ : Type}
    [AddCommGroup M₀] [Module K M₀] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (α : M₂ →ₗ[K] M₀) (β : M₀ →ₗ[K] M₂) (γ : M₂ →ₗ[K] M₁) (hαβ : α.comp β = 0)
    (y : (piece2 K ⟨2⟩).obj (mkA2Mod K α β γ hαβ)) :
    y.1.x0 = 0 ∧ y.1.x1 = 0 := by
  obtain ⟨y', hy'⟩ := y.2
  have h2 : y.1 = ⟨0, 0, y'.x2⟩ := by
    change modAct K (mkA2Mod K α β γ hαβ) (e2 K ⟨2⟩) y' = y.1 at hy'
    rw [← hy']; exact (mkA2Mod_e2 K α β γ hαβ y').2.2
  exact ⟨congrArg TriRep.x0 h2, congrArg TriRep.x1 h2⟩

private lemma proj1_incl1_v0 (A : ModuleCat.{0} (A1 K))
    (x₀ : (piece1 K ⟨0⟩).obj A) (x₁ : (piece1 K ⟨1⟩).obj A) (x₂ : (piece1 K ⟨2⟩).obj A) :
    (proj1 K ⟨0⟩).app A ((x₀.1 : A) + x₁.1 + x₂.1) = x₀ := by
  apply Subtype.ext
  change e1 K ⟨0⟩ • ((x₀.1 : A) + x₁.1 + x₂.1) = x₀.1
  rw [smul_add, smul_add, e1_smul_V1, e1_smul_V1, e1_smul_V1]
  simp

private lemma proj1_incl1_v1 (A : ModuleCat.{0} (A1 K))
    (x₀ : (piece1 K ⟨0⟩).obj A) (x₁ : (piece1 K ⟨1⟩).obj A) (x₂ : (piece1 K ⟨2⟩).obj A) :
    (proj1 K ⟨1⟩).app A ((x₀.1 : A) + x₁.1 + x₂.1) = x₁ := by
  apply Subtype.ext
  change e1 K ⟨1⟩ • ((x₀.1 : A) + x₁.1 + x₂.1) = x₁.1
  rw [smul_add, smul_add, e1_smul_V1, e1_smul_V1, e1_smul_V1]
  simp

private lemma proj1_incl1_v2 (A : ModuleCat.{0} (A1 K))
    (x₀ : (piece1 K ⟨0⟩).obj A) (x₁ : (piece1 K ⟨1⟩).obj A) (x₂ : (piece1 K ⟨2⟩).obj A) :
    (proj1 K ⟨2⟩).app A ((x₀.1 : A) + x₁.1 + x₂.1) = x₂ := by
  apply Subtype.ext
  change e1 K ⟨2⟩ • ((x₀.1 : A) + x₁.1 + x₂.1) = x₂.1
  rw [smul_add, smul_add, e1_smul_V1, e1_smul_V1, e1_smul_V1]
  simp

private lemma proj2_incl2_v0 (B : ModuleCat.{0} (A2 K))
    (y₀ : (piece2 K ⟨0⟩).obj B) (y₁ : (piece2 K ⟨1⟩).obj B) (y₂ : (piece2 K ⟨2⟩).obj B) :
    (proj2 K ⟨0⟩).app B ((y₀.1 : B) + y₁.1 + y₂.1) = y₀ := by
  apply Subtype.ext
  change e2 K ⟨0⟩ • ((y₀.1 : B) + y₁.1 + y₂.1) = y₀.1
  rw [smul_add, smul_add, e2_smul_V2, e2_smul_V2, e2_smul_V2]
  simp

private lemma proj2_incl2_v1 (B : ModuleCat.{0} (A2 K))
    (y₀ : (piece2 K ⟨0⟩).obj B) (y₁ : (piece2 K ⟨1⟩).obj B) (y₂ : (piece2 K ⟨2⟩).obj B) :
    (proj2 K ⟨1⟩).app B ((y₀.1 : B) + y₁.1 + y₂.1) = y₁ := by
  apply Subtype.ext
  change e2 K ⟨1⟩ • ((y₀.1 : B) + y₁.1 + y₂.1) = y₁.1
  rw [smul_add, smul_add, e2_smul_V2, e2_smul_V2, e2_smul_V2]
  simp

private lemma proj2_incl2_v2 (B : ModuleCat.{0} (A2 K))
    (y₀ : (piece2 K ⟨0⟩).obj B) (y₁ : (piece2 K ⟨1⟩).obj B) (y₂ : (piece2 K ⟨2⟩).obj B) :
    (proj2 K ⟨2⟩).app B ((y₀.1 : B) + y₁.1 + y₂.1) = y₂ := by
  apply Subtype.ext
  change e2 K ⟨2⟩ • ((y₀.1 : B) + y₁.1 + y₂.1) = y₂.1
  rw [smul_add, smul_add, e2_smul_V2, e2_smul_V2, e2_smul_V2]
  simp

private lemma F_objD_pos_apply (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) (m : F_objX K X i) :
    F_objD_pos K X h m =
      ⟨p1Map K ⟨0⟩ (X.d i j) m.x0,
       p1Map K ⟨1⟩ (X.d i j) m.x1,
       (p1Map K ⟨0⟩ (X.d i j) m.x2.1,
        p1Map K ⟨1⟩ (X.d i j) m.x2.2.1,
        p1Map K ⟨2⟩ (shiftCast X (by omega : i = j - 1))
          (c1Map K (X.X i) m.x2.1 + b1Map K (X.X i) m.x2.2.1) -
          p1Map K ⟨2⟩ (X.d (i - 1) (j - 1)) m.x2.2.2)⟩ := rfl

private lemma G_objD_pos_apply (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) (m : G_objX K Y i) :
    G_objD_pos K Y h m =
      ⟨p2Map K ⟨0⟩ (Y.d i j) m.x0,
       (p2Map K ⟨1⟩ (Y.d i j) m.x1.1,
        p2Map K ⟨0⟩ (Y.d i j) m.x1.2.1 + p2Map K ⟨0⟩ (shiftCast Y h) m.x1.2.2,
        -(p2Map K ⟨0⟩ (Y.d (i + 1) (j + 1)) m.x1.2.2)),
       (-(p2Map K ⟨2⟩ (Y.d (i + 1) (j + 1)) m.x2.1),
        p2Map K ⟨0⟩ (shiftCast Y h) (α2Map K (Y.X (i + 1)) m.x2.1) + p2Map K ⟨0⟩ (Y.d i j) m.x2.2.1,
        p2Map K ⟨1⟩ (shiftCast Y h) (γ2Map K (Y.X (i + 1)) m.x2.1) + p2Map K ⟨1⟩ (Y.d i j) m.x2.2.2)⟩ := rfl

private lemma F_obj_shiftCast_apply (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ)
    {i j : ℤ} (h : i = j) (m : F_objX K X i) :
    (shiftCast (F_obj K X) h) m =
      ⟨p1Map K ⟨0⟩ (shiftCast X h) m.x0,
       p1Map K ⟨1⟩ (shiftCast X h) m.x1,
       (p1Map K ⟨0⟩ (shiftCast X h) m.x2.1,
        p1Map K ⟨1⟩ (shiftCast X h) m.x2.2.1,
        p1Map K ⟨2⟩ (shiftCast X (congrArg (· - 1) h)) m.x2.2.2)⟩ := by
  subst h
  refine TriRep.ext ?_ ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    (simp [shiftCast_rfl, p1Map_id]; rfl)

private lemma G_obj_shiftCast_apply (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i = j) (m : G_objX K Y i) :
    (shiftCast (G_obj K Y) h) m =
      ⟨p2Map K ⟨0⟩ (shiftCast Y h) m.x0,
       (p2Map K ⟨1⟩ (shiftCast Y h) m.x1.1,
        p2Map K ⟨0⟩ (shiftCast Y h) m.x1.2.1,
        p2Map K ⟨0⟩ (shiftCast Y (congrArg (· + 1) h)) m.x1.2.2),
       (p2Map K ⟨2⟩ (shiftCast Y (congrArg (· + 1) h)) m.x2.1,
        p2Map K ⟨0⟩ (shiftCast Y h) m.x2.2.1,
        p2Map K ⟨1⟩ (shiftCast Y h) m.x2.2.2)⟩ := by
  subst h
  refine TriRep.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    (simp [shiftCast_rfl, p2Map_id]; rfl)

private lemma Z_obj_shiftCast_apply (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i = j) (m : Z_objX K Y i) :
    (shiftCast (Z_obj K Y) h) m =
      ⟨p2Map K ⟨0⟩ (shiftCast Y h) m.x0,
       p2Map K ⟨1⟩ (shiftCast Y h) m.x1,
       (p2Map K ⟨0⟩ (shiftCast Y h) m.x2.1,
        p2Map K ⟨1⟩ (shiftCast Y h) m.x2.2.1,
        p2Map K ⟨2⟩ (shiftCast Y h) m.x2.2.2.1,
        p2Map K ⟨0⟩ (shiftCast Y (congrArg (· - 1) h)) m.x2.2.2.2.1,
        p2Map K ⟨1⟩ (shiftCast Y (congrArg (· - 1) h)) m.x2.2.2.2.2)⟩ := by
  subst h
  refine TriRep.ext ?_ ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))) <;>
    (simp [shiftCast_rfl, p2Map_id]; rfl)

private lemma G_objD_pos_x0 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) (m : G_objX K Y i) :
    (G_objD_pos K Y h m).x0 = p2Map K ⟨0⟩ (Y.d i j) m.x0 := rfl

private lemma G_objD_pos_x1 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) (m : G_objX K Y i) :
    (G_objD_pos K Y h m).x1 =
      (p2Map K ⟨1⟩ (Y.d i j) m.x1.1,
       p2Map K ⟨0⟩ (Y.d i j) m.x1.2.1 + p2Map K ⟨0⟩ (shiftCast Y h) m.x1.2.2,
       -(p2Map K ⟨0⟩ (Y.d (i + 1) (j + 1)) m.x1.2.2)) := rfl

private lemma G_objD_pos_x2 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) (m : G_objX K Y i) :
    (G_objD_pos K Y h m).x2 =
      (-(p2Map K ⟨2⟩ (Y.d (i + 1) (j + 1)) m.x2.1),
       p2Map K ⟨0⟩ (shiftCast Y h) (α2Map K (Y.X (i + 1)) m.x2.1) + p2Map K ⟨0⟩ (Y.d i j) m.x2.2.1,
       p2Map K ⟨1⟩ (shiftCast Y h) (γ2Map K (Y.X (i + 1)) m.x2.1) + p2Map K ⟨1⟩ (Y.d i j) m.x2.2.2) := rfl

private lemma G_map_f_x0 {Y₁ Y₂ : CochainComplex (ModuleCat.{0} (A2 K)) ℤ}
    (g : Y₁ ⟶ Y₂) (n : ℤ) (m : G_objX K Y₁ n) :
    (G_map_f K g n m).x0 = p2Map K ⟨0⟩ (g.f n) m.x0 := rfl

private lemma G_map_f_x1 {Y₁ Y₂ : CochainComplex (ModuleCat.{0} (A2 K)) ℤ}
    (g : Y₁ ⟶ Y₂) (n : ℤ) (m : G_objX K Y₁ n) :
    (G_map_f K g n m).x1 =
      (p2Map K ⟨1⟩ (g.f n) m.x1.1, p2Map K ⟨0⟩ (g.f n) m.x1.2.1, p2Map K ⟨0⟩ (g.f (n + 1)) m.x1.2.2) := rfl

private lemma G_map_f_x2 {Y₁ Y₂ : CochainComplex (ModuleCat.{0} (A2 K)) ℤ}
    (g : Y₁ ⟶ Y₂) (n : ℤ) (m : G_objX K Y₁ n) :
    (G_map_f K g n m).x2 =
      (p2Map K ⟨2⟩ (g.f (n + 1)) m.x2.1, p2Map K ⟨0⟩ (g.f n) m.x2.2.1, p2Map K ⟨1⟩ (g.f n) m.x2.2.2) := rfl

private lemma F_objX_smul_k (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (n : ℤ)
    (k : K) (m : F_objX K X n) :
    modAct K (F_objX K X n) (algebraMap K (A2 K) k) m = ⟨k • m.x0, k • m.x1, k • m.x2⟩ :=
  mkA2Mod_smul_k K _ _ _ _ k m

private lemma G_objX_smul_k (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (k : K) (m : G_objX K Y n) :
    modAct K (G_objX K Y n) (algebraMap K (A1 K) k) m = ⟨k • m.x0, k • m.x1, k • m.x2⟩ :=
  mkA1Mod_smul_k K _ _ _ _ k m

private lemma G_objX_e1 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ) (m : G_objX K Y n) :
    modAct K (G_objX K Y n) (e1 K ⟨0⟩) m = ⟨m.x0, 0, 0⟩ ∧
      modAct K (G_objX K Y n) (e1 K ⟨1⟩) m = ⟨0, m.x1, 0⟩ ∧
      modAct K (G_objX K Y n) (e1 K ⟨2⟩) m = ⟨0, 0, m.x2⟩ :=
  mkA1Mod_e1 K _ _ _ _ m

private lemma G_objX_arrows (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ) (m : G_objX K Y n) :
    modAct K (G_objX K Y n) (a1Elt K) m =
        ⟨0, (γ2Map K (Y.X n) (β2Map K (Y.X n) m.x0), -m.x0, 0), 0⟩ ∧
      modAct K (G_objX K Y n) (b1Elt K) m =
        ⟨0, 0, (β2Map K (Y.X (n + 1)) m.x1.2.2, 0, m.x1.1 + γ2Map K (Y.X n) (β2Map K (Y.X n) m.x1.2.1))⟩ ∧
      modAct K (G_objX K Y n) (c1Elt K) m = ⟨0, 0, (0, m.x0, 0)⟩ :=
  mkA1Mod_arrows K _ _ _ _ m

private lemma F_objX_arrows (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (n : ℤ) (m : F_objX K X n) :
    modAct K (F_objX K X n) (α2Elt K) m = ⟨m.x2.1, 0, 0⟩ ∧
      modAct K (F_objX K X n) (β2Elt K) m = ⟨0, 0, (0, a1Map K (X.X n) m.x0, 0)⟩ ∧
      modAct K (F_objX K X n) (γ2Elt K) m = ⟨0, m.x2.2.1, 0⟩ :=
  mkA2Mod_arrows K _ _ _ _ m

private lemma Z_objX_smul_k (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (k : K) (m : Z_objX K Y n) :
    modAct K (Z_objX K Y n) (algebraMap K (A2 K) k) m = ⟨k • m.x0, k • m.x1, k • m.x2⟩ :=
  mkA2Mod_smul_k K _ _ _ _ k m

private noncomputable def projTri1_0 {M₀ M₁ M₂ : Type}
    [AddCommGroup M₀] [Module K M₀] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    {a : M₀ →ₗ[K] M₁} {b : M₁ →ₗ[K] M₂} {c : M₀ →ₗ[K] M₂} {hba : b.comp a = 0} :
    (U1 K).obj (mkA1Mod K a b c hba) →ₗ[K] M₀ where
  toFun m := m.x0
  map_add' _ _ := rfl
  map_smul' r m := congrArg TriRep.x0 (mkA1Mod_smul_k K a b c hba r m)

private noncomputable def projTri1_1 {M₀ M₁ M₂ : Type}
    [AddCommGroup M₀] [Module K M₀] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    {a : M₀ →ₗ[K] M₁} {b : M₁ →ₗ[K] M₂} {c : M₀ →ₗ[K] M₂} {hba : b.comp a = 0} :
    (U1 K).obj (mkA1Mod K a b c hba) →ₗ[K] M₁ where
  toFun m := m.x1
  map_add' _ _ := rfl
  map_smul' r m := congrArg TriRep.x1 (mkA1Mod_smul_k K a b c hba r m)

private noncomputable def projTri1_2 {M₀ M₁ M₂ : Type}
    [AddCommGroup M₀] [Module K M₀] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    {a : M₀ →ₗ[K] M₁} {b : M₁ →ₗ[K] M₂} {c : M₀ →ₗ[K] M₂} {hba : b.comp a = 0} :
    (U1 K).obj (mkA1Mod K a b c hba) →ₗ[K] M₂ where
  toFun m := m.x2
  map_add' _ _ := rfl
  map_smul' r m := congrArg TriRep.x2 (mkA1Mod_smul_k K a b c hba r m)

private noncomputable def projTri2_0 {M₀ M₁ M₂ : Type}
    [AddCommGroup M₀] [Module K M₀] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    {α : M₂ →ₗ[K] M₀} {β : M₀ →ₗ[K] M₂} {γ : M₂ →ₗ[K] M₁} {hαβ : α.comp β = 0} :
    (U2 K).obj (mkA2Mod K α β γ hαβ) →ₗ[K] M₀ where
  toFun m := m.x0
  map_add' _ _ := rfl
  map_smul' r m := congrArg TriRep.x0 (mkA2Mod_smul_k K α β γ hαβ r m)

private noncomputable def projTri2_1 {M₀ M₁ M₂ : Type}
    [AddCommGroup M₀] [Module K M₀] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    {α : M₂ →ₗ[K] M₀} {β : M₀ →ₗ[K] M₂} {γ : M₂ →ₗ[K] M₁} {hαβ : α.comp β = 0} :
    (U2 K).obj (mkA2Mod K α β γ hαβ) →ₗ[K] M₁ where
  toFun m := m.x1
  map_add' _ _ := rfl
  map_smul' r m := congrArg TriRep.x1 (mkA2Mod_smul_k K α β γ hαβ r m)

private noncomputable def projTri2_2 {M₀ M₁ M₂ : Type}
    [AddCommGroup M₀] [Module K M₀] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    {α : M₂ →ₗ[K] M₀} {β : M₀ →ₗ[K] M₂} {γ : M₂ →ₗ[K] M₁} {hαβ : α.comp β = 0} :
    (U2 K).obj (mkA2Mod K α β γ hαβ) →ₗ[K] M₂ where
  toFun m := m.x2
  map_add' _ _ := rfl
  map_smul' r m := congrArg TriRep.x2 (mkA2Mod_smul_k K α β γ hαβ r m)

private noncomputable def mkTriRepHom1
    {P0 P1 P2 Q0 Q1 Q2 : Type}
    [AddCommGroup P0] [Module K P0] [AddCommGroup P1] [Module K P1] [AddCommGroup P2] [Module K P2]
    [AddCommGroup Q0] [Module K Q0] [AddCommGroup Q1] [Module K Q1] [AddCommGroup Q2] [Module K Q2]
    {aP : P0 →ₗ[K] P1} {bP : P1 →ₗ[K] P2} {cP : P0 →ₗ[K] P2} {hbaP : bP.comp aP = 0}
    {aQ : Q0 →ₗ[K] Q1} {bQ : Q1 →ₗ[K] Q2} {cQ : Q0 →ₗ[K] Q2} {hbaQ : bQ.comp aQ = 0}
    (f0 : (U1 K).obj (mkA1Mod K aP bP cP hbaP) →ₗ[K] Q0)
    (f1 : (U1 K).obj (mkA1Mod K aP bP cP hbaP) →ₗ[K] Q1)
    (f2 : (U1 K).obj (mkA1Mod K aP bP cP hbaP) →ₗ[K] Q2) :
    (U1 K).obj (mkA1Mod K aP bP cP hbaP) ⟶ (U1 K).obj (mkA1Mod K aQ bQ cQ hbaQ) :=
  ModuleCat.ofHom
    (X := (U1 K).obj (mkA1Mod K aP bP cP hbaP))
    (Y := (U1 K).obj (mkA1Mod K aQ bQ cQ hbaQ))
    { toFun := fun m => ⟨f0 m, f1 m, f2 m⟩
      map_add' := fun x y => by
        change (⟨f0 (x + y), f1 (x + y), f2 (x + y)⟩ : TriRep Q0 Q1 Q2) =
          ⟨f0 x + f0 y, f1 x + f1 y, f2 x + f2 y⟩
        exact TriRep.ext (map_add f0 x y) (map_add f1 x y) (map_add f2 x y)
      map_smul' := fun r m => by
        dsimp only [RingHom.id_apply]
        change (⟨f0 (r • m), f1 (r • m), f2 (r • m)⟩ : TriRep Q0 Q1 Q2) =
          modAct K (mkA1Mod K aQ bQ cQ hbaQ) (algebraMap K (A1 K) r) ⟨f0 m, f1 m, f2 m⟩
        rw [mkA1Mod_smul_k]
        exact TriRep.ext (map_smul f0 r m) (map_smul f1 r m) (map_smul f2 r m) }

private noncomputable def mkTriRepHom2
    {P0 P1 P2 Q0 Q1 Q2 : Type}
    [AddCommGroup P0] [Module K P0] [AddCommGroup P1] [Module K P1] [AddCommGroup P2] [Module K P2]
    [AddCommGroup Q0] [Module K Q0] [AddCommGroup Q1] [Module K Q1] [AddCommGroup Q2] [Module K Q2]
    {αP : P2 →ₗ[K] P0} {βP : P0 →ₗ[K] P2} {γP : P2 →ₗ[K] P1} {hαβP : αP.comp βP = 0}
    {αQ : Q2 →ₗ[K] Q0} {βQ : Q0 →ₗ[K] Q2} {γQ : Q2 →ₗ[K] Q1} {hαβQ : αQ.comp βQ = 0}
    (f0 : (U2 K).obj (mkA2Mod K αP βP γP hαβP) →ₗ[K] Q0)
    (f1 : (U2 K).obj (mkA2Mod K αP βP γP hαβP) →ₗ[K] Q1)
    (f2 : (U2 K).obj (mkA2Mod K αP βP γP hαβP) →ₗ[K] Q2) :
    (U2 K).obj (mkA2Mod K αP βP γP hαβP) ⟶ (U2 K).obj (mkA2Mod K αQ βQ γQ hαβQ) :=
  ModuleCat.ofHom
    (X := (U2 K).obj (mkA2Mod K αP βP γP hαβP))
    (Y := (U2 K).obj (mkA2Mod K αQ βQ γQ hαβQ))
    { toFun := fun m => ⟨f0 m, f1 m, f2 m⟩
      map_add' := fun x y => by
        change (⟨f0 (x + y), f1 (x + y), f2 (x + y)⟩ : TriRep Q0 Q1 Q2) =
          ⟨f0 x + f0 y, f1 x + f1 y, f2 x + f2 y⟩
        exact TriRep.ext (map_add f0 x y) (map_add f1 x y) (map_add f2 x y)
      map_smul' := fun r m => by
        dsimp only [RingHom.id_apply]
        change (⟨f0 (r • m), f1 (r • m), f2 (r • m)⟩ : TriRep Q0 Q1 Q2) =
          modAct K (mkA2Mod K αQ βQ γQ hαβQ) (algebraMap K (A2 K) r) ⟨f0 m, f1 m, f2 m⟩
        rw [mkA2Mod_smul_k]
        exact TriRep.ext (map_smul f0 r m) (map_smul f1 r m) (map_smul f2 r m) }

private noncomputable def mkF0 (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (n : ℤ) :
    V1 K X ⟨0⟩ n →ₗ[K] V2 K (F_obj K X) ⟨0⟩ n where
  toFun u := ⟨TriRep.mk u 0 0, ⟨TriRep.mk u 0 0, (mkA2Mod_e2 K _ _ _ _ (TriRep.mk u 0 0)).1⟩⟩
  map_add' _ _ := Subtype.ext (TriRep.ext rfl (add_zero _).symm (add_zero _).symm)
  map_smul' r u := by
    apply Subtype.ext
    refine .trans ?_ (F_objX_smul_k K X n r _).symm
    exact TriRep.ext rfl (smul_zero r).symm (smul_zero r).symm

private noncomputable def mkF1 (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (n : ℤ) :
    V1 K X ⟨1⟩ n →ₗ[K] V2 K (F_obj K X) ⟨1⟩ n where
  toFun u := ⟨TriRep.mk 0 u 0, ⟨TriRep.mk 0 u 0, (mkA2Mod_e2 K _ _ _ _ (TriRep.mk 0 u 0)).2.1⟩⟩
  map_add' _ _ := Subtype.ext (TriRep.ext (add_zero _).symm rfl (add_zero _).symm)
  map_smul' r u := by
    apply Subtype.ext
    refine .trans ?_ (F_objX_smul_k K X n r _).symm
    exact TriRep.ext (smul_zero r).symm rfl (smul_zero r).symm

private noncomputable def mkF2 (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (n : ℤ) :
    V1 K X ⟨0⟩ n × V1 K X ⟨1⟩ n × V1 K X ⟨2⟩ (n - 1) →ₗ[K] V2 K (F_obj K X) ⟨2⟩ n where
  toFun u := ⟨TriRep.mk 0 0 u, ⟨TriRep.mk 0 0 u, (mkA2Mod_e2 K _ _ _ _ (TriRep.mk 0 0 u)).2.2⟩⟩
  map_add' _ _ := Subtype.ext (TriRep.ext (add_zero _).symm (add_zero _).symm rfl)
  map_smul' r u := by
    apply Subtype.ext
    refine .trans ?_ (F_objX_smul_k K X n r _).symm
    exact TriRep.ext (smul_zero r).symm (smul_zero r).symm rfl

private noncomputable def mkG0 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ) :
    V2 K Y ⟨0⟩ n →ₗ[K] V1 K (G_obj K Y) ⟨0⟩ n where
  toFun y := ⟨TriRep.mk y 0 0, ⟨TriRep.mk y 0 0, (mkA1Mod_e1 K _ _ _ _ (TriRep.mk y 0 0)).1⟩⟩
  map_add' _ _ := Subtype.ext (TriRep.ext rfl (add_zero _).symm (add_zero _).symm)
  map_smul' r y := by
    apply Subtype.ext
    refine .trans ?_ (G_objX_smul_k K Y n r _).symm
    exact TriRep.ext rfl (smul_zero r).symm (smul_zero r).symm

private noncomputable def mkG1 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ) :
    V2 K Y ⟨1⟩ n × V2 K Y ⟨0⟩ n × V2 K Y ⟨0⟩ (n + 1) →ₗ[K] V1 K (G_obj K Y) ⟨1⟩ n where
  toFun y := ⟨TriRep.mk 0 y 0, ⟨TriRep.mk 0 y 0, (mkA1Mod_e1 K _ _ _ _ (TriRep.mk 0 y 0)).2.1⟩⟩
  map_add' _ _ := Subtype.ext (TriRep.ext (add_zero _).symm rfl (add_zero _).symm)
  map_smul' r y := by
    apply Subtype.ext
    refine .trans ?_ (G_objX_smul_k K Y n r _).symm
    exact TriRep.ext (smul_zero r).symm rfl (smul_zero r).symm

private noncomputable def mkG2 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ) :
    V2 K Y ⟨2⟩ (n + 1) × V2 K Y ⟨0⟩ n × V2 K Y ⟨1⟩ n →ₗ[K] V1 K (G_obj K Y) ⟨2⟩ n where
  toFun y := ⟨TriRep.mk 0 0 y, ⟨TriRep.mk 0 0 y, (mkA1Mod_e1 K _ _ _ _ (TriRep.mk 0 0 y)).2.2⟩⟩
  map_add' _ _ := Subtype.ext (TriRep.ext (add_zero _).symm (add_zero _).symm rfl)
  map_smul' r y := by
    apply Subtype.ext
    refine .trans ?_ (G_objX_smul_k K Y n r _).symm
    exact TriRep.ext (smul_zero r).symm (smul_zero r).symm rfl

private noncomputable def unF0 (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (n : ℤ) :
    V2 K (F_obj K X) ⟨0⟩ n →ₗ[K] V1 K X ⟨0⟩ n where
  toFun v := v.1.x0
  map_add' _ _ := rfl
  map_smul' r v := congrArg TriRep.x0 (F_objX_smul_k K X n r v.1)

private noncomputable def unF1 (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (n : ℤ) :
    V2 K (F_obj K X) ⟨1⟩ n →ₗ[K] V1 K X ⟨1⟩ n where
  toFun v := v.1.x1
  map_add' _ _ := rfl
  map_smul' r v := congrArg TriRep.x1 (F_objX_smul_k K X n r v.1)

private noncomputable def unF2 (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (n : ℤ) :
    V2 K (F_obj K X) ⟨2⟩ n →ₗ[K] V1 K X ⟨0⟩ n × V1 K X ⟨1⟩ n × V1 K X ⟨2⟩ (n - 1) where
  toFun v := v.1.x2
  map_add' _ _ := rfl
  map_smul' r v := congrArg TriRep.x2 (F_objX_smul_k K X n r v.1)

private noncomputable def unG0 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ) :
    V1 K (G_obj K Y) ⟨0⟩ n →ₗ[K] V2 K Y ⟨0⟩ n where
  toFun v := v.1.x0
  map_add' _ _ := rfl
  map_smul' r v := congrArg TriRep.x0 (G_objX_smul_k K Y n r v.1)

private noncomputable def unG1 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ) :
    V1 K (G_obj K Y) ⟨1⟩ n →ₗ[K] V2 K Y ⟨1⟩ n × V2 K Y ⟨0⟩ n × V2 K Y ⟨0⟩ (n + 1) where
  toFun v := v.1.x1
  map_add' _ _ := rfl
  map_smul' r v := congrArg TriRep.x1 (G_objX_smul_k K Y n r v.1)

private noncomputable def unG2 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ) :
    V1 K (G_obj K Y) ⟨2⟩ n →ₗ[K] V2 K Y ⟨2⟩ (n + 1) × V2 K Y ⟨0⟩ n × V2 K Y ⟨1⟩ n where
  toFun v := v.1.x2
  map_add' _ _ := rfl
  map_smul' r v := congrArg TriRep.x2 (G_objX_smul_k K Y n r v.1)

private noncomputable def val1X {A : ModuleCat.{0} (A1 K)} (v : Q1V) : (piece1 K v).obj A →+ A where
  toFun u := u.1
  map_zero' := rfl
  map_add' _ _ := rfl

private noncomputable def val2Y {B : ModuleCat.{0} (A2 K)} (v : Q2V) : (piece2 K v).obj B →+ B where
  toFun u := u.1
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma val1X_p1Map {A B : ModuleCat.{0} (A1 K)} (v : Q1V) (f : A ⟶ B)
    (u : (piece1 K v).obj A) : val1X K v (p1Map K v f u) = f (val1X K v u) := rfl

private lemma val1X_smul (v : Q1V) {M : ModuleCat.{0} (A1 K)} (k : K) (y : (piece1 K v).obj M) :
    val1X K v (k • y) = algebraMap K (A1 K) k • val1X K v y := rfl

private lemma p1Map_proj1 (v : Q1V) {M N : ModuleCat.{0} (A1 K)} (f : M ⟶ N) (x : (U1 K).obj M) :
    p1Map K v f (((proj1 K v).app M).hom x) = ((proj1 K v).app N).hom (((U1 K).map f).hom x) :=
  Subtype.ext (by change f.hom (e1 K v • x) = e1 K v • f.hom x; exact map_smul f.hom (e1 K v) x)

private lemma val2Y_p2Map {A B : ModuleCat.{0} (A2 K)} (v : Q2V) (g : A ⟶ B)
    (u : (piece2 K v).obj A) : val2Y K v (p2Map K v g u) = g (val2Y K v u) := rfl

private lemma val2Y_smul (v : Q2V) {M : ModuleCat.{0} (A2 K)} (k : K) (y : (piece2 K v).obj M) :
    val2Y K v (k • y) = algebraMap K (A2 K) k • val2Y K v y := rfl

private lemma e1_smul_val1X (A : ModuleCat.{0} (A1 K)) (v u : Q1V) (x : (piece1 K u).obj A) :
    e1 K v • val1X K u x = if v = u then val1X K u x else 0 :=
  e1_smul_V1 K A u v x

private lemma a1_smul_val1X_ne (A : ModuleCat.{0} (A1 K)) {u : Q1V} (hu : u ≠ ⟨0⟩)
    (x : (piece1 K u).obj A) : a1Elt K • val1X K u x = 0 :=
  a1_smul_V1_ne K A hu x

private lemma b1_smul_val1X_ne (A : ModuleCat.{0} (A1 K)) {u : Q1V} (hu : u ≠ ⟨1⟩)
    (x : (piece1 K u).obj A) : b1Elt K • val1X K u x = 0 :=
  b1_smul_V1_ne K A hu x

private lemma c1_smul_val1X_ne (A : ModuleCat.{0} (A1 K)) {u : Q1V} (hu : u ≠ ⟨0⟩)
    (x : (piece1 K u).obj A) : c1Elt K • val1X K u x = 0 :=
  c1_smul_V1_ne K A hu x

private lemma a1Map_val1X (A : ModuleCat.{0} (A1 K)) (x : (piece1 K ⟨0⟩).obj A) :
    val1X K ⟨1⟩ (a1Map K A x) = a1Elt K • val1X K ⟨0⟩ x := rfl

private lemma b1Map_val1X (A : ModuleCat.{0} (A1 K)) (x : (piece1 K ⟨1⟩).obj A) :
    val1X K ⟨2⟩ (b1Map K A x) = b1Elt K • val1X K ⟨1⟩ x := rfl

private lemma c1Map_val1X (A : ModuleCat.{0} (A1 K)) (x : (piece1 K ⟨0⟩).obj A) :
    val1X K ⟨2⟩ (c1Map K A x) = c1Elt K • val1X K ⟨0⟩ x := rfl

private lemma e2_smul_val2Y (B : ModuleCat.{0} (A2 K)) (v u : Q2V) (y : (piece2 K u).obj B) :
    e2 K v • val2Y K u y = if v = u then val2Y K u y else 0 :=
  e2_smul_V2 K B u v y

private lemma α2_smul_val2Y_ne (B : ModuleCat.{0} (A2 K)) {u : Q2V} (hu : u ≠ ⟨2⟩)
    (y : (piece2 K u).obj B) : α2Elt K • val2Y K u y = 0 :=
  α2_smul_V2_ne K B hu y

private lemma β2_smul_val2Y_ne (B : ModuleCat.{0} (A2 K)) {u : Q2V} (hu : u ≠ ⟨0⟩)
    (y : (piece2 K u).obj B) : β2Elt K • val2Y K u y = 0 :=
  β2_smul_V2_ne K B hu y

private lemma γ2_smul_val2Y_ne (B : ModuleCat.{0} (A2 K)) {u : Q2V} (hu : u ≠ ⟨2⟩)
    (y : (piece2 K u).obj B) : γ2Elt K • val2Y K u y = 0 :=
  γ2_smul_V2_ne K B hu y

private lemma α2Map_val2Y (B : ModuleCat.{0} (A2 K)) (y : (piece2 K ⟨2⟩).obj B) :
    val2Y K ⟨0⟩ (α2Map K B y) = α2Elt K • val2Y K ⟨2⟩ y := rfl

private lemma β2Map_val2Y (B : ModuleCat.{0} (A2 K)) (y : (piece2 K ⟨0⟩).obj B) :
    val2Y K ⟨2⟩ (β2Map K B y) = β2Elt K • val2Y K ⟨0⟩ y := rfl

private lemma γ2Map_val2Y (B : ModuleCat.{0} (A2 K)) (y : (piece2 K ⟨2⟩).obj B) :
    val2Y K ⟨1⟩ (γ2Map K B y) = γ2Elt K • val2Y K ⟨2⟩ y := rfl

private lemma p2Map_proj2 (v : Q2V) {M N : ModuleCat.{0} (A2 K)} (g : M ⟶ N) (y : (U2 K).obj M) :
    p2Map K v g (((proj2 K v).app M).hom y) = ((proj2 K v).app N).hom (((U2 K).map g).hom y) :=
  Subtype.ext (by change g.hom (e2 K v • y) = e2 K v • g.hom y; exact map_smul g.hom (e2 K v) y)

private lemma decomp1_val1X (A : ModuleCat.{0} (A1 K)) (x : A) :
    val1X K ⟨0⟩ ((proj1 K ⟨0⟩).app A x) + val1X K ⟨1⟩ ((proj1 K ⟨1⟩).app A x) +
      val1X K ⟨2⟩ ((proj1 K ⟨2⟩).app A x) = x := decomp1 K A x

private lemma decomp2_val2Y (B : ModuleCat.{0} (A2 K)) (y : B) :
    val2Y K ⟨0⟩ ((proj2 K ⟨0⟩).app B y) + val2Y K ⟨1⟩ ((proj2 K ⟨1⟩).app B y) +
      val2Y K ⟨2⟩ ((proj2 K ⟨2⟩).app B y) = y := decomp2 K B y

private noncomputable def mkTriRepHomFromU1
    {Q0 Q1 Q2 : Type}
    [AddCommGroup Q0] [Module K Q0] [AddCommGroup Q1] [Module K Q1] [AddCommGroup Q2] [Module K Q2]
    (A : ModuleCat.{0} (A1 K))
    {aQ : Q0 →ₗ[K] Q1} {bQ : Q1 →ₗ[K] Q2} {cQ : Q0 →ₗ[K] Q2} {hbaQ : bQ.comp aQ = 0}
    (f0 : (U1 K).obj A →ₗ[K] Q0)
    (f1 : (U1 K).obj A →ₗ[K] Q1)
    (f2 : (U1 K).obj A →ₗ[K] Q2) :
    (U1 K).obj A ⟶ (U1 K).obj (mkA1Mod K aQ bQ cQ hbaQ) :=
  ModuleCat.ofHom (X := (U1 K).obj A) (Y := (U1 K).obj (mkA1Mod K aQ bQ cQ hbaQ))
    { toFun := fun x => ⟨f0 x, f1 x, f2 x⟩
      map_add' := fun x y => by
        change (⟨f0 (x + y), f1 (x + y), f2 (x + y)⟩ : TriRep Q0 Q1 Q2) =
          ⟨f0 x + f0 y, f1 x + f1 y, f2 x + f2 y⟩
        exact TriRep.ext (map_add f0 x y) (map_add f1 x y) (map_add f2 x y)
      map_smul' := fun r x => by
        dsimp only [RingHom.id_apply]
        refine .trans ?_ (mkA1Mod_smul_k K aQ bQ cQ hbaQ r _).symm
        exact TriRep.ext (map_smul f0 r x) (map_smul f1 r x) (map_smul f2 r x) }

private noncomputable def mkTriRepHomFromU2
    {Q0 Q1 Q2 : Type}
    [AddCommGroup Q0] [Module K Q0] [AddCommGroup Q1] [Module K Q1] [AddCommGroup Q2] [Module K Q2]
    (B : ModuleCat.{0} (A2 K))
    {αQ : Q2 →ₗ[K] Q0} {βQ : Q0 →ₗ[K] Q2} {γQ : Q2 →ₗ[K] Q1} {hαβQ : αQ.comp βQ = 0}
    (f0 : (U2 K).obj B →ₗ[K] Q0)
    (f1 : (U2 K).obj B →ₗ[K] Q1)
    (f2 : (U2 K).obj B →ₗ[K] Q2) :
    (U2 K).obj B ⟶ (U2 K).obj (mkA2Mod K αQ βQ γQ hαβQ) :=
  ModuleCat.ofHom (X := (U2 K).obj B) (Y := (U2 K).obj (mkA2Mod K αQ βQ γQ hαβQ))
    { toFun := fun y => ⟨f0 y, f1 y, f2 y⟩
      map_add' := fun x y => by
        change (⟨f0 (x + y), f1 (x + y), f2 (x + y)⟩ : TriRep Q0 Q1 Q2) =
          ⟨f0 x + f0 y, f1 x + f1 y, f2 x + f2 y⟩
        exact TriRep.ext (map_add f0 x y) (map_add f1 x y) (map_add f2 x y)
      map_smul' := fun r y => by
        dsimp only [RingHom.id_apply]
        refine .trans ?_ (mkA2Mod_smul_k K αQ βQ γQ hαβQ r _).symm
        exact TriRep.ext (map_smul f0 r y) (map_smul f1 r y) (map_smul f2 r y) }

private noncomputable def gProj0 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (i : ℤ) :
    (((U1 K).mapHomologicalComplex _).obj (G_obj K Y)).X i →ₗ[K] V2 K Y ⟨0⟩ i :=
  projTri1_0 K

private noncomputable def gProj1 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (i : ℤ) :
    (((U1 K).mapHomologicalComplex _).obj (G_obj K Y)).X i →ₗ[K]
      V2 K Y ⟨1⟩ i × V2 K Y ⟨0⟩ i × V2 K Y ⟨0⟩ (i + 1) :=
  projTri1_1 K

private noncomputable def gProj2 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (i : ℤ) :
    (((U1 K).mapHomologicalComplex _).obj (G_obj K Y)).X i →ₗ[K]
      V2 K Y ⟨2⟩ (i + 1) × V2 K Y ⟨0⟩ i × V2 K Y ⟨1⟩ i :=
  projTri1_2 K

private lemma tri_ext_U1 {Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ} {i : ℤ}
    {u v : (((U1 K).mapHomologicalComplex _).obj (G_obj K Y)).X i}
    (h0 : gProj0 K Y i u = gProj0 K Y i v)
    (h1 : gProj1 K Y i u = gProj1 K Y i v)
    (h2 : gProj2 K Y i u = gProj2 K Y i v) : u = v :=
  TriRep.ext h0 h1 h2

private lemma unF0_mkF0 (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (n : ℤ)
    (u : V1 K X ⟨0⟩ n) : unF0 K X n (mkF0 K X n u) = u := rfl

private lemma unF1_mkF1 (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (n : ℤ)
    (u : V1 K X ⟨1⟩ n) : unF1 K X n (mkF1 K X n u) = u := rfl

private lemma unF2_mkF2 (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (n : ℤ)
    (u : V1 K X ⟨0⟩ n × V1 K X ⟨1⟩ n × V1 K X ⟨2⟩ (n - 1)) :
    unF2 K X n (mkF2 K X n u) = u := rfl

private lemma mkF0_unF0 (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (n : ℤ)
    (y : V2 K (F_obj K X) ⟨0⟩ n) : mkF0 K X n (unF0 K X n y) = y := by
  apply Subtype.ext
  have h := mkA2Mod_v0_x12 K _ _ _ _ y
  exact TriRep.ext rfl h.1.symm h.2.symm

private lemma mkF1_unF1 (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (n : ℤ)
    (y : V2 K (F_obj K X) ⟨1⟩ n) : mkF1 K X n (unF1 K X n y) = y := by
  apply Subtype.ext
  have h := mkA2Mod_v1_x02 K _ _ _ _ y
  exact TriRep.ext h.1.symm rfl h.2.symm

private lemma mkF2_unF2 (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (n : ℤ)
    (y : V2 K (F_obj K X) ⟨2⟩ n) : mkF2 K X n (unF2 K X n y) = y := by
  apply Subtype.ext
  have h := mkA2Mod_v2_x01 K _ _ _ _ y
  exact TriRep.ext h.1.symm h.2.symm rfl

private lemma unF0_p2Map_F_objD (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) (y : V2 K (F_obj K X) ⟨0⟩ i) :
    unF0 K X j (p2Map K ⟨0⟩ ((F_obj K X).d i j) y) = p1Map K ⟨0⟩ (X.d i j) (unF0 K X i y) := by
  change ((F_obj K X).d i j y.1).x0 = _
  dsimp only [F_obj]; rw [F_objD_eq K X h]; rfl

private lemma unF1_p2Map_F_objD (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) (y : V2 K (F_obj K X) ⟨1⟩ i) :
    unF1 K X j (p2Map K ⟨1⟩ ((F_obj K X).d i j) y) = p1Map K ⟨1⟩ (X.d i j) (unF1 K X i y) := by
  change ((F_obj K X).d i j y.1).x1 = _
  dsimp only [F_obj]; rw [F_objD_eq K X h]; rfl

private lemma unF2_p2Map_F_objD (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) (y : V2 K (F_obj K X) ⟨2⟩ i) :
    unF2 K X j (p2Map K ⟨2⟩ ((F_obj K X).d i j) y) =
      (p1Map K ⟨0⟩ (X.d i j) (unF2 K X i y).1,
       p1Map K ⟨1⟩ (X.d i j) (unF2 K X i y).2.1,
       p1Map K ⟨2⟩ (shiftCast X (by omega : i = j - 1))
         (c1Map K (X.X i) (unF2 K X i y).1 + b1Map K (X.X i) (unF2 K X i y).2.1) -
       p1Map K ⟨2⟩ (X.d (i - 1) (j - 1)) (unF2 K X i y).2.2) := by
  change ((F_obj K X).d i j y.1).x2 = _
  dsimp only [F_obj]; rw [F_objD_eq K X h]; rfl

private lemma unF0_p2Map_shiftCast (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ)
    {i j : ℤ} (h : i = j) (y : V2 K (F_obj K X) ⟨0⟩ i) :
    unF0 K X j (p2Map K ⟨0⟩ (shiftCast (F_obj K X) h) y) =
      p1Map K ⟨0⟩ (shiftCast X h) (unF0 K X i y) :=
  congrArg TriRep.x0 (F_obj_shiftCast_apply K X h y.1)

private lemma unF1_p2Map_shiftCast (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ)
    {i j : ℤ} (h : i = j) (y : V2 K (F_obj K X) ⟨1⟩ i) :
    unF1 K X j (p2Map K ⟨1⟩ (shiftCast (F_obj K X) h) y) =
      p1Map K ⟨1⟩ (shiftCast X h) (unF1 K X i y) :=
  congrArg TriRep.x1 (F_obj_shiftCast_apply K X h y.1)

private lemma unF2_p2Map_shiftCast (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ)
    {i j : ℤ} (h : i = j) (y : V2 K (F_obj K X) ⟨2⟩ i) :
    unF2 K X j (p2Map K ⟨2⟩ (shiftCast (F_obj K X) h) y) =
      (p1Map K ⟨0⟩ (shiftCast X h) (unF2 K X i y).1,
       p1Map K ⟨1⟩ (shiftCast X h) (unF2 K X i y).2.1,
       p1Map K ⟨2⟩ (shiftCast X (congrArg (· - 1) h)) (unF2 K X i y).2.2) :=
  congrArg TriRep.x2 (F_obj_shiftCast_apply K X h y.1)

private lemma unF0_α2Map (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (n : ℤ)
    (y : V2 K (F_obj K X) ⟨2⟩ n) :
    unF0 K X n (α2Map K ((F_obj K X).X n) y) = (unF2 K X n y).1 :=
  congrArg TriRep.x0 (mkA2Mod_arrows K _ _ _ _ y.1).1

private lemma unF1_γ2Map (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (n : ℤ)
    (y : V2 K (F_obj K X) ⟨2⟩ n) :
    unF1 K X n (γ2Map K ((F_obj K X).X n) y) = (unF2 K X n y).2.1 :=
  congrArg TriRep.x1 (mkA2Mod_arrows K _ _ _ _ y.1).2.2

private lemma unF0_p2Map_F_map {X Y : CochainComplex (ModuleCat.{0} (A1 K)) ℤ}
    (f : X ⟶ Y) (n : ℤ) (y : V2 K (F_obj K X) ⟨0⟩ n) :
    unF0 K Y n (p2Map K ⟨0⟩ ((F_map K f).f n) y) = p1Map K ⟨0⟩ (f.f n) (unF0 K X n y) := rfl

private lemma unF1_p2Map_F_map {X Y : CochainComplex (ModuleCat.{0} (A1 K)) ℤ}
    (f : X ⟶ Y) (n : ℤ) (y : V2 K (F_obj K X) ⟨1⟩ n) :
    unF1 K Y n (p2Map K ⟨1⟩ ((F_map K f).f n) y) = p1Map K ⟨1⟩ (f.f n) (unF1 K X n y) := rfl

private lemma unF2_p2Map_F_map {X Y : CochainComplex (ModuleCat.{0} (A1 K)) ℤ}
    (f : X ⟶ Y) (n : ℤ) (y : V2 K (F_obj K X) ⟨2⟩ n) :
    unF2 K Y n (p2Map K ⟨2⟩ ((F_map K f).f n) y) =
      (p1Map K ⟨0⟩ (f.f n) (unF2 K X n y).1,
       p1Map K ⟨1⟩ (f.f n) (unF2 K X n y).2.1,
       p1Map K ⟨2⟩ (f.f (n - 1)) (unF2 K X n y).2.2) := rfl

private lemma proj1_val1X_sum_0 (A : ModuleCat.{0} (A1 K))
    (x₀ : (piece1 K ⟨0⟩).obj A) (x₁ : (piece1 K ⟨1⟩).obj A) (x₂ : (piece1 K ⟨2⟩).obj A) :
    (proj1 K ⟨0⟩).app A (val1X K ⟨0⟩ x₀ + val1X K ⟨1⟩ x₁ + val1X K ⟨2⟩ x₂) = x₀ :=
  proj1_incl1_v0 K A x₀ x₁ x₂

private lemma proj1_val1X_sum_1 (A : ModuleCat.{0} (A1 K))
    (x₀ : (piece1 K ⟨0⟩).obj A) (x₁ : (piece1 K ⟨1⟩).obj A) (x₂ : (piece1 K ⟨2⟩).obj A) :
    (proj1 K ⟨1⟩).app A (val1X K ⟨0⟩ x₀ + val1X K ⟨1⟩ x₁ + val1X K ⟨2⟩ x₂) = x₁ :=
  proj1_incl1_v1 K A x₀ x₁ x₂

private lemma proj1_val1X_sum_2 (A : ModuleCat.{0} (A1 K))
    (x₀ : (piece1 K ⟨0⟩).obj A) (x₁ : (piece1 K ⟨1⟩).obj A) (x₂ : (piece1 K ⟨2⟩).obj A) :
    (proj1 K ⟨2⟩).app A (val1X K ⟨0⟩ x₀ + val1X K ⟨1⟩ x₁ + val1X K ⟨2⟩ x₂) = x₂ :=
  proj1_incl1_v2 K A x₀ x₁ x₂

private noncomputable def gVal0 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (i : ℤ) :
    G_objX K Y i →+ V2 K Y ⟨0⟩ i where
  toFun m := m.x0
  map_zero' := rfl
  map_add' _ _ := rfl

private noncomputable def gVal1 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (i : ℤ) :
    G_objX K Y i →+ V2 K Y ⟨1⟩ i × V2 K Y ⟨0⟩ i × V2 K Y ⟨0⟩ (i + 1) where
  toFun m := m.x1
  map_zero' := rfl
  map_add' _ _ := rfl

private noncomputable def gVal2 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (i : ℤ) :
    G_objX K Y i →+ V2 K Y ⟨2⟩ (i + 1) × V2 K Y ⟨0⟩ i × V2 K Y ⟨1⟩ i where
  toFun m := m.x2
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma gVal0_G_objD_pos (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) (m : G_objX K Y i) :
    gVal0 K Y j (G_objD_pos K Y h m) = p2Map K ⟨0⟩ (Y.d i j) (gVal0 K Y i m) := rfl

private lemma gVal1_G_objD_pos (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) (m : G_objX K Y i) :
    gVal1 K Y j (G_objD_pos K Y h m) =
      (p2Map K ⟨1⟩ (Y.d i j) (gVal1 K Y i m).1,
       p2Map K ⟨0⟩ (Y.d i j) (gVal1 K Y i m).2.1 +
         p2Map K ⟨0⟩ (shiftCast Y h) (gVal1 K Y i m).2.2,
       -(p2Map K ⟨0⟩ (Y.d (i + 1) (j + 1)) (gVal1 K Y i m).2.2)) := rfl

private lemma gVal2_G_objD_pos (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) (m : G_objX K Y i) :
    gVal2 K Y j (G_objD_pos K Y h m) =
      (-(p2Map K ⟨2⟩ (Y.d (i + 1) (j + 1)) (gVal2 K Y i m).1),
       p2Map K ⟨0⟩ (shiftCast Y h) (α2Map K (Y.X (i + 1)) (gVal2 K Y i m).1) +
         p2Map K ⟨0⟩ (Y.d i j) (gVal2 K Y i m).2.1,
       p2Map K ⟨1⟩ (shiftCast Y h) (γ2Map K (Y.X (i + 1)) (gVal2 K Y i m).1) +
         p2Map K ⟨1⟩ (Y.d i j) (gVal2 K Y i m).2.2) := rfl

private lemma gVal0_G_map_f {Y₁ Y₂ : CochainComplex (ModuleCat.{0} (A2 K)) ℤ}
    (g : Y₁ ⟶ Y₂) (n : ℤ) (m : G_objX K Y₁ n) :
    gVal0 K Y₂ n (G_map_f K g n m) = p2Map K ⟨0⟩ (g.f n) (gVal0 K Y₁ n m) := rfl

private lemma gVal1_G_map_f {Y₁ Y₂ : CochainComplex (ModuleCat.{0} (A2 K)) ℤ}
    (g : Y₁ ⟶ Y₂) (n : ℤ) (m : G_objX K Y₁ n) :
    gVal1 K Y₂ n (G_map_f K g n m) =
      (p2Map K ⟨1⟩ (g.f n) (gVal1 K Y₁ n m).1,
       p2Map K ⟨0⟩ (g.f n) (gVal1 K Y₁ n m).2.1,
       p2Map K ⟨0⟩ (g.f (n + 1)) (gVal1 K Y₁ n m).2.2) := rfl

private lemma gVal2_G_map_f {Y₁ Y₂ : CochainComplex (ModuleCat.{0} (A2 K)) ℤ}
    (g : Y₁ ⟶ Y₂) (n : ℤ) (m : G_objX K Y₁ n) :
    gVal2 K Y₂ n (G_map_f K g n m) =
      (p2Map K ⟨2⟩ (g.f (n + 1)) (gVal2 K Y₁ n m).1,
       p2Map K ⟨0⟩ (g.f n) (gVal2 K Y₁ n m).2.1,
       p2Map K ⟨1⟩ (g.f n) (gVal2 K Y₁ n m).2.2) := rfl

private lemma gVal_smul_k (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (k : K) (m : G_objX K Y n) :
    gVal0 K Y n ((algebraMap K (A1 K) k) • m) = k • gVal0 K Y n m ∧
      gVal1 K Y n ((algebraMap K (A1 K) k) • m) = k • gVal1 K Y n m ∧
      gVal2 K Y n ((algebraMap K (A1 K) k) • m) = k • gVal2 K Y n m :=
  ⟨by change gVal0 K Y n (modAct K (G_objX K Y n) (algebraMap K (A1 K) k) m) = _; rw [G_objX_smul_k]; rfl,
   by change gVal1 K Y n (modAct K (G_objX K Y n) (algebraMap K (A1 K) k) m) = _; rw [G_objX_smul_k]; rfl,
   by change gVal2 K Y n (modAct K (G_objX K Y n) (algebraMap K (A1 K) k) m) = _; rw [G_objX_smul_k]; rfl⟩

private lemma gVal_e1_0 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (m : G_objX K Y n) :
    gVal0 K Y n (e1 K ⟨0⟩ • m) = gVal0 K Y n m ∧
      gVal1 K Y n (e1 K ⟨0⟩ • m) = 0 ∧
      gVal2 K Y n (e1 K ⟨0⟩ • m) = 0 :=
  ⟨by change gVal0 K Y n (modAct K (G_objX K Y n) (e1 K ⟨0⟩) m) = _; rw [(G_objX_e1 K Y n m).1]; rfl,
   by change gVal1 K Y n (modAct K (G_objX K Y n) (e1 K ⟨0⟩) m) = _; rw [(G_objX_e1 K Y n m).1]; rfl,
   by change gVal2 K Y n (modAct K (G_objX K Y n) (e1 K ⟨0⟩) m) = _; rw [(G_objX_e1 K Y n m).1]; rfl⟩

private lemma gVal_e1_1 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (m : G_objX K Y n) :
    gVal0 K Y n (e1 K ⟨1⟩ • m) = 0 ∧
      gVal1 K Y n (e1 K ⟨1⟩ • m) = gVal1 K Y n m ∧
      gVal2 K Y n (e1 K ⟨1⟩ • m) = 0 :=
  ⟨by change gVal0 K Y n (modAct K (G_objX K Y n) (e1 K ⟨1⟩) m) = _; rw [(G_objX_e1 K Y n m).2.1]; rfl,
   by change gVal1 K Y n (modAct K (G_objX K Y n) (e1 K ⟨1⟩) m) = _; rw [(G_objX_e1 K Y n m).2.1]; rfl,
   by change gVal2 K Y n (modAct K (G_objX K Y n) (e1 K ⟨1⟩) m) = _; rw [(G_objX_e1 K Y n m).2.1]; rfl⟩

private lemma gVal_e1_2 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (m : G_objX K Y n) :
    gVal0 K Y n (e1 K ⟨2⟩ • m) = 0 ∧
      gVal1 K Y n (e1 K ⟨2⟩ • m) = 0 ∧
      gVal2 K Y n (e1 K ⟨2⟩ • m) = gVal2 K Y n m :=
  ⟨by change gVal0 K Y n (modAct K (G_objX K Y n) (e1 K ⟨2⟩) m) = _; rw [(G_objX_e1 K Y n m).2.2]; rfl,
   by change gVal1 K Y n (modAct K (G_objX K Y n) (e1 K ⟨2⟩) m) = _; rw [(G_objX_e1 K Y n m).2.2]; rfl,
   by change gVal2 K Y n (modAct K (G_objX K Y n) (e1 K ⟨2⟩) m) = _; rw [(G_objX_e1 K Y n m).2.2]; rfl⟩

private lemma gVal_a1 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (m : G_objX K Y n) :
    gVal0 K Y n (a1Elt K • m) = 0 ∧
      gVal1 K Y n (a1Elt K • m) =
        (γ2Map K (Y.X n) (β2Map K (Y.X n) (gVal0 K Y n m)), -(gVal0 K Y n m), 0) ∧
      gVal2 K Y n (a1Elt K • m) = 0 :=
  ⟨by change gVal0 K Y n (modAct K (G_objX K Y n) (a1Elt K) m) = _; rw [(G_objX_arrows K Y n m).1]; rfl,
   by change gVal1 K Y n (modAct K (G_objX K Y n) (a1Elt K) m) = _; rw [(G_objX_arrows K Y n m).1]; rfl,
   by change gVal2 K Y n (modAct K (G_objX K Y n) (a1Elt K) m) = _; rw [(G_objX_arrows K Y n m).1]; rfl⟩

private lemma gVal_b1 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (m : G_objX K Y n) :
    gVal0 K Y n (b1Elt K • m) = 0 ∧
      gVal1 K Y n (b1Elt K • m) = 0 ∧
      gVal2 K Y n (b1Elt K • m) =
        (β2Map K (Y.X (n + 1)) (gVal1 K Y n m).2.2, 0,
          (gVal1 K Y n m).1 + γ2Map K (Y.X n) (β2Map K (Y.X n) (gVal1 K Y n m).2.1)) :=
  ⟨by change gVal0 K Y n (modAct K (G_objX K Y n) (b1Elt K) m) = _; rw [(G_objX_arrows K Y n m).2.1]; rfl,
   by change gVal1 K Y n (modAct K (G_objX K Y n) (b1Elt K) m) = _; rw [(G_objX_arrows K Y n m).2.1]; rfl,
   by change gVal2 K Y n (modAct K (G_objX K Y n) (b1Elt K) m) = _; rw [(G_objX_arrows K Y n m).2.1]; rfl⟩

private lemma gVal_c1 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (m : G_objX K Y n) :
    gVal0 K Y n (c1Elt K • m) = 0 ∧
      gVal1 K Y n (c1Elt K • m) = 0 ∧
      gVal2 K Y n (c1Elt K • m) = (0, gVal0 K Y n m, 0) :=
  ⟨by change gVal0 K Y n (modAct K (G_objX K Y n) (c1Elt K) m) = _; rw [(G_objX_arrows K Y n m).2.2]; rfl,
   by change gVal1 K Y n (modAct K (G_objX K Y n) (c1Elt K) m) = _; rw [(G_objX_arrows K Y n m).2.2]; rfl,
   by change gVal2 K Y n (modAct K (G_objX K Y n) (c1Elt K) m) = _; rw [(G_objX_arrows K Y n m).2.2]; rfl⟩

private noncomputable def U1_G_objD (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) :
    (((U1 K).mapHomologicalComplex _).obj (G_obj K Y)).X i ⟶
      (((U1 K).mapHomologicalComplex _).obj (G_obj K Y)).X j :=
  (U1 K).map (G_objD_pos K Y h)

private lemma U1_G_obj_d_eq (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) :
    (((U1 K).mapHomologicalComplex _).obj (G_obj K Y)).d i j = U1_G_objD K Y h :=
  congrArg (CategoryTheory.Functor.map (U1 K)) (G_objD_eq K Y h)

private lemma gProj0_U1_G_objD (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) (m : (((U1 K).mapHomologicalComplex _).obj (G_obj K Y)).X i) :
    gProj0 K Y j ((U1_G_objD K Y h).hom m) = p2Map K ⟨0⟩ (Y.d i j) (gProj0 K Y i m) := rfl

private lemma gProj1_U1_G_objD (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) (m : (((U1 K).mapHomologicalComplex _).obj (G_obj K Y)).X i) :
    gProj1 K Y j ((U1_G_objD K Y h).hom m) =
      (p2Map K ⟨1⟩ (Y.d i j) (gProj1 K Y i m).1,
       p2Map K ⟨0⟩ (Y.d i j) (gProj1 K Y i m).2.1 +
         p2Map K ⟨0⟩ (shiftCast Y h) (gProj1 K Y i m).2.2,
       -(p2Map K ⟨0⟩ (Y.d (i + 1) (j + 1)) (gProj1 K Y i m).2.2)) := rfl

private lemma gProj2_U1_G_objD (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) (m : (((U1 K).mapHomologicalComplex _).obj (G_obj K Y)).X i) :
    gProj2 K Y j ((U1_G_objD K Y h).hom m) =
      (-(p2Map K ⟨2⟩ (Y.d (i + 1) (j + 1)) (gProj2 K Y i m).1),
       p2Map K ⟨0⟩ (shiftCast Y h) (α2Map K (Y.X (i + 1)) (gProj2 K Y i m).1) +
         p2Map K ⟨0⟩ (Y.d i j) (gProj2 K Y i m).2.1,
       p2Map K ⟨1⟩ (shiftCast Y h) (γ2Map K (Y.X (i + 1)) (gProj2 K Y i m).1) +
         p2Map K ⟨1⟩ (Y.d i j) (gProj2 K Y i m).2.2) := rfl

private noncomputable def pNat_f (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (n : ℤ) :
    G_objX K (F_obj K X) n ⟶ X.X n :=
  let t0 : G_objX K (F_obj K X) n →+ X.X n :=
    ((val1X K ⟨0⟩).comp (unF0 K X n).toAddMonoidHom).comp (gVal0 K (F_obj K X) n)
  let t1 : G_objX K (F_obj K X) n →+ X.X n :=
    ((val1X K ⟨1⟩).comp (unF1 K X n).toAddMonoidHom).comp
      ((AddMonoidHom.fst _ _).comp (gVal1 K (F_obj K X) n))
  let t2 : G_objX K (F_obj K X) n →+ X.X n :=
    ((val1X K ⟨2⟩).comp (p1Map K ⟨2⟩ (shiftCast X (by omega : (n + 1) - 1 = n))).toAddMonoidHom).comp
      (((AddMonoidHom.snd _ _).comp ((AddMonoidHom.snd _ _).comp
        ((unF2 K X (n + 1)).toAddMonoidHom.comp ((AddMonoidHom.fst _ _).comp (gVal2 K (F_obj K X) n))))))
  let t3 : G_objX K (F_obj K X) n →+ X.X n :=
    ((val1X K ⟨2⟩).comp (c1Map K (X.X n)).toAddMonoidHom).comp
      ((unF0 K X n).toAddMonoidHom.comp ((AddMonoidHom.fst _ _).comp
        ((AddMonoidHom.snd _ _).comp (gVal2 K (F_obj K X) n))))
  let t4 : G_objX K (F_obj K X) n →+ X.X n :=
    ((val1X K ⟨2⟩).comp (b1Map K (X.X n)).toAddMonoidHom).comp
      ((unF1 K X n).toAddMonoidHom.comp ((AddMonoidHom.snd _ _).comp
        ((AddMonoidHom.snd _ _).comp (gVal2 K (F_obj K X) n))))
  let gFun : G_objX K (F_obj K X) n →+ X.X n := t0 + t1 + t2 + t3 + t4
  have hg (u : G_objX K (F_obj K X) n) : gFun u =
      val1X K ⟨0⟩ (unF0 K X n (gVal0 K (F_obj K X) n u)) +
        val1X K ⟨1⟩ (unF1 K X n (gVal1 K (F_obj K X) n u).1) +
        val1X K ⟨2⟩ (p1Map K ⟨2⟩ (shiftCast X (by omega : (n + 1) - 1 = n))
          (unF2 K X (n + 1) (gVal2 K (F_obj K X) n u).1).2.2) +
        val1X K ⟨2⟩ (c1Map K (X.X n) (unF0 K X n (gVal2 K (F_obj K X) n u).2.1)) +
        val1X K ⟨2⟩ (b1Map K (X.X n) (unF1 K X n (gVal2 K (F_obj K X) n u).2.2)) := rfl
  ModuleCat.ofHom (X := G_objX K (F_obj K X) n) (Y := X.X n)
    { toFun := gFun
      map_add' := fun a b => gFun.map_add a b
      map_smul' := fun r m => by
        refine mod_linear_of_gens K (I1 K) (G_objX K (F_obj K X) n) (X.X n) gFun
          (fun k x => ?_) (fun v x => ?_) (fun {u v} e x => ?_) r m
        · change gFun ((algebraMap K (A1 K) k) • x) = algebraMap K (A1 K) k • gFun x
          rw [hg, hg, (gVal_smul_k K (F_obj K X) n k x).1,
            (gVal_smul_k K (F_obj K X) n k x).2.1, (gVal_smul_k K (F_obj K X) n k x).2.2]
          have hfst (α β : Type) [SMul K α] [SMul K β] (p : α × β) : (k • p).1 = k • p.1 := rfl
          have hsnd (α β : Type) [SMul K α] [SMul K β] (p : α × β) : (k • p).2 = k • p.2 := rfl
          simp only [hfst, hsnd, map_smul, val1X_smul, smul_add]
        · fin_cases v
          · change gFun (e1 K ⟨0⟩ • x) = e1 K ⟨0⟩ • gFun x
            rw [hg, hg, (gVal_e1_0 K (F_obj K X) n x).1,
              (gVal_e1_0 K (F_obj K X) n x).2.1, (gVal_e1_0 K (F_obj K X) n x).2.2]
            simp only [Prod.fst_zero, Prod.snd_zero, map_zero, add_zero, smul_add, e1_smul_val1X]
            simp
          · change gFun (e1 K ⟨1⟩ • x) = e1 K ⟨1⟩ • gFun x
            rw [hg, hg, (gVal_e1_1 K (F_obj K X) n x).1,
              (gVal_e1_1 K (F_obj K X) n x).2.1, (gVal_e1_1 K (F_obj K X) n x).2.2]
            simp only [Prod.fst_zero, Prod.snd_zero, map_zero, zero_add, add_zero, smul_add,
              e1_smul_val1X]
            simp
          · change gFun (e1 K ⟨2⟩ • x) = e1 K ⟨2⟩ • gFun x
            rw [hg, hg, (gVal_e1_2 K (F_obj K X) n x).1,
              (gVal_e1_2 K (F_obj K X) n x).2.1, (gVal_e1_2 K (F_obj K X) n x).2.2]
            simp only [map_zero, zero_add, smul_add, e1_smul_val1X]
            simp
        · change Q1Hom u v at e
          cases e
          · change gFun (a1Elt K • x) = a1Elt K • gFun x
            rw [hg, hg, (gVal_a1 K (F_obj K X) n x).1,
              (gVal_a1 K (F_obj K X) n x).2.1, (gVal_a1 K (F_obj K X) n x).2.2]
            have hγβ : unF1 K X n (γ2Map K ((F_obj K X).X n)
                  (β2Map K ((F_obj K X).X n) (gVal0 K (F_obj K X) n x))) =
                a1Map K (X.X n) (unF0 K X n (gVal0 K (F_obj K X) n x)) := by
              let y : F_objX K X n := (gVal0 K (F_obj K X) n x).1
              have hb := (F_objX_arrows K X n y).2.1
              have hc := (F_objX_arrows K X n (β2Map K ((F_obj K X).X n) (gVal0 K (F_obj K X) n x)).1).2.2
              change (modAct K (F_objX K X n) (γ2Elt K)
                (β2Map K ((F_obj K X).X n) (gVal0 K (F_obj K X) n x)).1).x1 = _
              rw [hc]
              exact congrArg (fun t : F_objX K X n => t.x2.2.1) hb
            simp only [Prod.fst_zero, Prod.snd_zero, map_zero, zero_add, add_zero, hγβ, smul_add,
              a1_smul_val1X_ne K (X.X n) (u := ⟨1⟩) (by decide),
              a1_smul_val1X_ne K (X.X n) (u := ⟨2⟩) (by decide), a1Map_val1X]
          · change gFun (b1Elt K • x) = b1Elt K • gFun x
            rw [hg, hg, (gVal_b1 K (F_obj K X) n x).1,
              (gVal_b1 K (F_obj K X) n x).2.1, (gVal_b1 K (F_obj K X) n x).2.2]
            have hβv : (unF2 K X (n + 1) (β2Map K ((F_obj K X).X (n + 1))
                  (gVal1 K (F_obj K X) n x).2.2)).2.2 = 0 := by
              let y : F_objX K X (n + 1) := (gVal1 K (F_obj K X) n x).2.2.1
              exact congrArg (fun t : F_objX K X (n + 1) => t.x2.2.2) (F_objX_arrows K X (n + 1) y).2.1
            have hγβu : unF1 K X n (γ2Map K ((F_obj K X).X n)
                  (β2Map K ((F_obj K X).X n) (gVal1 K (F_obj K X) n x).2.1)) =
                a1Map K (X.X n) (unF0 K X n (gVal1 K (F_obj K X) n x).2.1) := by
              let y : F_objX K X n := (gVal1 K (F_obj K X) n x).2.1.1
              have hb := (F_objX_arrows K X n y).2.1
              have hc := (F_objX_arrows K X n
                (β2Map K ((F_obj K X).X n) (gVal1 K (F_obj K X) n x).2.1).1).2.2
              change (modAct K (F_objX K X n) (γ2Elt K)
                (β2Map K ((F_obj K X).X n) (gVal1 K (F_obj K X) n x).2.1).1).x1 = _
              rw [hc]
              exact congrArg (fun t : F_objX K X n => t.x2.2.1) hb
            have hba := LinearMap.congr_fun (b1Map_comp_a1Map K (X.X n))
              (unF0 K X n (gVal1 K (F_obj K X) n x).2.1)
            simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hba
            simp only [Prod.fst_zero, map_zero, zero_add, add_zero, hβv, hγβu,
              map_add, hba, smul_add]
            rw [b1Map_val1X, b1_smul_val1X_ne K (X.X n) (u := ⟨0⟩) (by decide),
              b1_smul_val1X_ne K (X.X n) (u := ⟨2⟩) (by decide),
              b1_smul_val1X_ne K (X.X n) (u := ⟨2⟩) (by decide),
              b1_smul_val1X_ne K (X.X n) (u := ⟨2⟩) (by decide),
              zero_add, add_zero, add_zero, add_zero]
          · change gFun (c1Elt K • x) = c1Elt K • gFun x
            rw [hg, hg, (gVal_c1 K (F_obj K X) n x).1,
              (gVal_c1 K (F_obj K X) n x).2.1, (gVal_c1 K (F_obj K X) n x).2.2]
            simp only [Prod.fst_zero, Prod.snd_zero, map_zero, zero_add, add_zero, smul_add]
            rw [c1Map_val1X, c1_smul_val1X_ne K (X.X n) (u := ⟨1⟩) (by decide),
              c1_smul_val1X_ne K (X.X n) (u := ⟨2⟩) (by decide),
              c1_smul_val1X_ne K (X.X n) (u := ⟨2⟩) (by decide),
              c1_smul_val1X_ne K (X.X n) (u := ⟨2⟩) (by decide),
              add_zero, add_zero, add_zero, add_zero] }

private lemma pNat_f_apply (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (n : ℤ)
    (m : G_objX K (F_obj K X) n) :
    pNat_f K X n m =
      val1X K ⟨0⟩ (unF0 K X n (gVal0 K (F_obj K X) n m)) +
        val1X K ⟨1⟩ (unF1 K X n (gVal1 K (F_obj K X) n m).1) +
        val1X K ⟨2⟩ (p1Map K ⟨2⟩ (shiftCast X (by omega : (n + 1) - 1 = n))
          (unF2 K X (n + 1) (gVal2 K (F_obj K X) n m).1).2.2) +
        val1X K ⟨2⟩ (c1Map K (X.X n) (unF0 K X n (gVal2 K (F_obj K X) n m).2.1)) +
        val1X K ⟨2⟩ (b1Map K (X.X n) (unF1 K X n (gVal2 K (F_obj K X) n m).2.2)) := rfl

private noncomputable def pNat_app (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) :
    G_obj K (F_obj K X) ⟶ X where
  f n := pNat_f K X n
  comm' i j hij := by
    change i + 1 = j at hij
    dsimp [G_obj]
    rw [G_objD_eq K (F_obj K X) hij]
    refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
    dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    change X.d i j (pNat_f K X i m) = pNat_f K X j (G_objD_pos K (F_obj K X) hij m)
    rw [pNat_f_apply, pNat_f_apply, gVal0_G_objD_pos, gVal1_G_objD_pos, gVal2_G_objD_pos]
    dsimp only [Prod.fst, Prod.snd]
    simp only [map_add, map_neg, unF0_p2Map_F_objD K X hij, unF1_p2Map_F_objD K X hij,
      unF2_p2Map_F_objD K X (by omega : (i + 1) + 1 = j + 1),
      unF0_p2Map_shiftCast, unF1_p2Map_shiftCast, unF0_α2Map, unF1_γ2Map]
    dsimp only [Prod.fst_neg, Prod.snd_neg, Prod.fst, Prod.snd]
    simp only [map_neg, map_sub, map_add]
    have hc_nat := LinearMap.congr_fun (c1Map_nat K (shiftCast X hij))
      (unF2 K X (i + 1) (gVal2 K (F_obj K X) i m).1).1
    have hb_nat := LinearMap.congr_fun (b1Map_nat K (shiftCast X hij))
      (unF2 K X (i + 1) (gVal2 K (F_obj K X) i m).1).2.1
    have hc_d := LinearMap.congr_fun (c1Map_nat K (X.d i j))
      (unF0 K X i (gVal2 K (F_obj K X) i m).2.1)
    have hb_d := LinearMap.congr_fun (b1Map_nat K (X.d i j))
      (unF1 K X i (gVal2 K (F_obj K X) i m).2.2)
    simp only [LinearMap.comp_apply] at hc_nat hb_nat hc_d hb_d
    have hsc_c : val1X K ⟨2⟩ (p1Map K ⟨2⟩ (shiftCast X (by omega : (j + 1) - 1 = j))
        (p1Map K ⟨2⟩ (shiftCast X (by omega : i + 1 = (j + 1) - 1))
          (c1Map K (X.X (i + 1)) (unF2 K X (i + 1) (gVal2 K (F_obj K X) i m).1).1))) =
        val1X K ⟨2⟩ (c1Map K (X.X j) (p1Map K ⟨0⟩ (shiftCast X hij)
          (unF2 K X (i + 1) (gVal2 K (F_obj K X) i m).1).1)) := by
      rw [p1Map_comp_apply, shiftCast_comp, hc_nat]
    have hsc_b : val1X K ⟨2⟩ (p1Map K ⟨2⟩ (shiftCast X (by omega : (j + 1) - 1 = j))
        (p1Map K ⟨2⟩ (shiftCast X (by omega : i + 1 = (j + 1) - 1))
          (b1Map K (X.X (i + 1)) (unF2 K X (i + 1) (gVal2 K (F_obj K X) i m).1).2.1))) =
        val1X K ⟨2⟩ (b1Map K (X.X j) (p1Map K ⟨1⟩ (shiftCast X hij)
          (unF2 K X (i + 1) (gVal2 K (F_obj K X) i m).1).2.1)) := by
      rw [p1Map_comp_apply, shiftCast_comp, hb_nat]
    have hdd2 : val1X K ⟨2⟩ (p1Map K ⟨2⟩ (shiftCast X (by omega : (j + 1) - 1 = j))
        (p1Map K ⟨2⟩ (X.d ((i + 1) - 1) ((j + 1) - 1))
          (unF2 K X (i + 1) (gVal2 K (F_obj K X) i m).1).2.2)) =
        X.d i j (val1X K ⟨2⟩ (p1Map K ⟨2⟩ (shiftCast X (by omega : (i + 1) - 1 = i))
          (unF2 K X (i + 1) (gVal2 K (F_obj K X) i m).1).2.2)) := by
      rw [p1Map_comp_apply, shiftCast_d, ← p1Map_comp_apply, val1X_p1Map]
    have hc_d' : val1X K ⟨2⟩ (c1Map K (X.X j) (p1Map K ⟨0⟩ (X.d i j)
        (unF0 K X i (gVal2 K (F_obj K X) i m).2.1))) =
        X.d i j (val1X K ⟨2⟩ (c1Map K (X.X i) (unF0 K X i (gVal2 K (F_obj K X) i m).2.1))) := by
      rw [← hc_d, val1X_p1Map]
    have hb_d' : val1X K ⟨2⟩ (b1Map K (X.X j) (p1Map K ⟨1⟩ (X.d i j)
        (unF1 K X i (gVal2 K (F_obj K X) i m).2.2))) =
        X.d i j (val1X K ⟨2⟩ (b1Map K (X.X i) (unF1 K X i (gVal2 K (F_obj K X) i m).2.2))) := by
      rw [← hb_d, val1X_p1Map]
    rw [hsc_c, hsc_b, hdd2, hc_d', hb_d']
    simp only [val1X_p1Map]
    abel

private noncomputable def U1_obj_d (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (i j : ℤ) :
    (((U1 K).mapHomologicalComplex _).obj X).X i ⟶
      (((U1 K).mapHomologicalComplex _).obj X).X j :=
  (U1 K).map (X.d i j)

private lemma U1_obj_d_eq (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (i j : ℤ) :
    (((U1 K).mapHomologicalComplex _).obj X).d i j = U1_obj_d K X i j := rfl

private noncomputable def uProj1 (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (v : Q1V) (n : ℤ) :
    (((U1 K).mapHomologicalComplex _).obj X).X n →ₗ[K] V1 K X v n :=
  ((proj1 K v).app (X.X n)).hom

private lemma uProj1_d (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (v : Q1V) (i j : ℤ)
    (x : (((U1 K).mapHomologicalComplex _).obj X).X i) :
    p1Map K v (X.d i j) (uProj1 K X v i x) = uProj1 K X v j ((U1_obj_d K X i j).hom x) :=
  p1Map_proj1 K v (X.d i j) x

private noncomputable def val1U {X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ} (v : Q1V) (n : ℤ) :
    V1 K X v n →+ (((U1 K).mapHomologicalComplex _).obj X).X n :=
  val1X K v

private lemma uProj1_val1U_sum_0 (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (n : ℤ)
    (x₀ : V1 K X ⟨0⟩ n) (x₁ : V1 K X ⟨1⟩ n) (x₂ : V1 K X ⟨2⟩ n) :
    uProj1 K X ⟨0⟩ n (val1U K ⟨0⟩ n x₀ + val1U K ⟨1⟩ n x₁ + val1U K ⟨2⟩ n x₂) = x₀ :=
  proj1_val1X_sum_0 K (X.X n) x₀ x₁ x₂

private lemma uProj1_val1U_sum_1 (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (n : ℤ)
    (x₀ : V1 K X ⟨0⟩ n) (x₁ : V1 K X ⟨1⟩ n) (x₂ : V1 K X ⟨2⟩ n) :
    uProj1 K X ⟨1⟩ n (val1U K ⟨0⟩ n x₀ + val1U K ⟨1⟩ n x₁ + val1U K ⟨2⟩ n x₂) = x₁ :=
  proj1_val1X_sum_1 K (X.X n) x₀ x₁ x₂

private lemma uProj1_val1U_sum_2 (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (n : ℤ)
    (x₀ : V1 K X ⟨0⟩ n) (x₁ : V1 K X ⟨1⟩ n) (x₂ : V1 K X ⟨2⟩ n) :
    uProj1 K X ⟨2⟩ n (val1U K ⟨0⟩ n x₀ + val1U K ⟨1⟩ n x₁ + val1U K ⟨2⟩ n x₂) = x₂ :=
  proj1_val1X_sum_2 K (X.X n) x₀ x₁ x₂

private lemma decomp1_val1U (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (n : ℤ)
    (x : (((U1 K).mapHomologicalComplex _).obj X).X n) :
    val1U K ⟨0⟩ n (uProj1 K X ⟨0⟩ n x) + val1U K ⟨1⟩ n (uProj1 K X ⟨1⟩ n x) +
      val1U K ⟨2⟩ n (uProj1 K X ⟨2⟩ n x) = x :=
  decomp1_val1X K (X.X n) x

private lemma U1_pNat_f_apply (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (n : ℤ)
    (m : (((U1 K).mapHomologicalComplex _).obj (G_obj K (F_obj K X))).X n) :
    ((((U1 K).mapHomologicalComplex _).map (pNat_app K X)).f n).hom m =
      val1U K ⟨0⟩ n (unF0 K X n (gProj0 K (F_obj K X) n m)) +
        val1U K ⟨1⟩ n (unF1 K X n (gProj1 K (F_obj K X) n m).1) +
        val1U K ⟨2⟩ n (p1Map K ⟨2⟩ (shiftCast X (by omega : (n + 1) - 1 = n))
          (unF2 K X (n + 1) (gProj2 K (F_obj K X) n m).1).2.2) +
        val1U K ⟨2⟩ n (c1Map K (X.X n) (unF0 K X n (gProj2 K (F_obj K X) n m).2.1)) +
        val1U K ⟨2⟩ n (b1Map K (X.X n) (unF1 K X n (gProj2 K (F_obj K X) n m).2.2)) := rfl

private noncomputable def pNat : F_ch K ⋙ G_ch K ⟶ 𝟭 _ where
  app X := pNat_app K X
  naturality {X Y} f := by
    refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
    dsimp only [F_ch, G_ch, pNat_app]
    simp only [CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.comp_map,
      CategoryTheory.Functor.id_obj, CategoryTheory.Functor.id_map, HomologicalComplex.comp_f]
    change G_objX K (F_obj K X) n at m
    change pNat_f K Y n ((G_map_f K (F_map K f) n) m) = f.f n (pNat_f K X n m)
    rw [pNat_f_apply, pNat_f_apply, gVal0_G_map_f, gVal1_G_map_f, gVal2_G_map_f]
    dsimp only [Prod.fst, Prod.snd]
    simp only [unF0_p2Map_F_map, unF1_p2Map_F_map, unF2_p2Map_F_map]
    have hc := LinearMap.congr_fun (c1Map_nat K (f.f n))
      (unF0 K X n (gVal2 K (F_obj K X) n m).2.1)
    have hb := LinearMap.congr_fun (b1Map_nat K (f.f n))
      (unF1 K X n (gVal2 K (F_obj K X) n m).2.2)
    simp only [LinearMap.comp_apply] at hc hb
    have hsc : val1X K ⟨2⟩ (p1Map K ⟨2⟩ (shiftCast Y (by omega : (n + 1) - 1 = n))
        (p1Map K ⟨2⟩ (f.f ((n + 1) - 1))
          (unF2 K X (n + 1) (gVal2 K (F_obj K X) n m).1).2.2)) =
        f.f n (val1X K ⟨2⟩ (p1Map K ⟨2⟩ (shiftCast X (by omega : (n + 1) - 1 = n))
          (unF2 K X (n + 1) (gVal2 K (F_obj K X) n m).1).2.2)) := by
      rw [p1Map_comp_apply, ← shiftCast_naturality f, ← p1Map_comp_apply, val1X_p1Map]
    have hc' : val1X K ⟨2⟩ (c1Map K (Y.X n) (p1Map K ⟨0⟩ (f.f n)
        (unF0 K X n (gVal2 K (F_obj K X) n m).2.1))) =
        f.f n (val1X K ⟨2⟩ (c1Map K (X.X n) (unF0 K X n (gVal2 K (F_obj K X) n m).2.1))) := by
      rw [← hc, val1X_p1Map]
    have hb' : val1X K ⟨2⟩ (b1Map K (Y.X n) (p1Map K ⟨1⟩ (f.f n)
        (unF1 K X n (gVal2 K (F_obj K X) n m).2.2))) =
        f.f n (val1X K ⟨2⟩ (b1Map K (X.X n) (unF1 K X n (gVal2 K (F_obj K X) n m).2.2))) := by
      rw [← hb, val1X_p1Map]
    rw [hsc, hc', hb', val1X_p1Map, val1X_p1Map]
    simp only [map_add]

private noncomputable def pNat_sec_f (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (n : ℤ) :
    (((U1 K).mapHomologicalComplex _).obj X).X n ⟶
      (((U1 K).mapHomologicalComplex _).obj (G_obj K (F_obj K X))).X n :=
  mkTriRepHomFromU1 K (X.X n)
    ((mkF0 K X n).comp ((proj1 K ⟨0⟩).app (X.X n)).hom)
    (((mkF1 K X n).comp ((proj1 K ⟨1⟩).app (X.X n)).hom).prod
      ((0 : _ →ₗ[K] _).prod (0 : _ →ₗ[K] _)))
    ((((mkF2 K X (n + 1)).comp
      ((0 : _ →ₗ[K] _).prod ((0 : _ →ₗ[K] _).prod
        ((p1Map K ⟨2⟩ (shiftCast X (by omega : n = (n + 1) - 1))).comp
          ((proj1 K ⟨2⟩).app (X.X n)).hom))))).prod
      ((0 : _ →ₗ[K] _).prod (0 : _ →ₗ[K] _)))

private lemma gProj0_pNat_sec_f (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (n : ℤ)
    (x : (((U1 K).mapHomologicalComplex _).obj X).X n) :
    gProj0 K (F_obj K X) n ((pNat_sec_f K X n).hom x) = mkF0 K X n (uProj1 K X ⟨0⟩ n x) := rfl

private lemma gProj1_pNat_sec_f (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (n : ℤ)
    (x : (((U1 K).mapHomologicalComplex _).obj X).X n) :
    gProj1 K (F_obj K X) n ((pNat_sec_f K X n).hom x) =
      (mkF1 K X n (uProj1 K X ⟨1⟩ n x), 0, 0) := rfl

private lemma gProj2_pNat_sec_f (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (n : ℤ)
    (x : (((U1 K).mapHomologicalComplex _).obj X).X n) :
    gProj2 K (F_obj K X) n ((pNat_sec_f K X n).hom x) =
      (mkF2 K X (n + 1)
        (0, 0, p1Map K ⟨2⟩ (shiftCast X (by omega : n = (n + 1) - 1))
          (uProj1 K X ⟨2⟩ n x)), 0, 0) := rfl

private noncomputable def pNat_sec (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) :
    ((U1 K).mapHomologicalComplex _).obj X ⟶
      ((U1 K).mapHomologicalComplex _).obj (G_obj K (F_obj K X)) where
  f n := pNat_sec_f K X n
  comm' i j hij := by
    by_cases h : i + 1 = j
    · refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      rw [U1_G_obj_d_eq K (F_obj K X) h, U1_obj_d_eq K X i j]
      refine tri_ext_U1 K ?_ ?_ ?_
      · rw [gProj0_U1_G_objD, gProj0_pNat_sec_f, gProj0_pNat_sec_f]
        apply_fun (unF0 K X j) using fun u v huv => by
          rw [← mkF0_unF0 K X j u, ← mkF0_unF0 K X j v, huv]
        rw [unF0_p2Map_F_objD K X h, unF0_mkF0, unF0_mkF0]
        exact uProj1_d K X ⟨0⟩ i j x
      · rw [gProj1_U1_G_objD, gProj1_pNat_sec_f, gProj1_pNat_sec_f]
        dsimp only [Prod.fst, Prod.snd]
        refine Prod.ext ?_ (Prod.ext (by simp) (by simp))
        apply_fun (unF1 K X j) using fun u v huv => by
          rw [← mkF1_unF1 K X j u, ← mkF1_unF1 K X j v, huv]
        rw [unF1_p2Map_F_objD K X h, unF1_mkF1, unF1_mkF1]
        exact uProj1_d K X ⟨1⟩ i j x
      · rw [gProj2_U1_G_objD, gProj2_pNat_sec_f, gProj2_pNat_sec_f]
        dsimp only [Prod.fst, Prod.snd]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · apply_fun (unF2 K X (j + 1)) using fun u v huv => by
            rw [← mkF2_unF2 K X (j + 1) u, ← mkF2_unF2 K X (j + 1) v, huv]
          rw [map_neg, unF2_p2Map_F_objD K X (by omega : (i + 1) + 1 = j + 1), unF2_mkF2, unF2_mkF2]
          refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
          dsimp only [Prod.fst, Prod.snd, Prod.snd_neg]
          rw [map_zero, map_zero, add_zero, map_zero, zero_sub, neg_neg,
            p1Map_comp_apply,
            ← shiftCast_d X (by omega : i = (i + 1) - 1) (by omega : j = (j + 1) - 1),
            ← p1Map_comp_apply, uProj1_d]
        · apply_fun (unF0 K X j) using fun u v huv => by
            rw [← mkF0_unF0 K X j u, ← mkF0_unF0 K X j v, huv]
          rw [map_add, unF0_p2Map_shiftCast, unF0_α2Map, unF2_mkF2, map_zero, map_zero, map_zero, add_zero]
        · apply_fun (unF1 K X j) using fun u v huv => by
            rw [← mkF1_unF1 K X j u, ← mkF1_unF1 K X j v, huv]
          rw [map_add, unF1_p2Map_shiftCast, unF1_γ2Map, unF2_mkF2, map_zero, map_zero, map_zero, add_zero]
    · rw [(((U1 K).mapHomologicalComplex _).obj X).shape i j h,
        (((U1 K).mapHomologicalComplex _).obj (G_obj K (F_obj K X))).shape i j h]
      simp

private lemma gProj0_pNat_sec (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (n : ℤ)
    (x : (((U1 K).mapHomologicalComplex _).obj X).X n) :
    gProj0 K (F_obj K X) n (((pNat_sec K X).f n).hom x) = mkF0 K X n (uProj1 K X ⟨0⟩ n x) := rfl

private lemma gProj1_pNat_sec (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (n : ℤ)
    (x : (((U1 K).mapHomologicalComplex _).obj X).X n) :
    gProj1 K (F_obj K X) n (((pNat_sec K X).f n).hom x) =
      (mkF1 K X n (uProj1 K X ⟨1⟩ n x), 0, 0) := rfl

private lemma gProj2_pNat_sec (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (n : ℤ)
    (x : (((U1 K).mapHomologicalComplex _).obj X).X n) :
    gProj2 K (F_obj K X) n (((pNat_sec K X).f n).hom x) =
      (mkF2 K X (n + 1)
        (0, 0, p1Map K ⟨2⟩ (shiftCast X (by omega : n = (n + 1) - 1))
          (uProj1 K X ⟨2⟩ n x)), 0, 0) := rfl

private noncomputable def pNat_hom_pos (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ)
    {i j : ℤ} (h : j + 1 = i) :
    (((U1 K).mapHomologicalComplex _).obj (G_obj K (F_obj K X))).X i ⟶
      (((U1 K).mapHomologicalComplex _).obj (G_obj K (F_obj K X))).X j :=
  mkTriRepHom1 K
    0
    ((0 : _ →ₗ[K] _).prod ((0 : _ →ₗ[K] _).prod
      ((mkF0 K X (j + 1)).comp
        ((p1Map K ⟨0⟩ (shiftCast X (by omega : i = j + 1))).comp
          ((unF0 K X i).comp
            ((LinearMap.fst _ _ _).comp ((LinearMap.snd _ _ _).comp (projTri1_1 K))))))))
    ((((mkF2 K X (j + 1)).comp
      (((p1Map K ⟨0⟩ (shiftCast X (by omega : i = j + 1))).comp
          ((unF0 K X i).comp ((LinearMap.fst _ _ _).comp ((LinearMap.snd _ _ _).comp (projTri1_2 K))))).prod
        (((p1Map K ⟨1⟩ (shiftCast X (by omega : i = j + 1))).comp
          ((unF1 K X i).comp ((LinearMap.snd _ _ _).comp ((LinearMap.snd _ _ _).comp (projTri1_2 K))))).prod
          (0 : _ →ₗ[K] _))))).prod ((0 : _ →ₗ[K] _).prod (0 : _ →ₗ[K] _)))

private lemma gProj0_pNat_hom_pos (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ)
    {i j : ℤ} (h : j + 1 = i)
    (m : (((U1 K).mapHomologicalComplex _).obj (G_obj K (F_obj K X))).X i) :
    gProj0 K (F_obj K X) j ((pNat_hom_pos K X h).hom m) = 0 := rfl

private lemma gProj1_pNat_hom_pos (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ)
    {i j : ℤ} (h : j + 1 = i)
    (m : (((U1 K).mapHomologicalComplex _).obj (G_obj K (F_obj K X))).X i) :
    gProj1 K (F_obj K X) j ((pNat_hom_pos K X h).hom m) =
      (0, 0, mkF0 K X (j + 1) (p1Map K ⟨0⟩ (shiftCast X (by omega : i = j + 1))
        (unF0 K X i (gProj1 K (F_obj K X) i m).2.1))) := rfl

private lemma gProj2_pNat_hom_pos (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ)
    {i j : ℤ} (h : j + 1 = i)
    (m : (((U1 K).mapHomologicalComplex _).obj (G_obj K (F_obj K X))).X i) :
    gProj2 K (F_obj K X) j ((pNat_hom_pos K X h).hom m) =
      (mkF2 K X (j + 1)
        (p1Map K ⟨0⟩ (shiftCast X (by omega : i = j + 1))
          (unF0 K X i (gProj2 K (F_obj K X) i m).2.1),
         p1Map K ⟨1⟩ (shiftCast X (by omega : i = j + 1))
          (unF1 K X i (gProj2 K (F_obj K X) i m).2.2), 0),
       0, 0) := rfl

private lemma pNat_app_quasiIso (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) :
    QuasiIso (pNat_app K X) := by
  refine (HomologicalComplex.quasiIso_map_iff_of_preservesHomology (pNat_app K X) (U1 K)).mp ?_
  let heq : HomotopyEquiv
      (((U1 K).mapHomologicalComplex _).obj (G_obj K (F_obj K X)))
      (((U1 K).mapHomologicalComplex _).obj X) :=
    { hom := ((U1 K).mapHomologicalComplex _).map (pNat_app K X)
      inv := pNat_sec K X
      homotopyHomInvId := Homotopy.symm
        { hom := fun i j => if h : j + 1 = i then pNat_hom_pos K X h else 0
          zero := fun i j hij => dif_neg hij
          comm := fun i => by
            refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
            dsimp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
              HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
            rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) by change i + 1 = i + 1; rfl),
              prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i by change (i - 1) + 1 = i; omega)]
            dsimp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
              CategoryTheory.Functor.mapHomologicalComplex_map_f]
            rw [dif_pos (rfl : i + 1 = i + 1), dif_pos (by omega : (i - 1) + 1 = i)]
            rw [U1_G_obj_d_eq K (F_obj K X) (rfl : i + 1 = i + 1),
              U1_G_obj_d_eq K (F_obj K X) (by omega : (i - 1) + 1 = i)]
            refine tri_ext_U1 K ?_ ?_ ?_
            · rw [map_add (gProj0 K (F_obj K X) i), map_add (gProj0 K (F_obj K X) i)]
              rw [gProj0_pNat_hom_pos, gProj0_U1_G_objD, gProj0_pNat_hom_pos, zero_add, map_zero,
                zero_add, gProj0_pNat_sec, U1_pNat_f_apply]
              have hsum0 : val1U K ⟨0⟩ i (unF0 K X i (gProj0 K (F_obj K X) i m)) +
                  val1U K ⟨1⟩ i (unF1 K X i (gProj1 K (F_obj K X) i m).1) +
                  val1U K ⟨2⟩ i (p1Map K ⟨2⟩ (shiftCast X (by omega : (i + 1) - 1 = i))
                    (unF2 K X (i + 1) (gProj2 K (F_obj K X) i m).1).2.2) +
                  val1U K ⟨2⟩ i (c1Map K (X.X i) (unF0 K X i (gProj2 K (F_obj K X) i m).2.1)) +
                  val1U K ⟨2⟩ i (b1Map K (X.X i) (unF1 K X i (gProj2 K (F_obj K X) i m).2.2)) =
                  val1U K ⟨0⟩ i (unF0 K X i (gProj0 K (F_obj K X) i m)) +
                    val1U K ⟨1⟩ i (unF1 K X i (gProj1 K (F_obj K X) i m).1) +
                    val1U K ⟨2⟩ i (p1Map K ⟨2⟩ (shiftCast X (by omega : (i + 1) - 1 = i))
                        (unF2 K X (i + 1) (gProj2 K (F_obj K X) i m).1).2.2 +
                      c1Map K (X.X i) (unF0 K X i (gProj2 K (F_obj K X) i m).2.1) +
                      b1Map K (X.X i) (unF1 K X i (gProj2 K (F_obj K X) i m).2.2)) := by
                simp only [map_add]; abel
              rw [hsum0, uProj1_val1U_sum_0, mkF0_unF0]
            · rw [map_add (gProj1 K (F_obj K X) i), map_add (gProj1 K (F_obj K X) i)]
              simp only [gProj1_pNat_hom_pos, gProj1_U1_G_objD, gProj1_pNat_sec, U1_pNat_f_apply]
              have hsum1 : val1U K ⟨0⟩ i (unF0 K X i (gProj0 K (F_obj K X) i m)) +
                  val1U K ⟨1⟩ i (unF1 K X i (gProj1 K (F_obj K X) i m).1) +
                  val1U K ⟨2⟩ i (p1Map K ⟨2⟩ (shiftCast X (by omega : (i + 1) - 1 = i))
                    (unF2 K X (i + 1) (gProj2 K (F_obj K X) i m).1).2.2) +
                  val1U K ⟨2⟩ i (c1Map K (X.X i) (unF0 K X i (gProj2 K (F_obj K X) i m).2.1)) +
                  val1U K ⟨2⟩ i (b1Map K (X.X i) (unF1 K X i (gProj2 K (F_obj K X) i m).2.2)) =
                  val1U K ⟨0⟩ i (unF0 K X i (gProj0 K (F_obj K X) i m)) +
                    val1U K ⟨1⟩ i (unF1 K X i (gProj1 K (F_obj K X) i m).1) +
                    val1U K ⟨2⟩ i (p1Map K ⟨2⟩ (shiftCast X (by omega : (i + 1) - 1 = i))
                        (unF2 K X (i + 1) (gProj2 K (F_obj K X) i m).1).2.2 +
                      c1Map K (X.X i) (unF0 K X i (gProj2 K (F_obj K X) i m).2.1) +
                      b1Map K (X.X i) (unF1 K X i (gProj2 K (F_obj K X) i m).2.2)) := by
                simp only [map_add]; abel
              rw [hsum1, uProj1_val1U_sum_1, mkF1_unF1]
              refine Prod.ext ?_ (Prod.ext ?_ ?_)
              · dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst, Prod.snd]
                rw [zero_add, map_zero, zero_add]
              · dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst, Prod.snd]
                rw [zero_add, add_zero, map_zero, zero_add]
                apply_fun (unF0 K X i) using fun u v huv => by
                  rw [← mkF0_unF0 K X i u, ← mkF0_unF0 K X i v, huv]
                rw [unF0_p2Map_shiftCast, unF0_mkF0, p1Map_comp_apply, shiftCast_comp, shiftCast_rfl,
                  p1Map_id, LinearMap.id_apply]
              · dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst, Prod.snd]
                rw [add_zero]
                apply_fun (unF0 K X (i + 1)) using fun u v huv => by
                  rw [← mkF0_unF0 K X (i + 1) u, ← mkF0_unF0 K X (i + 1) v, huv]
                rw [map_add, map_neg, unF0_mkF0, unF0_p2Map_F_objD K X (by omega : (i - 1 + 1) + 1 = i + 1),
                  unF0_mkF0, map_add, unF0_p2Map_F_objD K X rfl, unF0_p2Map_shiftCast, shiftCast_rfl,
                  p1Map_id, LinearMap.id_apply]
                have hd : p1Map K ⟨0⟩ (X.d (i - 1 + 1) (i + 1))
                    (p1Map K ⟨0⟩ (shiftCast X (by omega : i = (i - 1) + 1))
                      (unF0 K X i (gProj1 K (F_obj K X) i m).2.1)) =
                    p1Map K ⟨0⟩ (X.d i (i + 1)) (unF0 K X i (gProj1 K (F_obj K X) i m).2.1) := by
                  rw [p1Map_comp_apply, ← shiftCast_d X (by omega : i = (i - 1) + 1) rfl,
                    shiftCast_rfl, Category.comp_id]
                rw [hd]; abel
            · rw [map_add (gProj2 K (F_obj K X) i), map_add (gProj2 K (F_obj K X) i)]
              simp only [gProj2_pNat_hom_pos, gProj2_U1_G_objD, gProj2_pNat_sec, U1_pNat_f_apply]
              have hsum2 : val1U K ⟨0⟩ i (unF0 K X i (gProj0 K (F_obj K X) i m)) +
                  val1U K ⟨1⟩ i (unF1 K X i (gProj1 K (F_obj K X) i m).1) +
                  val1U K ⟨2⟩ i (p1Map K ⟨2⟩ (shiftCast X (by omega : (i + 1) - 1 = i))
                    (unF2 K X (i + 1) (gProj2 K (F_obj K X) i m).1).2.2) +
                  val1U K ⟨2⟩ i (c1Map K (X.X i) (unF0 K X i (gProj2 K (F_obj K X) i m).2.1)) +
                  val1U K ⟨2⟩ i (b1Map K (X.X i) (unF1 K X i (gProj2 K (F_obj K X) i m).2.2)) =
                  val1U K ⟨0⟩ i (unF0 K X i (gProj0 K (F_obj K X) i m)) +
                    val1U K ⟨1⟩ i (unF1 K X i (gProj1 K (F_obj K X) i m).1) +
                    val1U K ⟨2⟩ i (p1Map K ⟨2⟩ (shiftCast X (by omega : (i + 1) - 1 = i))
                        (unF2 K X (i + 1) (gProj2 K (F_obj K X) i m).1).2.2 +
                      c1Map K (X.X i) (unF0 K X i (gProj2 K (F_obj K X) i m).2.1) +
                      b1Map K (X.X i) (unF1 K X i (gProj2 K (F_obj K X) i m).2.2)) := by
                simp only [map_add]; abel
              rw [hsum2, uProj1_val1U_sum_2]
              refine Prod.ext ?_ (Prod.ext ?_ ?_)
              · dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst, Prod.snd]
                apply_fun (unF2 K X (i + 1)) using fun u v huv => by
                  rw [← mkF2_unF2 K X (i + 1) u, ← mkF2_unF2 K X (i + 1) v, huv]
                simp only [map_add, map_neg, unF2_mkF2,
                  unF2_p2Map_F_objD K X (by omega : (i - 1 + 1) + 1 = i + 1),
                  unF0_p2Map_shiftCast, unF0_α2Map, unF0_p2Map_F_objD K X rfl,
                  unF1_p2Map_shiftCast, unF1_γ2Map, unF1_p2Map_F_objD K X rfl]
                refine Prod.ext ?_ (Prod.ext ?_ ?_)
                · simp only [Prod.fst_add, Prod.fst_neg]
                  have hc0 : p1Map K ⟨0⟩ (X.d (i - 1 + 1) (i + 1))
                      (p1Map K ⟨0⟩ (shiftCast X (by omega : i = (i - 1) + 1))
                        (unF0 K X i (gProj2 K (F_obj K X) i m).2.1)) =
                      p1Map K ⟨0⟩ (X.d i (i + 1)) (unF0 K X i (gProj2 K (F_obj K X) i m).2.1) := by
                    rw [p1Map_comp_apply, ← shiftCast_d X (by omega : i = (i - 1) + 1) rfl,
                      shiftCast_rfl, Category.comp_id]
                  simp only [shiftCast_rfl, p1Map_id, LinearMap.id_apply, hc0, add_zero]
                  abel
                · simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
                  have hb0 : p1Map K ⟨1⟩ (X.d (i - 1 + 1) (i + 1))
                      (p1Map K ⟨1⟩ (shiftCast X (by omega : i = (i - 1) + 1))
                        (unF1 K X i (gProj2 K (F_obj K X) i m).2.2)) =
                      p1Map K ⟨1⟩ (X.d i (i + 1)) (unF1 K X i (gProj2 K (F_obj K X) i m).2.2) := by
                    rw [p1Map_comp_apply, ← shiftCast_d X (by omega : i = (i - 1) + 1) rfl,
                      shiftCast_rfl, Category.comp_id]
                  simp only [shiftCast_rfl, p1Map_id, LinearMap.id_apply, hb0, add_zero]
                  abel
                · simp only [Prod.snd_add, Prod.snd_neg]
                  have hc_n := LinearMap.congr_fun (c1Map_nat K (shiftCast X (by omega : i = (i - 1) + 1)))
                    (unF0 K X i (gProj2 K (F_obj K X) i m).2.1)
                  have hb_n := LinearMap.congr_fun (b1Map_nat K (shiftCast X (by omega : i = (i - 1) + 1)))
                    (unF1 K X i (gProj2 K (F_obj K X) i m).2.2)
                  simp only [LinearMap.comp_apply] at hc_n hb_n
                  have hc' : p1Map K ⟨2⟩ (shiftCast X (by omega : (i - 1) + 1 = (i + 1) - 1))
                      (c1Map K (X.X ((i - 1) + 1)) (p1Map K ⟨0⟩ (shiftCast X (by omega : i = (i - 1) + 1))
                        (unF0 K X i (gProj2 K (F_obj K X) i m).2.1))) =
                      p1Map K ⟨2⟩ (shiftCast X (by omega : i = (i + 1) - 1))
                        (c1Map K (X.X i) (unF0 K X i (gProj2 K (F_obj K X) i m).2.1)) := by
                    rw [← hc_n, p1Map_comp_apply, shiftCast_comp]
                  have hb' : p1Map K ⟨2⟩ (shiftCast X (by omega : (i - 1) + 1 = (i + 1) - 1))
                      (b1Map K (X.X ((i - 1) + 1)) (p1Map K ⟨1⟩ (shiftCast X (by omega : i = (i - 1) + 1))
                        (unF1 K X i (gProj2 K (F_obj K X) i m).2.2))) =
                      p1Map K ⟨2⟩ (shiftCast X (by omega : i = (i + 1) - 1))
                        (b1Map K (X.X i) (unF1 K X i (gProj2 K (F_obj K X) i m).2.2)) := by
                    rw [← hb_n, p1Map_comp_apply, shiftCast_comp]
                  rw [map_zero, sub_zero, hc', hb', zero_add]
                  simp only [p1Map_comp_apply, shiftCast_comp, shiftCast_rfl,
                    p1Map_id, LinearMap.id_apply]
                  abel
              · dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst, Prod.snd]
                rw [zero_add, add_zero, map_zero, add_zero]
                apply_fun (unF0 K X i) using fun u v huv => by
                  rw [← mkF0_unF0 K X i u, ← mkF0_unF0 K X i v, huv]
                rw [unF0_p2Map_shiftCast, unF0_α2Map, unF2_mkF2, p1Map_comp_apply,
                  shiftCast_comp, shiftCast_rfl, p1Map_id, LinearMap.id_apply]
              · dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst, Prod.snd]
                rw [zero_add, add_zero, map_zero, add_zero]
                apply_fun (unF1 K X i) using fun u v huv => by
                  rw [← mkF1_unF1 K X i u, ← mkF1_unF1 K X i v, huv]
                rw [unF1_p2Map_shiftCast, unF1_γ2Map, unF2_mkF2, p1Map_comp_apply,
                  shiftCast_comp, shiftCast_rfl, p1Map_id, LinearMap.id_apply] }
      homotopyInvHomId := Homotopy.ofEq (by
        refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
        dsimp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.hom_comp,
          ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply]
        rw [U1_pNat_f_apply, gProj0_pNat_sec, gProj1_pNat_sec, gProj2_pNat_sec]
        dsimp only [Prod.fst, Prod.snd]
        rw [unF0_mkF0, unF1_mkF1, unF2_mkF2, p1Map_comp_apply, shiftCast_comp, shiftCast_rfl,
          p1Map_id, LinearMap.id_apply]
        simp only [map_zero, add_zero]
        exact decomp1_val1U K X n x) }
  exact heq.quasiIso_hom

private lemma pNat_quasiIso (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) :
    QuasiIso ((pNat K).app X) := pNat_app_quasiIso K X

private noncomputable def U2_obj_d (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (i j : ℤ) :
    (((U2 K).mapHomologicalComplex _).obj Y).X i ⟶
      (((U2 K).mapHomologicalComplex _).obj Y).X j :=
  (U2 K).map (Y.d i j)

private lemma U2_obj_d_eq (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (i j : ℤ) :
    (((U2 K).mapHomologicalComplex _).obj Y).d i j = U2_obj_d K Y i j := rfl

private noncomputable def uProj2 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (v : Q2V) (n : ℤ) :
    (((U2 K).mapHomologicalComplex _).obj Y).X n →ₗ[K] V2 K Y v n :=
  ((proj2 K v).app (Y.X n)).hom

private lemma uProj2_d (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (v : Q2V) (i j : ℤ)
    (y : (((U2 K).mapHomologicalComplex _).obj Y).X i) :
    p2Map K v (Y.d i j) (uProj2 K Y v i y) = uProj2 K Y v j ((U2_obj_d K Y i j).hom y) :=
  p2Map_proj2 K v (Y.d i j) y

private noncomputable def val2U {Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ} (v : Q2V) (n : ℤ) :
    V2 K Y v n →+ (((U2 K).mapHomologicalComplex _).obj Y).X n :=
  val2Y K v

private lemma proj2_val2Y_sum_0 (B : ModuleCat.{0} (A2 K))
    (y₀ : (piece2 K ⟨0⟩).obj B) (y₁ : (piece2 K ⟨1⟩).obj B) (y₂ : (piece2 K ⟨2⟩).obj B) :
    (proj2 K ⟨0⟩).app B (val2Y K ⟨0⟩ y₀ + val2Y K ⟨1⟩ y₁ + val2Y K ⟨2⟩ y₂) = y₀ :=
  proj2_incl2_v0 K B y₀ y₁ y₂

private lemma proj2_val2Y_sum_1 (B : ModuleCat.{0} (A2 K))
    (y₀ : (piece2 K ⟨0⟩).obj B) (y₁ : (piece2 K ⟨1⟩).obj B) (y₂ : (piece2 K ⟨2⟩).obj B) :
    (proj2 K ⟨1⟩).app B (val2Y K ⟨0⟩ y₀ + val2Y K ⟨1⟩ y₁ + val2Y K ⟨2⟩ y₂) = y₁ :=
  proj2_incl2_v1 K B y₀ y₁ y₂

private lemma proj2_val2Y_sum_2 (B : ModuleCat.{0} (A2 K))
    (y₀ : (piece2 K ⟨0⟩).obj B) (y₁ : (piece2 K ⟨1⟩).obj B) (y₂ : (piece2 K ⟨2⟩).obj B) :
    (proj2 K ⟨2⟩).app B (val2Y K ⟨0⟩ y₀ + val2Y K ⟨1⟩ y₁ + val2Y K ⟨2⟩ y₂) = y₂ :=
  proj2_incl2_v2 K B y₀ y₁ y₂

private lemma uProj2_val2U_sum_0 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (y₀ : V2 K Y ⟨0⟩ n) (y₁ : V2 K Y ⟨1⟩ n) (y₂ : V2 K Y ⟨2⟩ n) :
    uProj2 K Y ⟨0⟩ n (val2U K ⟨0⟩ n y₀ + val2U K ⟨1⟩ n y₁ + val2U K ⟨2⟩ n y₂) = y₀ :=
  proj2_val2Y_sum_0 K (Y.X n) y₀ y₁ y₂

private lemma uProj2_val2U_sum_1 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (y₀ : V2 K Y ⟨0⟩ n) (y₁ : V2 K Y ⟨1⟩ n) (y₂ : V2 K Y ⟨2⟩ n) :
    uProj2 K Y ⟨1⟩ n (val2U K ⟨0⟩ n y₀ + val2U K ⟨1⟩ n y₁ + val2U K ⟨2⟩ n y₂) = y₁ :=
  proj2_val2Y_sum_1 K (Y.X n) y₀ y₁ y₂

private lemma uProj2_val2U_sum_2 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (y₀ : V2 K Y ⟨0⟩ n) (y₁ : V2 K Y ⟨1⟩ n) (y₂ : V2 K Y ⟨2⟩ n) :
    uProj2 K Y ⟨2⟩ n (val2U K ⟨0⟩ n y₀ + val2U K ⟨1⟩ n y₁ + val2U K ⟨2⟩ n y₂) = y₂ :=
  proj2_val2Y_sum_2 K (Y.X n) y₀ y₁ y₂

private lemma decomp2_val2U (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (y : (((U2 K).mapHomologicalComplex _).obj Y).X n) :
    val2U K ⟨0⟩ n (uProj2 K Y ⟨0⟩ n y) + val2U K ⟨1⟩ n (uProj2 K Y ⟨1⟩ n y) +
      val2U K ⟨2⟩ n (uProj2 K Y ⟨2⟩ n y) = y :=
  decomp2_val2Y K (Y.X n) y

private noncomputable def proj2Fun (B : ModuleCat.{0} (A2 K)) (v : Q2V) :
    B →+ (piece2 K v).obj B where
  toFun y := ((proj2 K v).app B).hom y
  map_zero' := ((proj2 K v).app B).hom.map_zero
  map_add' := ((proj2 K v).app B).hom.map_add

private lemma proj2Fun_smul_k (B : ModuleCat.{0} (A2 K)) (v : Q2V) (k : K) (y : B) :
    proj2Fun K B v (algebraMap K (A2 K) k • y) = k • proj2Fun K B v y := by
  apply Subtype.ext
  change e2 K v • (algebraMap K (A2 K) k • y) = algebraMap K (A2 K) k • (e2 K v • y)
  exact e_smul_k_comm K (e2 K v) k y

private lemma proj2Fun_e2 (B : ModuleCat.{0} (A2 K)) (v w : Q2V) (y : B) :
    proj2Fun K B v (e2 K w • y) = if v = w then proj2Fun K B v y else 0 := by
  apply Subtype.ext
  change e2 K v • (e2 K w • y) = _
  rw [← mul_smul]
  by_cases h : v = w
  · subst h; rw [e2_idem, if_pos rfl]; rfl
  · rw [e2_orth K h, if_neg h, zero_smul]; rfl

private lemma α2_mul_e2 : α2Elt K * e2 K ⟨2⟩ = α2Elt K := by
  change (I2 K).ringCon.mk' (_ * _) = (I2 K).ringCon.mk' _
  rw [mul_single_eq, mul_one]; rfl

private lemma β2_mul_e2 : β2Elt K * e2 K ⟨0⟩ = β2Elt K := by
  change (I2 K).ringCon.mk' (_ * _) = (I2 K).ringCon.mk' _
  rw [mul_single_eq, mul_one]; rfl

private lemma γ2_mul_e2 : γ2Elt K * e2 K ⟨2⟩ = γ2Elt K := by
  change (I2 K).ringCon.mk' (_ * _) = (I2 K).ringCon.mk' _
  rw [mul_single_eq, mul_one]; rfl

private lemma e2_mul_α2_ne {v : Q2V} (hv : v ≠ ⟨0⟩) : e2 K v * α2Elt K = 0 := by
  change (I2 K).ringCon.mk' (_ * _) = (I2 K).ringCon.mk' 0
  rw [mul_single_ne _ _ _ _ hv]

private lemma e2_mul_β2_ne {v : Q2V} (hv : v ≠ ⟨2⟩) : e2 K v * β2Elt K = 0 := by
  change (I2 K).ringCon.mk' (_ * _) = (I2 K).ringCon.mk' 0
  rw [mul_single_ne _ _ _ _ hv]

private lemma e2_mul_γ2_ne {v : Q2V} (hv : v ≠ ⟨1⟩) : e2 K v * γ2Elt K = 0 := by
  change (I2 K).ringCon.mk' (_ * _) = (I2 K).ringCon.mk' 0
  rw [mul_single_ne _ _ _ _ hv]

private lemma proj2Fun_α2_0 (B : ModuleCat.{0} (A2 K)) (y : B) :
    proj2Fun K B ⟨0⟩ (α2Elt K • y) = α2Map K B (proj2Fun K B ⟨2⟩ y) := by
  apply Subtype.ext
  change e2 K ⟨0⟩ • (α2Elt K • y) = α2Elt K • (e2 K ⟨2⟩ • y)
  rw [← mul_smul, ← mul_smul, e2_mul_α2, α2_mul_e2]

private lemma proj2Fun_α2_1 (B : ModuleCat.{0} (A2 K)) (y : B) :
    proj2Fun K B ⟨1⟩ (α2Elt K • y) = 0 := by
  apply Subtype.ext
  change e2 K ⟨1⟩ • (α2Elt K • y) = 0
  rw [← mul_smul, e2_mul_α2_ne K (by decide), zero_smul]

private lemma proj2Fun_α2_2 (B : ModuleCat.{0} (A2 K)) (y : B) :
    proj2Fun K B ⟨2⟩ (α2Elt K • y) = 0 := by
  apply Subtype.ext
  change e2 K ⟨2⟩ • (α2Elt K • y) = 0
  rw [← mul_smul, e2_mul_α2_ne K (by decide), zero_smul]

private lemma proj2Fun_β2_0 (B : ModuleCat.{0} (A2 K)) (y : B) :
    proj2Fun K B ⟨0⟩ (β2Elt K • y) = 0 := by
  apply Subtype.ext
  change e2 K ⟨0⟩ • (β2Elt K • y) = 0
  rw [← mul_smul, e2_mul_β2_ne K (by decide), zero_smul]

private lemma proj2Fun_β2_1 (B : ModuleCat.{0} (A2 K)) (y : B) :
    proj2Fun K B ⟨1⟩ (β2Elt K • y) = 0 := by
  apply Subtype.ext
  change e2 K ⟨1⟩ • (β2Elt K • y) = 0
  rw [← mul_smul, e2_mul_β2_ne K (by decide), zero_smul]

private lemma proj2Fun_β2_2 (B : ModuleCat.{0} (A2 K)) (y : B) :
    proj2Fun K B ⟨2⟩ (β2Elt K • y) = β2Map K B (proj2Fun K B ⟨0⟩ y) := by
  apply Subtype.ext
  change e2 K ⟨2⟩ • (β2Elt K • y) = β2Elt K • (e2 K ⟨0⟩ • y)
  rw [← mul_smul, ← mul_smul, e2_mul_β2, β2_mul_e2]

private lemma proj2Fun_γ2_0 (B : ModuleCat.{0} (A2 K)) (y : B) :
    proj2Fun K B ⟨0⟩ (γ2Elt K • y) = 0 := by
  apply Subtype.ext
  change e2 K ⟨0⟩ • (γ2Elt K • y) = 0
  rw [← mul_smul, e2_mul_γ2_ne K (by decide), zero_smul]

private lemma proj2Fun_γ2_1 (B : ModuleCat.{0} (A2 K)) (y : B) :
    proj2Fun K B ⟨1⟩ (γ2Elt K • y) = γ2Map K B (proj2Fun K B ⟨2⟩ y) := by
  apply Subtype.ext
  change e2 K ⟨1⟩ • (γ2Elt K • y) = γ2Elt K • (e2 K ⟨2⟩ • y)
  rw [← mul_smul, ← mul_smul, e2_mul_γ2, γ2_mul_e2]

private lemma proj2Fun_γ2_2 (B : ModuleCat.{0} (A2 K)) (y : B) :
    proj2Fun K B ⟨2⟩ (γ2Elt K • y) = 0 := by
  apply Subtype.ext
  change e2 K ⟨2⟩ • (γ2Elt K • y) = 0
  rw [← mul_smul, e2_mul_γ2_ne K (by decide), zero_smul]

private noncomputable def zVal0 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (i : ℤ) :
    Z_objX K Y i →+ V2 K Y ⟨0⟩ i where
  toFun m := m.x0
  map_zero' := rfl
  map_add' _ _ := rfl

private noncomputable def zVal1 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (i : ℤ) :
    Z_objX K Y i →+ V2 K Y ⟨1⟩ i where
  toFun m := m.x1
  map_zero' := rfl
  map_add' _ _ := rfl

private noncomputable def zVal2 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (i : ℤ) :
    Z_objX K Y i →+
      V2 K Y ⟨0⟩ i × V2 K Y ⟨1⟩ i × V2 K Y ⟨2⟩ i × V2 K Y ⟨0⟩ (i - 1) × V2 K Y ⟨1⟩ (i - 1) where
  toFun m := m.x2
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma zVal_ext {Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ} {i : ℤ}
    {u v : Z_objX K Y i}
    (h0 : zVal0 K Y i u = zVal0 K Y i v)
    (h1 : zVal1 K Y i u = zVal1 K Y i v)
    (h2 : zVal2 K Y i u = zVal2 K Y i v) : u = v :=
  TriRep.ext h0 h1 h2

private lemma Z_objX_e2 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ) (m : Z_objX K Y n) :
    modAct K (Z_objX K Y n) (e2 K ⟨0⟩) m = ⟨m.x0, 0, 0⟩ ∧
      modAct K (Z_objX K Y n) (e2 K ⟨1⟩) m = ⟨0, m.x1, 0⟩ ∧
      modAct K (Z_objX K Y n) (e2 K ⟨2⟩) m = ⟨0, 0, m.x2⟩ :=
  mkA2Mod_e2 K _ _ _ _ m

private lemma Z_objX_arrows (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (m : Z_objX K Y n) :
    modAct K (Z_objX K Y n) (α2Elt K) m = ⟨m.x2.1, 0, 0⟩ ∧
      modAct K (Z_objX K Y n) (β2Elt K) m =
        ⟨0, 0, (0, γ2Map K (Y.X n) (β2Map K (Y.X n) m.x0), β2Map K (Y.X n) m.x0, 0, 0)⟩ ∧
      modAct K (Z_objX K Y n) (γ2Elt K) m = ⟨0, m.x2.2.1, 0⟩ :=
  mkA2Mod_arrows K _ _ _ _ m

private lemma zVal_smul_k (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (k : K) (m : Z_objX K Y n) :
    zVal0 K Y n ((algebraMap K (A2 K) k) • m) = k • zVal0 K Y n m ∧
      zVal1 K Y n ((algebraMap K (A2 K) k) • m) = k • zVal1 K Y n m ∧
      zVal2 K Y n ((algebraMap K (A2 K) k) • m) = k • zVal2 K Y n m :=
  ⟨by change zVal0 K Y n (modAct K (Z_objX K Y n) (algebraMap K (A2 K) k) m) = _; rw [Z_objX_smul_k]; rfl,
   by change zVal1 K Y n (modAct K (Z_objX K Y n) (algebraMap K (A2 K) k) m) = _; rw [Z_objX_smul_k]; rfl,
   by change zVal2 K Y n (modAct K (Z_objX K Y n) (algebraMap K (A2 K) k) m) = _; rw [Z_objX_smul_k]; rfl⟩

private lemma zVal_e2_0 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ) (m : Z_objX K Y n) :
    zVal0 K Y n (e2 K ⟨0⟩ • m) = zVal0 K Y n m ∧
      zVal1 K Y n (e2 K ⟨0⟩ • m) = 0 ∧
      zVal2 K Y n (e2 K ⟨0⟩ • m) = 0 :=
  ⟨by change zVal0 K Y n (modAct K (Z_objX K Y n) (e2 K ⟨0⟩) m) = _; rw [(Z_objX_e2 K Y n m).1]; rfl,
   by change zVal1 K Y n (modAct K (Z_objX K Y n) (e2 K ⟨0⟩) m) = _; rw [(Z_objX_e2 K Y n m).1]; rfl,
   by change zVal2 K Y n (modAct K (Z_objX K Y n) (e2 K ⟨0⟩) m) = _; rw [(Z_objX_e2 K Y n m).1]; rfl⟩

private lemma zVal_e2_1 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ) (m : Z_objX K Y n) :
    zVal0 K Y n (e2 K ⟨1⟩ • m) = 0 ∧
      zVal1 K Y n (e2 K ⟨1⟩ • m) = zVal1 K Y n m ∧
      zVal2 K Y n (e2 K ⟨1⟩ • m) = 0 :=
  ⟨by change zVal0 K Y n (modAct K (Z_objX K Y n) (e2 K ⟨1⟩) m) = _; rw [(Z_objX_e2 K Y n m).2.1]; rfl,
   by change zVal1 K Y n (modAct K (Z_objX K Y n) (e2 K ⟨1⟩) m) = _; rw [(Z_objX_e2 K Y n m).2.1]; rfl,
   by change zVal2 K Y n (modAct K (Z_objX K Y n) (e2 K ⟨1⟩) m) = _; rw [(Z_objX_e2 K Y n m).2.1]; rfl⟩

private lemma zVal_e2_2 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ) (m : Z_objX K Y n) :
    zVal0 K Y n (e2 K ⟨2⟩ • m) = 0 ∧
      zVal1 K Y n (e2 K ⟨2⟩ • m) = 0 ∧
      zVal2 K Y n (e2 K ⟨2⟩ • m) = zVal2 K Y n m :=
  ⟨by change zVal0 K Y n (modAct K (Z_objX K Y n) (e2 K ⟨2⟩) m) = _; rw [(Z_objX_e2 K Y n m).2.2]; rfl,
   by change zVal1 K Y n (modAct K (Z_objX K Y n) (e2 K ⟨2⟩) m) = _; rw [(Z_objX_e2 K Y n m).2.2]; rfl,
   by change zVal2 K Y n (modAct K (Z_objX K Y n) (e2 K ⟨2⟩) m) = _; rw [(Z_objX_e2 K Y n m).2.2]; rfl⟩

private lemma zVal_α2 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ) (m : Z_objX K Y n) :
    zVal0 K Y n (α2Elt K • m) = (zVal2 K Y n m).1 ∧
      zVal1 K Y n (α2Elt K • m) = 0 ∧
      zVal2 K Y n (α2Elt K • m) = 0 :=
  ⟨by change zVal0 K Y n (modAct K (Z_objX K Y n) (α2Elt K) m) = _; rw [(Z_objX_arrows K Y n m).1]; rfl,
   by change zVal1 K Y n (modAct K (Z_objX K Y n) (α2Elt K) m) = _; rw [(Z_objX_arrows K Y n m).1]; rfl,
   by change zVal2 K Y n (modAct K (Z_objX K Y n) (α2Elt K) m) = _; rw [(Z_objX_arrows K Y n m).1]; rfl⟩

private lemma zVal_β2 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ) (m : Z_objX K Y n) :
    zVal0 K Y n (β2Elt K • m) = 0 ∧
      zVal1 K Y n (β2Elt K • m) = 0 ∧
      zVal2 K Y n (β2Elt K • m) =
        (0, γ2Map K (Y.X n) (β2Map K (Y.X n) (zVal0 K Y n m)),
          β2Map K (Y.X n) (zVal0 K Y n m), 0, 0) :=
  ⟨by change zVal0 K Y n (modAct K (Z_objX K Y n) (β2Elt K) m) = _; rw [(Z_objX_arrows K Y n m).2.1]; rfl,
   by change zVal1 K Y n (modAct K (Z_objX K Y n) (β2Elt K) m) = _; rw [(Z_objX_arrows K Y n m).2.1]; rfl,
   by change zVal2 K Y n (modAct K (Z_objX K Y n) (β2Elt K) m) = _; rw [(Z_objX_arrows K Y n m).2.1]; rfl⟩

private lemma zVal_γ2 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ) (m : Z_objX K Y n) :
    zVal0 K Y n (γ2Elt K • m) = 0 ∧
      zVal1 K Y n (γ2Elt K • m) = (zVal2 K Y n m).2.1 ∧
      zVal2 K Y n (γ2Elt K • m) = 0 :=
  ⟨by change zVal0 K Y n (modAct K (Z_objX K Y n) (γ2Elt K) m) = _; rw [(Z_objX_arrows K Y n m).2.2]; rfl,
   by change zVal1 K Y n (modAct K (Z_objX K Y n) (γ2Elt K) m) = _; rw [(Z_objX_arrows K Y n m).2.2]; rfl,
   by change zVal2 K Y n (modAct K (Z_objX K Y n) (γ2Elt K) m) = _; rw [(Z_objX_arrows K Y n m).2.2]; rfl⟩

private lemma zVal0_Z_objD_pos (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) (m : Z_objX K Y i) :
    zVal0 K Y j (Z_objD_pos K Y h m) = p2Map K ⟨0⟩ (Y.d i j) (zVal0 K Y i m) := rfl

private lemma zVal1_Z_objD_pos (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) (m : Z_objX K Y i) :
    zVal1 K Y j (Z_objD_pos K Y h m) = p2Map K ⟨1⟩ (Y.d i j) (zVal1 K Y i m) := rfl

private lemma zVal2_Z_objD_pos (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) (m : Z_objX K Y i) :
    zVal2 K Y j (Z_objD_pos K Y h m) =
      (p2Map K ⟨0⟩ (Y.d i j) (zVal2 K Y i m).1,
       p2Map K ⟨1⟩ (Y.d i j) (zVal2 K Y i m).2.1,
       p2Map K ⟨2⟩ (Y.d i j) (zVal2 K Y i m).2.2.1,
       p2Map K ⟨0⟩ (shiftCast Y (by omega : i = j - 1))
         ((zVal2 K Y i m).1 - α2Map K (Y.X i) (zVal2 K Y i m).2.2.1) -
         p2Map K ⟨0⟩ (Y.d (i - 1) (j - 1)) (zVal2 K Y i m).2.2.2.1,
       p2Map K ⟨1⟩ (shiftCast Y (by omega : i = j - 1))
         ((zVal2 K Y i m).2.1 - γ2Map K (Y.X i) (zVal2 K Y i m).2.2.1) -
         p2Map K ⟨1⟩ (Y.d (i - 1) (j - 1)) (zVal2 K Y i m).2.2.2.2) := rfl

private lemma zVal0_Z_map_f {Y₁ Y₂ : CochainComplex (ModuleCat.{0} (A2 K)) ℤ}
    (g : Y₁ ⟶ Y₂) (n : ℤ) (m : Z_objX K Y₁ n) :
    zVal0 K Y₂ n (Z_map_f K g n m) = p2Map K ⟨0⟩ (g.f n) (zVal0 K Y₁ n m) := rfl

private lemma zVal1_Z_map_f {Y₁ Y₂ : CochainComplex (ModuleCat.{0} (A2 K)) ℤ}
    (g : Y₁ ⟶ Y₂) (n : ℤ) (m : Z_objX K Y₁ n) :
    zVal1 K Y₂ n (Z_map_f K g n m) = p2Map K ⟨1⟩ (g.f n) (zVal1 K Y₁ n m) := rfl

private lemma zVal2_Z_map_f {Y₁ Y₂ : CochainComplex (ModuleCat.{0} (A2 K)) ℤ}
    (g : Y₁ ⟶ Y₂) (n : ℤ) (m : Z_objX K Y₁ n) :
    zVal2 K Y₂ n (Z_map_f K g n m) =
      (p2Map K ⟨0⟩ (g.f n) (zVal2 K Y₁ n m).1,
       p2Map K ⟨1⟩ (g.f n) (zVal2 K Y₁ n m).2.1,
       p2Map K ⟨2⟩ (g.f n) (zVal2 K Y₁ n m).2.2.1,
       p2Map K ⟨0⟩ (g.f (n - 1)) (zVal2 K Y₁ n m).2.2.2.1,
       p2Map K ⟨1⟩ (g.f (n - 1)) (zVal2 K Y₁ n m).2.2.2.2) := rfl

private noncomputable def zProj0 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (i : ℤ) :
    (((U2 K).mapHomologicalComplex _).obj (Z_obj K Y)).X i →ₗ[K] V2 K Y ⟨0⟩ i :=
  projTri2_0 K

private noncomputable def zProj1 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (i : ℤ) :
    (((U2 K).mapHomologicalComplex _).obj (Z_obj K Y)).X i →ₗ[K] V2 K Y ⟨1⟩ i :=
  projTri2_1 K

private noncomputable def zProj2 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (i : ℤ) :
    (((U2 K).mapHomologicalComplex _).obj (Z_obj K Y)).X i →ₗ[K]
      V2 K Y ⟨0⟩ i × V2 K Y ⟨1⟩ i × V2 K Y ⟨2⟩ i × V2 K Y ⟨0⟩ (i - 1) × V2 K Y ⟨1⟩ (i - 1) :=
  projTri2_2 K

private lemma tri_ext_U2_Z {Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ} {i : ℤ}
    {u v : (((U2 K).mapHomologicalComplex _).obj (Z_obj K Y)).X i}
    (h0 : zProj0 K Y i u = zProj0 K Y i v)
    (h1 : zProj1 K Y i u = zProj1 K Y i v)
    (h2 : zProj2 K Y i u = zProj2 K Y i v) : u = v :=
  TriRep.ext h0 h1 h2

private noncomputable def U2_Z_objD (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) :
    (((U2 K).mapHomologicalComplex _).obj (Z_obj K Y)).X i ⟶
      (((U2 K).mapHomologicalComplex _).obj (Z_obj K Y)).X j :=
  (U2 K).map (Z_objD_pos K Y h)

private lemma U2_Z_obj_d_eq (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) :
    (((U2 K).mapHomologicalComplex _).obj (Z_obj K Y)).d i j = U2_Z_objD K Y h :=
  congrArg (CategoryTheory.Functor.map (U2 K)) (Z_objD_eq K Y h)

private lemma zProj0_U2_Z_objD (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) (m : (((U2 K).mapHomologicalComplex _).obj (Z_obj K Y)).X i) :
    zProj0 K Y j ((U2_Z_objD K Y h).hom m) = p2Map K ⟨0⟩ (Y.d i j) (zProj0 K Y i m) := rfl

private lemma zProj1_U2_Z_objD (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) (m : (((U2 K).mapHomologicalComplex _).obj (Z_obj K Y)).X i) :
    zProj1 K Y j ((U2_Z_objD K Y h).hom m) = p2Map K ⟨1⟩ (Y.d i j) (zProj1 K Y i m) := rfl

private lemma zProj2_U2_Z_objD (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) (m : (((U2 K).mapHomologicalComplex _).obj (Z_obj K Y)).X i) :
    zProj2 K Y j ((U2_Z_objD K Y h).hom m) =
      (p2Map K ⟨0⟩ (Y.d i j) (zProj2 K Y i m).1,
       p2Map K ⟨1⟩ (Y.d i j) (zProj2 K Y i m).2.1,
       p2Map K ⟨2⟩ (Y.d i j) (zProj2 K Y i m).2.2.1,
       p2Map K ⟨0⟩ (shiftCast Y (by omega : i = j - 1))
         ((zProj2 K Y i m).1 - α2Map K (Y.X i) (zProj2 K Y i m).2.2.1) -
         p2Map K ⟨0⟩ (Y.d (i - 1) (j - 1)) (zProj2 K Y i m).2.2.2.1,
       p2Map K ⟨1⟩ (shiftCast Y (by omega : i = j - 1))
         ((zProj2 K Y i m).2.1 - γ2Map K (Y.X i) (zProj2 K Y i m).2.2.1) -
         p2Map K ⟨1⟩ (Y.d (i - 1) (j - 1)) (zProj2 K Y i m).2.2.2.2) := rfl

private noncomputable def qBar_f (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ) :
    Y.X n ⟶ Z_objX K Y n :=
  let u₀ := proj2Fun K (Y.X n) ⟨0⟩
  let u₁ := proj2Fun K (Y.X n) ⟨1⟩
  let u₂ := proj2Fun K (Y.X n) ⟨2⟩
  let gFun : Y.X n →+ Z_objX K Y n :=
    { toFun := fun y =>
        ⟨u₀ y, u₁ y, (α2Map K (Y.X n) (u₂ y), γ2Map K (Y.X n) (u₂ y), u₂ y, 0, 0)⟩
      map_zero' := by
        refine TriRep.ext ?_ ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
        · change u₀ 0 = 0; exact map_zero u₀
        · change u₁ 0 = 0; exact map_zero u₁
        · change α2Map K (Y.X n) (u₂ 0) = 0; simp only [map_zero]
        · change γ2Map K (Y.X n) (u₂ 0) = 0; simp only [map_zero]
        · change u₂ 0 = 0; exact map_zero u₂
        · rfl
        · rfl
      map_add' := fun a b => by
        refine TriRep.ext ?_ ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
        · change u₀ (a + b) = u₀ a + u₀ b; exact map_add u₀ a b
        · change u₁ (a + b) = u₁ a + u₁ b; exact map_add u₁ a b
        · change α2Map K (Y.X n) (u₂ (a + b)) = α2Map K (Y.X n) (u₂ a) + α2Map K (Y.X n) (u₂ b)
          simp only [map_add]
        · change γ2Map K (Y.X n) (u₂ (a + b)) = γ2Map K (Y.X n) (u₂ a) + γ2Map K (Y.X n) (u₂ b)
          simp only [map_add]
        · change u₂ (a + b) = u₂ a + u₂ b; exact map_add u₂ a b
        · change (0 : V2 K Y ⟨0⟩ (n - 1)) = 0 + 0; rw [add_zero]
        · change (0 : V2 K Y ⟨1⟩ (n - 1)) = 0 + 0; rw [add_zero] }
  have hg (y : Y.X n) :
      zVal0 K Y n (gFun y) = u₀ y ∧
        zVal1 K Y n (gFun y) = u₁ y ∧
        zVal2 K Y n (gFun y) = (α2Map K (Y.X n) (u₂ y), γ2Map K (Y.X n) (u₂ y), u₂ y, 0, 0) :=
    ⟨rfl, rfl, rfl⟩
  ModuleCat.ofHom (X := Y.X n) (Y := Z_objX K Y n)
    { toFun := gFun
      map_add' := gFun.map_add
      map_smul' := fun r y => by
        refine mod_linear_of_gens K (I2 K) (Y.X n) (Z_objX K Y n) gFun
          (fun k x => ?_) (fun v x => ?_) (fun {u v} e x => ?_) r y
        · change gFun (algebraMap K (A2 K) k • x) = algebraMap K (A2 K) k • gFun x
          refine zVal_ext K ?_ ?_ ?_
          · rw [(hg _).1, (zVal_smul_k K Y n k _).1, (hg x).1]; exact proj2Fun_smul_k K (Y.X n) ⟨0⟩ k x
          · rw [(hg _).2.1, (zVal_smul_k K Y n k _).2.1, (hg x).2.1]; exact proj2Fun_smul_k K (Y.X n) ⟨1⟩ k x
          · rw [(hg _).2.2, (zVal_smul_k K Y n k _).2.2, (hg x).2.2]
            refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
            · dsimp only [Prod.smul_fst]; rw [proj2Fun_smul_k, map_smul]
            · dsimp only [Prod.smul_fst, Prod.smul_snd]; rw [proj2Fun_smul_k, map_smul]
            · dsimp only [Prod.smul_fst, Prod.smul_snd]; exact proj2Fun_smul_k K (Y.X n) ⟨2⟩ k x
            · simp [Prod.smul_mk]
            · simp [Prod.smul_mk]
        · fin_cases v
          · change gFun (e2 K ⟨0⟩ • x) = e2 K ⟨0⟩ • gFun x
            refine zVal_ext K ?_ ?_ ?_
            · rw [(hg _).1, (zVal_e2_0 K Y n _).1, (hg x).1, proj2Fun_e2]; rfl
            · rw [(hg _).2.1, (zVal_e2_0 K Y n _).2.1, proj2Fun_e2]; rfl
            · rw [(hg _).2.2, (zVal_e2_0 K Y n _).2.2, proj2Fun_e2]; simp
          · change gFun (e2 K ⟨1⟩ • x) = e2 K ⟨1⟩ • gFun x
            refine zVal_ext K ?_ ?_ ?_
            · rw [(hg _).1, (zVal_e2_1 K Y n _).1, proj2Fun_e2]; rfl
            · rw [(hg _).2.1, (zVal_e2_1 K Y n _).2.1, (hg x).2.1, proj2Fun_e2]; rfl
            · rw [(hg _).2.2, (zVal_e2_1 K Y n _).2.2, proj2Fun_e2]; simp
          · change gFun (e2 K ⟨2⟩ • x) = e2 K ⟨2⟩ • gFun x
            refine zVal_ext K ?_ ?_ ?_
            · rw [(hg _).1, (zVal_e2_2 K Y n _).1, proj2Fun_e2]; rfl
            · rw [(hg _).2.1, (zVal_e2_2 K Y n _).2.1, proj2Fun_e2]; rfl
            · rw [(hg _).2.2, (zVal_e2_2 K Y n _).2.2, (hg x).2.2, proj2Fun_e2]; rfl
        · change Q2Hom u v at e
          cases e
          · change gFun (α2Elt K • x) = α2Elt K • gFun x
            refine zVal_ext K ?_ ?_ ?_
            · rw [(hg _).1, (zVal_α2 K Y n _).1, (hg x).2.2]; exact proj2Fun_α2_0 K (Y.X n) x
            · rw [(hg _).2.1, (zVal_α2 K Y n _).2.1]; exact proj2Fun_α2_1 K (Y.X n) x
            · rw [(hg _).2.2, (zVal_α2 K Y n _).2.2, proj2Fun_α2_2]; simp
          · change gFun (β2Elt K • x) = β2Elt K • gFun x
            refine zVal_ext K ?_ ?_ ?_
            · rw [(hg _).1, (zVal_β2 K Y n _).1]; exact proj2Fun_β2_0 K (Y.X n) x
            · rw [(hg _).2.1, (zVal_β2 K Y n _).2.1]; exact proj2Fun_β2_1 K (Y.X n) x
            · rw [(hg _).2.2, (zVal_β2 K Y n _).2.2, (hg x).1, proj2Fun_β2_2]
              have hαβ := LinearMap.congr_fun (α2Map_comp_β2Map K (Y.X n)) (u₀ x)
              simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hαβ
              rw [hαβ]
          · change gFun (γ2Elt K • x) = γ2Elt K • gFun x
            refine zVal_ext K ?_ ?_ ?_
            · rw [(hg _).1, (zVal_γ2 K Y n _).1]; exact proj2Fun_γ2_0 K (Y.X n) x
            · rw [(hg _).2.1, (zVal_γ2 K Y n _).2.1, (hg x).2.2]; exact proj2Fun_γ2_1 K (Y.X n) x
            · rw [(hg _).2.2, (zVal_γ2 K Y n _).2.2, proj2Fun_γ2_2]; simp }

private lemma zVal0_qBar_f (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ) (y : Y.X n) :
    zVal0 K Y n (qBar_f K Y n y) = proj2Fun K (Y.X n) ⟨0⟩ y := rfl

private lemma zVal1_qBar_f (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ) (y : Y.X n) :
    zVal1 K Y n (qBar_f K Y n y) = proj2Fun K (Y.X n) ⟨1⟩ y := rfl

private lemma zVal2_qBar_f (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ) (y : Y.X n) :
    zVal2 K Y n (qBar_f K Y n y) =
      (α2Map K (Y.X n) (proj2Fun K (Y.X n) ⟨2⟩ y),
       γ2Map K (Y.X n) (proj2Fun K (Y.X n) ⟨2⟩ y),
       proj2Fun K (Y.X n) ⟨2⟩ y, 0, 0) := rfl

private lemma proj2Fun_map {M N : ModuleCat.{0} (A2 K)} (g : M ⟶ N) (v : Q2V) (y : M) :
    proj2Fun K N v (g y) = p2Map K v g (proj2Fun K M v y) :=
  (p2Map_proj2 K v g y).symm

private noncomputable def qBar_app (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) :
    Y ⟶ Z_obj K Y where
  f n := qBar_f K Y n
  comm' i j hij := by
    change i + 1 = j at hij
    dsimp [Z_obj]
    rw [Z_objD_eq K Y hij]
    refine ModuleCat.hom_ext (LinearMap.ext fun y => zVal_ext K ?_ ?_ ?_)
    · dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      change zVal0 K Y j (Z_objD_pos K Y hij (qBar_f K Y i y)) =
        zVal0 K Y j (qBar_f K Y j (Y.d i j y))
      rw [zVal0_Z_objD_pos, zVal0_qBar_f, zVal0_qBar_f, proj2Fun_map]
    · dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      change zVal1 K Y j (Z_objD_pos K Y hij (qBar_f K Y i y)) =
        zVal1 K Y j (qBar_f K Y j (Y.d i j y))
      rw [zVal1_Z_objD_pos, zVal1_qBar_f, zVal1_qBar_f, proj2Fun_map]
    · dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      change zVal2 K Y j (Z_objD_pos K Y hij (qBar_f K Y i y)) =
        zVal2 K Y j (qBar_f K Y j (Y.d i j y))
      rw [zVal2_qBar_f, zVal2_Z_objD_pos, zVal2_qBar_f]
      dsimp only [Prod.fst, Prod.snd]
      have hα := LinearMap.congr_fun (α2Map_nat K (Y.d i j)) (proj2Fun K (Y.X i) ⟨2⟩ y)
      have hγ := LinearMap.congr_fun (γ2Map_nat K (Y.d i j)) (proj2Fun K (Y.X i) ⟨2⟩ y)
      simp only [LinearMap.comp_apply] at hα hγ
      rw [proj2Fun_map, hα, hγ]
      simp

private lemma zProj0_qBar_app (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (y : (((U2 K).mapHomologicalComplex _).obj Y).X n) :
    zProj0 K Y n ((((U2 K).mapHomologicalComplex _).map (qBar_app K Y)).f n |>.hom y) =
      uProj2 K Y ⟨0⟩ n y := rfl

private lemma zProj1_qBar_app (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (y : (((U2 K).mapHomologicalComplex _).obj Y).X n) :
    zProj1 K Y n ((((U2 K).mapHomologicalComplex _).map (qBar_app K Y)).f n |>.hom y) =
      uProj2 K Y ⟨1⟩ n y := rfl

private lemma zProj2_qBar_app (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (y : (((U2 K).mapHomologicalComplex _).obj Y).X n) :
    zProj2 K Y n ((((U2 K).mapHomologicalComplex _).map (qBar_app K Y)).f n |>.hom y) =
      (α2Map K (Y.X n) (uProj2 K Y ⟨2⟩ n y),
       γ2Map K (Y.X n) (uProj2 K Y ⟨2⟩ n y),
       uProj2 K Y ⟨2⟩ n y, 0, 0) := rfl

private noncomputable def qBar : 𝟭 _ ⟶ Z_ch K where
  app Y := qBar_app K Y
  naturality {Y₁ Y₂} g := by
    refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun y => zVal_ext K ?_ ?_ ?_)
    · dsimp only [Z_ch, qBar_app, HomologicalComplex.comp_f, CategoryTheory.Functor.id_obj,
        CategoryTheory.Functor.id_map, ModuleCat.hom_comp, LinearMap.comp_apply]
      change zVal0 K Y₂ n (qBar_f K Y₂ n (g.f n y)) = zVal0 K Y₂ n (Z_map_f K g n (qBar_f K Y₁ n y))
      rw [zVal0_qBar_f, zVal0_Z_map_f, zVal0_qBar_f, proj2Fun_map]
    · dsimp only [Z_ch, qBar_app, HomologicalComplex.comp_f, CategoryTheory.Functor.id_obj,
        CategoryTheory.Functor.id_map, ModuleCat.hom_comp, LinearMap.comp_apply]
      change zVal1 K Y₂ n (qBar_f K Y₂ n (g.f n y)) = zVal1 K Y₂ n (Z_map_f K g n (qBar_f K Y₁ n y))
      rw [zVal1_qBar_f, zVal1_Z_map_f, zVal1_qBar_f, proj2Fun_map]
    · dsimp only [Z_ch, qBar_app, HomologicalComplex.comp_f, CategoryTheory.Functor.id_obj,
        CategoryTheory.Functor.id_map, ModuleCat.hom_comp, LinearMap.comp_apply]
      change zVal2 K Y₂ n (qBar_f K Y₂ n (g.f n y)) = zVal2 K Y₂ n (Z_map_f K g n (qBar_f K Y₁ n y))
      rw [zVal2_qBar_f, zVal2_Z_map_f, zVal2_qBar_f]
      dsimp only [Prod.fst, Prod.snd]
      have hα := LinearMap.congr_fun (α2Map_nat K (g.f n)) (proj2Fun K (Y₁.X n) ⟨2⟩ y)
      have hγ := LinearMap.congr_fun (γ2Map_nat K (g.f n)) (proj2Fun K (Y₁.X n) ⟨2⟩ y)
      simp only [LinearMap.comp_apply] at hα hγ
      rw [proj2Fun_map, hα, hγ]
      simp

private noncomputable def qBar_ret_f (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ) :
    (((U2 K).mapHomologicalComplex _).obj (Z_obj K Y)).X n ⟶
      (((U2 K).mapHomologicalComplex _).obj Y).X n :=
  let fLin : (((U2 K).mapHomologicalComplex _).obj (Z_obj K Y)).X n →ₗ[K]
      (((U2 K).mapHomologicalComplex _).obj Y).X n :=
    ((incl2 K ⟨0⟩).app (Y.X n)).hom.comp (zProj0 K Y n) +
      ((incl2 K ⟨1⟩).app (Y.X n)).hom.comp (zProj1 K Y n) +
      ((incl2 K ⟨2⟩).app (Y.X n)).hom.comp
        ((LinearMap.fst _ _ _).comp ((LinearMap.snd _ _ _).comp ((LinearMap.snd _ _ _).comp
          (zProj2 K Y n))))
  ModuleCat.ofHom
    (X := (((U2 K).mapHomologicalComplex _).obj (Z_obj K Y)).X n)
    (Y := (((U2 K).mapHomologicalComplex _).obj Y).X n)
    fLin

private lemma qBar_ret_f_apply (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (m : (((U2 K).mapHomologicalComplex _).obj (Z_obj K Y)).X n) :
    (qBar_ret_f K Y n).hom m =
      val2U K ⟨0⟩ n (zProj0 K Y n m) + val2U K ⟨1⟩ n (zProj1 K Y n m) +
        val2U K ⟨2⟩ n (zProj2 K Y n m).2.2.1 := rfl

private noncomputable def qBar_ret (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) :
    ((U2 K).mapHomologicalComplex _).obj (Z_obj K Y) ⟶
      ((U2 K).mapHomologicalComplex _).obj Y where
  f n := qBar_ret_f K Y n
  comm' i j hij := by
    by_cases h : i + 1 = j
    · refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
      dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      rw [U2_Z_obj_d_eq K Y h, U2_obj_d_eq K Y i j]
      rw [qBar_ret_f_apply, qBar_ret_f_apply, zProj0_U2_Z_objD, zProj1_U2_Z_objD, zProj2_U2_Z_objD]
      dsimp only [Prod.fst, Prod.snd]
      rw [map_add, map_add]
      rfl
    · rw [(((U2 K).mapHomologicalComplex _).obj (Z_obj K Y)).shape i j h,
        (((U2 K).mapHomologicalComplex _).obj Y).shape i j h]
      simp

private noncomputable def qBar_hom_pos (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : j + 1 = i) :
    (((U2 K).mapHomologicalComplex _).obj (Z_obj K Y)).X i ⟶
      (((U2 K).mapHomologicalComplex _).obj (Z_obj K Y)).X j :=
  mkTriRepHom2 K
    0
    0
    (((p2Map K ⟨0⟩ (shiftCast Y (by omega : i - 1 = j))).comp
        ((LinearMap.fst _ _ _).comp ((LinearMap.snd _ _ _).comp ((LinearMap.snd _ _ _).comp
          ((LinearMap.snd _ _ _).comp (zProj2 K Y i)))))).prod
      (((p2Map K ⟨1⟩ (shiftCast Y (by omega : i - 1 = j))).comp
          ((LinearMap.snd _ _ _).comp ((LinearMap.snd _ _ _).comp ((LinearMap.snd _ _ _).comp
            ((LinearMap.snd _ _ _).comp (zProj2 K Y i)))))).prod
        ((0 : _ →ₗ[K] _).prod ((0 : _ →ₗ[K] _).prod (0 : _ →ₗ[K] _)))))

private lemma zProj0_qBar_hom_pos (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : j + 1 = i)
    (m : (((U2 K).mapHomologicalComplex _).obj (Z_obj K Y)).X i) :
    zProj0 K Y j ((qBar_hom_pos K Y h).hom m) = 0 := rfl

private lemma zProj1_qBar_hom_pos (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : j + 1 = i)
    (m : (((U2 K).mapHomologicalComplex _).obj (Z_obj K Y)).X i) :
    zProj1 K Y j ((qBar_hom_pos K Y h).hom m) = 0 := rfl

private lemma zProj2_qBar_hom_pos (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : j + 1 = i)
    (m : (((U2 K).mapHomologicalComplex _).obj (Z_obj K Y)).X i) :
    zProj2 K Y j ((qBar_hom_pos K Y h).hom m) =
      (p2Map K ⟨0⟩ (shiftCast Y (by omega : i - 1 = j)) (zProj2 K Y i m).2.2.2.1,
       p2Map K ⟨1⟩ (shiftCast Y (by omega : i - 1 = j)) (zProj2 K Y i m).2.2.2.2,
       0, 0, 0) := rfl

private lemma qBar_app_quasiIso (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) :
    QuasiIso (qBar_app K Y) := by
  refine (HomologicalComplex.quasiIso_map_iff_of_preservesHomology (qBar_app K Y) (U2 K)).mp ?_
  let heq : HomotopyEquiv
      (((U2 K).mapHomologicalComplex _).obj Y)
      (((U2 K).mapHomologicalComplex _).obj (Z_obj K Y)) :=
    { hom := ((U2 K).mapHomologicalComplex _).map (qBar_app K Y)
      inv := qBar_ret K Y
      homotopyHomInvId := Homotopy.ofEq (by
        refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
        dsimp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.hom_comp,
          ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply,
          CategoryTheory.Functor.mapHomologicalComplex_map_f]
        change (qBar_ret_f K Y n).hom
          ((((U2 K).mapHomologicalComplex _).map (qBar_app K Y)).f n |>.hom y) = y
        rw [qBar_ret_f_apply, zProj0_qBar_app, zProj1_qBar_app, zProj2_qBar_app]
        exact decomp2_val2U K Y n y)
      homotopyInvHomId := Homotopy.symm
        { hom := fun i j => if h : j + 1 = i then qBar_hom_pos K Y h else 0
          zero := fun i j hij => dif_neg hij
          comm := fun i => by
            refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
            dsimp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
              HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
            rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) by change i + 1 = i + 1; rfl),
              prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i by change (i - 1) + 1 = i; omega)]
            dsimp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
              CategoryTheory.Functor.mapHomologicalComplex_map_f]
            rw [dif_pos (rfl : i + 1 = i + 1), dif_pos (by omega : (i - 1) + 1 = i)]
            rw [U2_Z_obj_d_eq K Y (rfl : i + 1 = i + 1),
              U2_Z_obj_d_eq K Y (by omega : (i - 1) + 1 = i)]
            refine tri_ext_U2_Z K ?_ ?_ ?_
            · rw [map_add (zProj0 K Y i), map_add (zProj0 K Y i),
                zProj0_qBar_hom_pos, zProj0_U2_Z_objD, zProj0_qBar_hom_pos,
                map_zero, zero_add, zero_add, zProj0_qBar_app]
              change zProj0 K Y i m = uProj2 K Y ⟨0⟩ i ((qBar_ret_f K Y i).hom m)
              rw [qBar_ret_f_apply, uProj2_val2U_sum_0]
            · rw [map_add (zProj1 K Y i), map_add (zProj1 K Y i),
                zProj1_qBar_hom_pos, zProj1_U2_Z_objD, zProj1_qBar_hom_pos,
                map_zero, zero_add, zero_add, zProj1_qBar_app]
              change zProj1 K Y i m = uProj2 K Y ⟨1⟩ i ((qBar_ret_f K Y i).hom m)
              rw [qBar_ret_f_apply, uProj2_val2U_sum_1]
            · simp only [map_add (zProj2 K Y i), zProj2_qBar_hom_pos, zProj2_U2_Z_objD, zProj2_qBar_app]
              rw [show (qBar_ret K Y).f i = qBar_ret_f K Y i from rfl, qBar_ret_f_apply, uProj2_val2U_sum_2]
              refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
              · dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst, Prod.snd]
                have hd0 : p2Map K ⟨0⟩ (shiftCast Y (by omega : (i + 1) - 1 = i))
                    (p2Map K ⟨0⟩ (Y.d (i - 1) ((i + 1) - 1)) (zProj2 K Y i m).2.2.2.1) =
                    p2Map K ⟨0⟩ (Y.d (i - 1) i) (zProj2 K Y i m).2.2.2.1 := by
                  rw [p2Map_comp_apply, shiftCast_d Y rfl (by omega : (i + 1) - 1 = i),
                    shiftCast_rfl, Category.id_comp]
                have hd0' : p2Map K ⟨0⟩ (Y.d (i - 1) i)
                    (p2Map K ⟨0⟩ (shiftCast Y (by omega : i - 1 = i - 1)) (zProj2 K Y i m).2.2.2.1) =
                    p2Map K ⟨0⟩ (Y.d (i - 1) i) (zProj2 K Y i m).2.2.2.1 := by
                  rw [shiftCast_rfl, p2Map_id, LinearMap.id_apply]
                rw [map_sub, p2Map_comp_apply, shiftCast_comp, shiftCast_rfl, p2Map_id,
                  LinearMap.id_apply, hd0, hd0']
                abel
              · dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst, Prod.snd]
                have hd1 : p2Map K ⟨1⟩ (shiftCast Y (by omega : (i + 1) - 1 = i))
                    (p2Map K ⟨1⟩ (Y.d (i - 1) ((i + 1) - 1)) (zProj2 K Y i m).2.2.2.2) =
                    p2Map K ⟨1⟩ (Y.d (i - 1) i) (zProj2 K Y i m).2.2.2.2 := by
                  rw [p2Map_comp_apply, shiftCast_d Y rfl (by omega : (i + 1) - 1 = i),
                    shiftCast_rfl, Category.id_comp]
                have hd1' : p2Map K ⟨1⟩ (Y.d (i - 1) i)
                    (p2Map K ⟨1⟩ (shiftCast Y (by omega : i - 1 = i - 1)) (zProj2 K Y i m).2.2.2.2) =
                    p2Map K ⟨1⟩ (Y.d (i - 1) i) (zProj2 K Y i m).2.2.2.2 := by
                  rw [shiftCast_rfl, p2Map_id, LinearMap.id_apply]
                rw [map_sub, p2Map_comp_apply, shiftCast_comp, shiftCast_rfl, p2Map_id,
                  LinearMap.id_apply, hd1, hd1']
                abel
              · dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst, Prod.snd]
                simp [map_zero]
              · dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst, Prod.snd]
                simp only [map_zero, sub_zero, zero_add, add_zero, shiftCast_rfl, p2Map_id,
                  LinearMap.id_apply]
              · dsimp only [Prod.fst_add, Prod.snd_add, Prod.fst, Prod.snd]
                simp only [map_zero, sub_zero, zero_add, add_zero, shiftCast_rfl, p2Map_id,
                  LinearMap.id_apply] } }
  exact heq.quasiIso_hom

private lemma qBar_quasiIso (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) :
    QuasiIso ((qBar K).app Y) := qBar_app_quasiIso K Y

private lemma unG0_mkG0 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (y : V2 K Y ⟨0⟩ n) : unG0 K Y n (mkG0 K Y n y) = y := rfl

private lemma unG1_mkG1 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (y : V2 K Y ⟨1⟩ n × V2 K Y ⟨0⟩ n × V2 K Y ⟨0⟩ (n + 1)) :
    unG1 K Y n (mkG1 K Y n y) = y := rfl

private lemma unG2_mkG2 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (y : V2 K Y ⟨2⟩ (n + 1) × V2 K Y ⟨0⟩ n × V2 K Y ⟨1⟩ n) :
    unG2 K Y n (mkG2 K Y n y) = y := rfl

private lemma mkG0_unG0 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (x : V1 K (G_obj K Y) ⟨0⟩ n) : mkG0 K Y n (unG0 K Y n x) = x := by
  apply Subtype.ext
  have h := mkA1Mod_v0_x12 K _ _ _ _ x
  exact TriRep.ext rfl h.1.symm h.2.symm

private lemma mkG1_unG1 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (x : V1 K (G_obj K Y) ⟨1⟩ n) : mkG1 K Y n (unG1 K Y n x) = x := by
  apply Subtype.ext
  have h := mkA1Mod_v1_x02 K _ _ _ _ x
  exact TriRep.ext h.1.symm rfl h.2.symm

private lemma mkG2_unG2 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (x : V1 K (G_obj K Y) ⟨2⟩ n) : mkG2 K Y n (unG2 K Y n x) = x := by
  apply Subtype.ext
  have h := mkA1Mod_v2_x01 K _ _ _ _ x
  exact TriRep.ext h.1.symm h.2.symm rfl

private lemma unG0_p1Map_G_objD (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) (x : V1 K (G_obj K Y) ⟨0⟩ i) :
    unG0 K Y j (p1Map K ⟨0⟩ ((G_obj K Y).d i j) x) = p2Map K ⟨0⟩ (Y.d i j) (unG0 K Y i x) := by
  change ((G_obj K Y).d i j x.1).x0 = _
  dsimp only [G_obj]; rw [G_objD_eq K Y h]; rfl

private lemma unG1_p1Map_G_objD (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) (x : V1 K (G_obj K Y) ⟨1⟩ i) :
    unG1 K Y j (p1Map K ⟨1⟩ ((G_obj K Y).d i j) x) =
      (p2Map K ⟨1⟩ (Y.d i j) (unG1 K Y i x).1,
       p2Map K ⟨0⟩ (Y.d i j) (unG1 K Y i x).2.1 +
         p2Map K ⟨0⟩ (shiftCast Y h) (unG1 K Y i x).2.2,
       -(p2Map K ⟨0⟩ (Y.d (i + 1) (j + 1)) (unG1 K Y i x).2.2)) := by
  change ((G_obj K Y).d i j x.1).x1 = _
  dsimp only [G_obj]; rw [G_objD_eq K Y h]; rfl

private lemma unG2_p1Map_G_objD (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) (x : V1 K (G_obj K Y) ⟨2⟩ i) :
    unG2 K Y j (p1Map K ⟨2⟩ ((G_obj K Y).d i j) x) =
      (-(p2Map K ⟨2⟩ (Y.d (i + 1) (j + 1)) (unG2 K Y i x).1),
       p2Map K ⟨0⟩ (shiftCast Y h) (α2Map K (Y.X (i + 1)) (unG2 K Y i x).1) +
         p2Map K ⟨0⟩ (Y.d i j) (unG2 K Y i x).2.1,
       p2Map K ⟨1⟩ (shiftCast Y h) (γ2Map K (Y.X (i + 1)) (unG2 K Y i x).1) +
         p2Map K ⟨1⟩ (Y.d i j) (unG2 K Y i x).2.2) := by
  change ((G_obj K Y).d i j x.1).x2 = _
  dsimp only [G_obj]; rw [G_objD_eq K Y h]; rfl

private lemma unG0_p1Map_shiftCast (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i = j) (x : V1 K (G_obj K Y) ⟨0⟩ i) :
    unG0 K Y j (p1Map K ⟨0⟩ (shiftCast (G_obj K Y) h) x) =
      p2Map K ⟨0⟩ (shiftCast Y h) (unG0 K Y i x) :=
  congrArg TriRep.x0 (G_obj_shiftCast_apply K Y h x.1)

private lemma unG1_p1Map_shiftCast (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i = j) (x : V1 K (G_obj K Y) ⟨1⟩ i) :
    unG1 K Y j (p1Map K ⟨1⟩ (shiftCast (G_obj K Y) h) x) =
      (p2Map K ⟨1⟩ (shiftCast Y h) (unG1 K Y i x).1,
       p2Map K ⟨0⟩ (shiftCast Y h) (unG1 K Y i x).2.1,
       p2Map K ⟨0⟩ (shiftCast Y (congrArg (· + 1) h)) (unG1 K Y i x).2.2) :=
  congrArg TriRep.x1 (G_obj_shiftCast_apply K Y h x.1)

private lemma unG2_p1Map_shiftCast (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i = j) (x : V1 K (G_obj K Y) ⟨2⟩ i) :
    unG2 K Y j (p1Map K ⟨2⟩ (shiftCast (G_obj K Y) h) x) =
      (p2Map K ⟨2⟩ (shiftCast Y (congrArg (· + 1) h)) (unG2 K Y i x).1,
       p2Map K ⟨0⟩ (shiftCast Y h) (unG2 K Y i x).2.1,
       p2Map K ⟨1⟩ (shiftCast Y h) (unG2 K Y i x).2.2) :=
  congrArg TriRep.x2 (G_obj_shiftCast_apply K Y h x.1)

private lemma unG1_a1Map (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (x : V1 K (G_obj K Y) ⟨0⟩ n) :
    unG1 K Y n (a1Map K ((G_obj K Y).X n) x) =
      (γ2Map K (Y.X n) (β2Map K (Y.X n) (unG0 K Y n x)), -(unG0 K Y n x), 0) :=
  congrArg TriRep.x1 (G_objX_arrows K Y n x.1).1

private lemma unG2_b1Map (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (x : V1 K (G_obj K Y) ⟨1⟩ n) :
    unG2 K Y n (b1Map K ((G_obj K Y).X n) x) =
      (β2Map K (Y.X (n + 1)) (unG1 K Y n x).2.2, 0,
        (unG1 K Y n x).1 + γ2Map K (Y.X n) (β2Map K (Y.X n) (unG1 K Y n x).2.1)) :=
  congrArg TriRep.x2 (G_objX_arrows K Y n x.1).2.1

private lemma unG2_c1Map (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (x : V1 K (G_obj K Y) ⟨0⟩ n) :
    unG2 K Y n (c1Map K ((G_obj K Y).X n) x) = (0, unG0 K Y n x, 0) :=
  congrArg TriRep.x2 (G_objX_arrows K Y n x.1).2.2

private lemma unG0_p1Map_G_map {Y₁ Y₂ : CochainComplex (ModuleCat.{0} (A2 K)) ℤ}
    (g : Y₁ ⟶ Y₂) (n : ℤ) (x : V1 K (G_obj K Y₁) ⟨0⟩ n) :
    unG0 K Y₂ n (p1Map K ⟨0⟩ ((G_map K g).f n) x) = p2Map K ⟨0⟩ (g.f n) (unG0 K Y₁ n x) := rfl

private lemma unG1_p1Map_G_map {Y₁ Y₂ : CochainComplex (ModuleCat.{0} (A2 K)) ℤ}
    (g : Y₁ ⟶ Y₂) (n : ℤ) (x : V1 K (G_obj K Y₁) ⟨1⟩ n) :
    unG1 K Y₂ n (p1Map K ⟨1⟩ ((G_map K g).f n) x) =
      (p2Map K ⟨1⟩ (g.f n) (unG1 K Y₁ n x).1,
       p2Map K ⟨0⟩ (g.f n) (unG1 K Y₁ n x).2.1,
       p2Map K ⟨0⟩ (g.f (n + 1)) (unG1 K Y₁ n x).2.2) := rfl

private lemma unG2_p1Map_G_map {Y₁ Y₂ : CochainComplex (ModuleCat.{0} (A2 K)) ℤ}
    (g : Y₁ ⟶ Y₂) (n : ℤ) (x : V1 K (G_obj K Y₁) ⟨2⟩ n) :
    unG2 K Y₂ n (p1Map K ⟨2⟩ ((G_map K g).f n) x) =
      (p2Map K ⟨2⟩ (g.f (n + 1)) (unG2 K Y₁ n x).1,
       p2Map K ⟨0⟩ (g.f n) (unG2 K Y₁ n x).2.1,
       p2Map K ⟨1⟩ (g.f n) (unG2 K Y₁ n x).2.2) := rfl

private noncomputable def fVal0 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (i : ℤ) :
    F_objX K (G_obj K Y) i →+ V1 K (G_obj K Y) ⟨0⟩ i where
  toFun m := m.x0
  map_zero' := rfl
  map_add' _ _ := rfl

private noncomputable def fVal1 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (i : ℤ) :
    F_objX K (G_obj K Y) i →+ V1 K (G_obj K Y) ⟨1⟩ i where
  toFun m := m.x1
  map_zero' := rfl
  map_add' _ _ := rfl

private noncomputable def fVal2 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (i : ℤ) :
    F_objX K (G_obj K Y) i →+
      V1 K (G_obj K Y) ⟨0⟩ i × V1 K (G_obj K Y) ⟨1⟩ i × V1 K (G_obj K Y) ⟨2⟩ (i - 1) where
  toFun m := m.x2
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma fVal0_F_objD_pos (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) (m : F_objX K (G_obj K Y) i) :
    fVal0 K Y j (F_objD_pos K (G_obj K Y) h m) =
      p1Map K ⟨0⟩ ((G_obj K Y).d i j) (fVal0 K Y i m) := rfl

private lemma fVal1_F_objD_pos (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) (m : F_objX K (G_obj K Y) i) :
    fVal1 K Y j (F_objD_pos K (G_obj K Y) h m) =
      p1Map K ⟨1⟩ ((G_obj K Y).d i j) (fVal1 K Y i m) := rfl

private lemma fVal2_F_objD_pos (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) (m : F_objX K (G_obj K Y) i) :
    fVal2 K Y j (F_objD_pos K (G_obj K Y) h m) =
      (p1Map K ⟨0⟩ ((G_obj K Y).d i j) (fVal2 K Y i m).1,
       p1Map K ⟨1⟩ ((G_obj K Y).d i j) (fVal2 K Y i m).2.1,
       p1Map K ⟨2⟩ (shiftCast (G_obj K Y) (by omega : i = j - 1))
           (c1Map K ((G_obj K Y).X i) (fVal2 K Y i m).1 +
             b1Map K ((G_obj K Y).X i) (fVal2 K Y i m).2.1) -
         p1Map K ⟨2⟩ ((G_obj K Y).d (i - 1) (j - 1)) (fVal2 K Y i m).2.2) := rfl

private lemma fVal0_F_map_f {Y₁ Y₂ : CochainComplex (ModuleCat.{0} (A2 K)) ℤ}
    (g : Y₁ ⟶ Y₂) (n : ℤ) (m : F_objX K (G_obj K Y₁) n) :
    fVal0 K Y₂ n (F_map_f K (G_map K g) n m) =
      p1Map K ⟨0⟩ ((G_map K g).f n) (fVal0 K Y₁ n m) := rfl

private lemma fVal1_F_map_f {Y₁ Y₂ : CochainComplex (ModuleCat.{0} (A2 K)) ℤ}
    (g : Y₁ ⟶ Y₂) (n : ℤ) (m : F_objX K (G_obj K Y₁) n) :
    fVal1 K Y₂ n (F_map_f K (G_map K g) n m) =
      p1Map K ⟨1⟩ ((G_map K g).f n) (fVal1 K Y₁ n m) := rfl

private lemma fVal2_F_map_f {Y₁ Y₂ : CochainComplex (ModuleCat.{0} (A2 K)) ℤ}
    (g : Y₁ ⟶ Y₂) (n : ℤ) (m : F_objX K (G_obj K Y₁) n) :
    fVal2 K Y₂ n (F_map_f K (G_map K g) n m) =
      (p1Map K ⟨0⟩ ((G_map K g).f n) (fVal2 K Y₁ n m).1,
       p1Map K ⟨1⟩ ((G_map K g).f n) (fVal2 K Y₁ n m).2.1,
       p1Map K ⟨2⟩ ((G_map K g).f (n - 1)) (fVal2 K Y₁ n m).2.2) := rfl

private noncomputable def fProj0 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (i : ℤ) :
    (((U2 K).mapHomologicalComplex _).obj (F_obj K (G_obj K Y))).X i →ₗ[K]
      V1 K (G_obj K Y) ⟨0⟩ i :=
  projTri2_0 K

private noncomputable def fProj1 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (i : ℤ) :
    (((U2 K).mapHomologicalComplex _).obj (F_obj K (G_obj K Y))).X i →ₗ[K]
      V1 K (G_obj K Y) ⟨1⟩ i :=
  projTri2_1 K

private noncomputable def fProj2 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (i : ℤ) :
    (((U2 K).mapHomologicalComplex _).obj (F_obj K (G_obj K Y))).X i →ₗ[K]
      V1 K (G_obj K Y) ⟨0⟩ i × V1 K (G_obj K Y) ⟨1⟩ i × V1 K (G_obj K Y) ⟨2⟩ (i - 1) :=
  projTri2_2 K

private lemma tri_ext_U2_F {Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ} {i : ℤ}
    {u v : (((U2 K).mapHomologicalComplex _).obj (F_obj K (G_obj K Y))).X i}
    (h0 : fProj0 K Y i u = fProj0 K Y i v)
    (h1 : fProj1 K Y i u = fProj1 K Y i v)
    (h2 : fProj2 K Y i u = fProj2 K Y i v) : u = v :=
  TriRep.ext h0 h1 h2

private noncomputable def U2_F_objD (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) :
    (((U2 K).mapHomologicalComplex _).obj (F_obj K (G_obj K Y))).X i ⟶
      (((U2 K).mapHomologicalComplex _).obj (F_obj K (G_obj K Y))).X j :=
  (U2 K).map (F_objD_pos K (G_obj K Y) h)

private lemma U2_F_obj_d_eq (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j) :
    (((U2 K).mapHomologicalComplex _).obj (F_obj K (G_obj K Y))).d i j = U2_F_objD K Y h :=
  congrArg (CategoryTheory.Functor.map (U2 K)) (F_objD_eq K (G_obj K Y) h)

private lemma fProj0_U2_F_objD (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j)
    (m : (((U2 K).mapHomologicalComplex _).obj (F_obj K (G_obj K Y))).X i) :
    fProj0 K Y j ((U2_F_objD K Y h).hom m) =
      p1Map K ⟨0⟩ ((G_obj K Y).d i j) (fProj0 K Y i m) := rfl

private lemma fProj1_U2_F_objD (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j)
    (m : (((U2 K).mapHomologicalComplex _).obj (F_obj K (G_obj K Y))).X i) :
    fProj1 K Y j ((U2_F_objD K Y h).hom m) =
      p1Map K ⟨1⟩ ((G_obj K Y).d i j) (fProj1 K Y i m) := rfl

private lemma fProj2_U2_F_objD (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : i + 1 = j)
    (m : (((U2 K).mapHomologicalComplex _).obj (F_obj K (G_obj K Y))).X i) :
    fProj2 K Y j ((U2_F_objD K Y h).hom m) =
      (p1Map K ⟨0⟩ ((G_obj K Y).d i j) (fProj2 K Y i m).1,
       p1Map K ⟨1⟩ ((G_obj K Y).d i j) (fProj2 K Y i m).2.1,
       p1Map K ⟨2⟩ (shiftCast (G_obj K Y) (by omega : i = j - 1))
           (c1Map K ((G_obj K Y).X i) (fProj2 K Y i m).1 +
             b1Map K ((G_obj K Y).X i) (fProj2 K Y i m).2.1) -
         p1Map K ⟨2⟩ ((G_obj K Y).d (i - 1) (j - 1)) (fProj2 K Y i m).2.2) := rfl

private noncomputable def piNat_f (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ) :
    F_objX K (G_obj K Y) n ⟶ Z_objX K Y n :=
  let sc₂ : V2 K Y ⟨2⟩ ((n - 1) + 1) →ₗ[K] V2 K Y ⟨2⟩ n :=
    p2Map K ⟨2⟩ (shiftCast Y (by omega : (n - 1) + 1 = n))
  let g₀ : V1 K (G_obj K Y) ⟨0⟩ n →ₗ[K] V2 K Y ⟨0⟩ n := unG0 K Y n
  let g₁ : V1 K (G_obj K Y) ⟨1⟩ n →ₗ[K] V2 K Y ⟨1⟩ n :=
    (LinearMap.fst K _ _).comp (unG1 K Y n)
  let g₂ : V1 K (G_obj K Y) ⟨0⟩ n × V1 K (G_obj K Y) ⟨1⟩ n × V1 K (G_obj K Y) ⟨2⟩ (n - 1) →ₗ[K]
      V2 K Y ⟨0⟩ n × V2 K Y ⟨1⟩ n × V2 K Y ⟨2⟩ n × V2 K Y ⟨0⟩ (n - 1) × V2 K Y ⟨1⟩ (n - 1) :=
    { toFun := fun p =>
        (unG0 K Y n p.1,
         (unG1 K Y n p.2.1).1,
         sc₂ (unG2 K Y (n - 1) p.2.2).1 - β2Map K (Y.X n) (unG1 K Y n p.2.1).2.1,
         (unG2 K Y (n - 1) p.2.2).2.1,
         (unG2 K Y (n - 1) p.2.2).2.2)
      map_add' := fun a b => by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
        · dsimp only [Prod.fst_add]; exact map_add _ _ _
        · dsimp only [Prod.snd_add, Prod.fst_add]; rw [map_add]; rfl
        · simp only [Prod.fst_add, Prod.snd_add, map_add]
          abel
        · dsimp only [Prod.snd_add, Prod.fst_add]; rw [map_add]; rfl
        · dsimp only [Prod.snd_add]; rw [map_add]; rfl
      map_smul' := fun r p => by
        have hfst (α β : Type) [SMul K α] [SMul K β] (q : α × β) : (r • q).1 = r • q.1 := rfl
        have hsnd (α β : Type) [SMul K α] [SMul K β] (q : α × β) : (r • q).2 = r • q.2 := rfl
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
        · dsimp only [RingHom.id_apply]; rw [hfst, map_smul]; rfl
        · dsimp only [RingHom.id_apply]; rw [hsnd, hfst, map_smul, hfst]; rfl
        · simp only [RingHom.id_apply, hsnd, hfst, map_smul, smul_sub]
        · dsimp only [RingHom.id_apply]; rw [hsnd, hsnd, map_smul, hsnd, hfst]; rfl
        · dsimp only [RingHom.id_apply]; rw [hsnd, hsnd, map_smul, hsnd, hsnd]; rfl }
  mkA2Hom K g₀ g₁ g₂ rfl
    (by
      refine LinearMap.ext fun x₀ => Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
      · exact map_zero (unG0 K Y n)
      · change (unG1 K Y n (a1Map K ((G_obj K Y).X n) x₀)).1 = _
        rw [unG1_a1Map]; rfl
      · change sc₂ (unG2 K Y (n - 1) 0).1 -
            β2Map K (Y.X n) (unG1 K Y n (a1Map K ((G_obj K Y).X n) x₀)).2.1 =
          β2Map K (Y.X n) (unG0 K Y n x₀)
        rw [unG1_a1Map, map_zero]
        simp only [Prod.fst_zero, map_zero, map_neg, zero_sub, neg_neg]
      · change (unG2 K Y (n - 1) 0).2.1 = 0; simp
      · change (unG2 K Y (n - 1) 0).2.2 = 0; simp)
    rfl

private lemma zVal0_piNat_f (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (m : F_objX K (G_obj K Y) n) :
    zVal0 K Y n (piNat_f K Y n m) = unG0 K Y n (fVal0 K Y n m) := rfl

private lemma zVal1_piNat_f (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (m : F_objX K (G_obj K Y) n) :
    zVal1 K Y n (piNat_f K Y n m) = (unG1 K Y n (fVal1 K Y n m)).1 := rfl

private lemma zVal2_piNat_f (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (m : F_objX K (G_obj K Y) n) :
    zVal2 K Y n (piNat_f K Y n m) =
      (unG0 K Y n (fVal2 K Y n m).1,
       (unG1 K Y n (fVal2 K Y n m).2.1).1,
       p2Map K ⟨2⟩ (shiftCast Y (by omega : (n - 1) + 1 = n))
           (unG2 K Y (n - 1) (fVal2 K Y n m).2.2).1 -
         β2Map K (Y.X n) (unG1 K Y n (fVal2 K Y n m).2.1).2.1,
       (unG2 K Y (n - 1) (fVal2 K Y n m).2.2).2.1,
       (unG2 K Y (n - 1) (fVal2 K Y n m).2.2).2.2) := rfl

private lemma zProj0_piNat_f (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (m : (((U2 K).mapHomologicalComplex _).obj (F_obj K (G_obj K Y))).X n) :
    zProj0 K Y n ((piNat_f K Y n).hom m) = unG0 K Y n (fProj0 K Y n m) := rfl

private lemma zProj1_piNat_f (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (m : (((U2 K).mapHomologicalComplex _).obj (F_obj K (G_obj K Y))).X n) :
    zProj1 K Y n ((piNat_f K Y n).hom m) = (unG1 K Y n (fProj1 K Y n m)).1 := rfl

private lemma zProj2_piNat_f (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (m : (((U2 K).mapHomologicalComplex _).obj (F_obj K (G_obj K Y))).X n) :
    zProj2 K Y n ((piNat_f K Y n).hom m) =
      (unG0 K Y n (fProj2 K Y n m).1,
       (unG1 K Y n (fProj2 K Y n m).2.1).1,
       p2Map K ⟨2⟩ (shiftCast Y (by omega : (n - 1) + 1 = n))
           (unG2 K Y (n - 1) (fProj2 K Y n m).2.2).1 -
         β2Map K (Y.X n) (unG1 K Y n (fProj2 K Y n m).2.1).2.1,
       (unG2 K Y (n - 1) (fProj2 K Y n m).2.2).2.1,
       (unG2 K Y (n - 1) (fProj2 K Y n m).2.2).2.2) := rfl

private noncomputable def piNat_app (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) :
    F_obj K (G_obj K Y) ⟶ Z_obj K Y where
  f n := piNat_f K Y n
  comm' i j hij := by
    change i + 1 = j at hij
    dsimp [F_obj, Z_obj]
    rw [F_objD_eq K (G_obj K Y) hij, Z_objD_eq K Y hij]
    refine ModuleCat.hom_ext (LinearMap.ext fun m => zVal_ext K ?_ ?_ ?_)
    · dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      change zVal0 K Y j (Z_objD_pos K Y hij (piNat_f K Y i m)) =
        zVal0 K Y j (piNat_f K Y j (F_objD_pos K (G_obj K Y) hij m))
      rw [zVal0_piNat_f, zVal0_Z_objD_pos, zVal0_piNat_f, fVal0_F_objD_pos, unG0_p1Map_G_objD K Y hij]
    · dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      change zVal1 K Y j (Z_objD_pos K Y hij (piNat_f K Y i m)) =
        zVal1 K Y j (piNat_f K Y j (F_objD_pos K (G_obj K Y) hij m))
      rw [zVal1_piNat_f, zVal1_Z_objD_pos, zVal1_piNat_f, fVal1_F_objD_pos, unG1_p1Map_G_objD K Y hij]
    · dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      change zVal2 K Y j (Z_objD_pos K Y hij (piNat_f K Y i m)) =
        zVal2 K Y j (piNat_f K Y j (F_objD_pos K (G_obj K Y) hij m))
      rw [zVal2_piNat_f, zVal2_Z_objD_pos, zVal2_piNat_f, fVal2_F_objD_pos]
      dsimp only [Prod.fst, Prod.snd]
      simp only [map_sub, map_add, unG0_p1Map_G_objD K Y hij, unG1_p1Map_G_objD K Y hij,
        unG2_p1Map_shiftCast, unG2_c1Map, unG2_b1Map,
        unG2_p1Map_G_objD K Y (by omega : (i - 1) + 1 = j - 1)]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_)))
      · dsimp only [Prod.fst_sub, Prod.fst_add, Prod.snd_sub, Prod.snd_add, Prod.fst, Prod.snd]
        have hβd := LinearMap.congr_fun (β2Map_nat K (Y.d i j))
          (unG1 K Y i (fVal2 K Y i m).2.1).2.1
        have hβsc := LinearMap.congr_fun (β2Map_nat K (shiftCast Y hij))
          (unG1 K Y i (fVal2 K Y i m).2.1).2.2
        simp only [LinearMap.comp_apply] at hβd hβsc
        have hsc2 : p2Map K ⟨2⟩ (shiftCast Y (by omega : (j - 1) + 1 = j))
            (p2Map K ⟨2⟩ (Y.d (i - 1 + 1) (j - 1 + 1))
              (unG2 K Y (i - 1) (fVal2 K Y i m).2.2).1) =
            p2Map K ⟨2⟩ (Y.d i j)
              (p2Map K ⟨2⟩ (shiftCast Y (by omega : (i - 1) + 1 = i))
                (unG2 K Y (i - 1) (fVal2 K Y i m).2.2).1) := by
          rw [p2Map_comp_apply, p2Map_comp_apply,
            ← shiftCast_d Y (by omega : (i - 1) + 1 = i) (by omega : (j - 1) + 1 = j)]
        have hscβ : p2Map K ⟨2⟩ (shiftCast Y (by omega : (j - 1) + 1 = j))
            (p2Map K ⟨2⟩ (shiftCast Y (by omega : i + 1 = (j - 1) + 1))
              (β2Map K (Y.X (i + 1)) (unG1 K Y i (fVal2 K Y i m).2.1).2.2)) =
            β2Map K (Y.X j) (p2Map K ⟨0⟩ (shiftCast Y hij)
              (unG1 K Y i (fVal2 K Y i m).2.1).2.2) := by
          rw [p2Map_comp_apply, shiftCast_comp, hβsc]
        simp only [map_zero, zero_add]
        rw [map_sub, map_neg, hsc2, hscβ, hβd]
        abel
      · dsimp only [Prod.fst_sub, Prod.fst_add, Prod.snd_sub, Prod.snd_add, Prod.fst, Prod.snd]
        have hαβ := LinearMap.congr_fun (α2Map_comp_β2Map K (Y.X i))
          (unG1 K Y i (fVal2 K Y i m).2.1).2.1
        have hαsc := LinearMap.congr_fun (α2Map_nat K (shiftCast Y (by omega : (i - 1) + 1 = i)))
          (unG2 K Y (i - 1) (fVal2 K Y i m).2.2).1
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hαβ hαsc
        rw [hαβ]
        simp only [map_zero, sub_zero, add_zero]
        rw [← hαsc, p2Map_comp_apply, shiftCast_comp]
        abel
      · dsimp only [Prod.fst_sub, Prod.fst_add, Prod.snd_sub, Prod.snd_add, Prod.fst, Prod.snd]
        have hγsc := LinearMap.congr_fun (γ2Map_nat K (shiftCast Y (by omega : (i - 1) + 1 = i)))
          (unG2 K Y (i - 1) (fVal2 K Y i m).2.2).1
        simp only [LinearMap.comp_apply] at hγsc
        simp only [map_zero, zero_add]
        rw [← hγsc, p2Map_comp_apply, shiftCast_comp]
        abel

private lemma zProj0_piNat_app (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (m : (((U2 K).mapHomologicalComplex _).obj (F_obj K (G_obj K Y))).X n) :
    zProj0 K Y n ((((U2 K).mapHomologicalComplex _).map (piNat_app K Y)).f n |>.hom m) =
      unG0 K Y n (fProj0 K Y n m) := rfl

private lemma zProj1_piNat_app (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (m : (((U2 K).mapHomologicalComplex _).obj (F_obj K (G_obj K Y))).X n) :
    zProj1 K Y n ((((U2 K).mapHomologicalComplex _).map (piNat_app K Y)).f n |>.hom m) =
      (unG1 K Y n (fProj1 K Y n m)).1 := rfl

private lemma zProj2_piNat_app (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (m : (((U2 K).mapHomologicalComplex _).obj (F_obj K (G_obj K Y))).X n) :
    zProj2 K Y n ((((U2 K).mapHomologicalComplex _).map (piNat_app K Y)).f n |>.hom m) =
      (unG0 K Y n (fProj2 K Y n m).1,
       (unG1 K Y n (fProj2 K Y n m).2.1).1,
       p2Map K ⟨2⟩ (shiftCast Y (by omega : (n - 1) + 1 = n))
           (unG2 K Y (n - 1) (fProj2 K Y n m).2.2).1 -
         β2Map K (Y.X n) (unG1 K Y n (fProj2 K Y n m).2.1).2.1,
       (unG2 K Y (n - 1) (fProj2 K Y n m).2.2).2.1,
       (unG2 K Y (n - 1) (fProj2 K Y n m).2.2).2.2) := rfl

private noncomputable def piNat : G_ch K ⋙ F_ch K ⟶ Z_ch K where
  app Y := piNat_app K Y
  naturality {Y₁ Y₂} g := by
    refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
    change F_objX K (G_obj K Y₁) n at m
    refine zVal_ext K ?_ ?_ ?_
    · dsimp only [F_ch, G_ch, Z_ch, piNat_app, HomologicalComplex.comp_f,
        CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.comp_map,
        ModuleCat.hom_comp, LinearMap.comp_apply]
      change zVal0 K Y₂ n (piNat_f K Y₂ n (F_map_f K (G_map K g) n m)) =
        zVal0 K Y₂ n (Z_map_f K g n (piNat_f K Y₁ n m))
      rw [zVal0_piNat_f, zVal0_Z_map_f, zVal0_piNat_f, fVal0_F_map_f, unG0_p1Map_G_map]
    · dsimp only [F_ch, G_ch, Z_ch, piNat_app, HomologicalComplex.comp_f,
        CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.comp_map,
        ModuleCat.hom_comp, LinearMap.comp_apply]
      change zVal1 K Y₂ n (piNat_f K Y₂ n (F_map_f K (G_map K g) n m)) =
        zVal1 K Y₂ n (Z_map_f K g n (piNat_f K Y₁ n m))
      rw [zVal1_piNat_f, zVal1_Z_map_f, zVal1_piNat_f, fVal1_F_map_f, unG1_p1Map_G_map]
    · dsimp only [F_ch, G_ch, Z_ch, piNat_app, HomologicalComplex.comp_f,
        CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.comp_map,
        ModuleCat.hom_comp, LinearMap.comp_apply]
      change zVal2 K Y₂ n (piNat_f K Y₂ n (F_map_f K (G_map K g) n m)) =
        zVal2 K Y₂ n (Z_map_f K g n (piNat_f K Y₁ n m))
      rw [zVal2_piNat_f, zVal2_Z_map_f, zVal2_piNat_f, fVal2_F_map_f]
      dsimp only [Prod.fst, Prod.snd]
      simp only [unG0_p1Map_G_map, unG1_p1Map_G_map, unG2_p1Map_G_map]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl rfl)))
      dsimp only [Prod.fst, Prod.snd]
      have hβ := LinearMap.congr_fun (β2Map_nat K (g.f n))
        (unG1 K Y₁ n (fVal2 K Y₁ n m).2.1).2.1
      simp only [LinearMap.comp_apply] at hβ
      have hsc : p2Map K ⟨2⟩ (shiftCast Y₂ (by omega : (n - 1) + 1 = n))
          (p2Map K ⟨2⟩ (g.f ((n - 1) + 1)) (unG2 K Y₁ (n - 1) (fVal2 K Y₁ n m).2.2).1) =
          p2Map K ⟨2⟩ (g.f n)
            (p2Map K ⟨2⟩ (shiftCast Y₁ (by omega : (n - 1) + 1 = n))
              (unG2 K Y₁ (n - 1) (fVal2 K Y₁ n m).2.2).1) := by
        rw [p2Map_comp_apply, p2Map_comp_apply, ← shiftCast_naturality g (by omega : (n - 1) + 1 = n)]
      rw [map_sub, hsc, hβ]

private noncomputable def piNat_sec_f (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ) :
    (((U2 K).mapHomologicalComplex _).obj (Z_obj K Y)).X n ⟶
      (((U2 K).mapHomologicalComplex _).obj (F_obj K (G_obj K Y))).X n :=
  mkTriRepHom2 K
    ((mkG0 K Y n).comp (zProj0 K Y n))
    ((mkG1 K Y n).comp ((zProj1 K Y n).prod ((0 : _ →ₗ[K] _).prod (0 : _ →ₗ[K] _))))
    (((mkG0 K Y n).comp ((LinearMap.fst _ _ _).comp (zProj2 K Y n))).prod
      (((mkG1 K Y n).comp
          (((LinearMap.fst _ _ _).comp ((LinearMap.snd _ _ _).comp (zProj2 K Y n))).prod
            ((0 : _ →ₗ[K] _).prod (0 : _ →ₗ[K] _)))).prod
        ((mkG2 K Y (n - 1)).comp
          (((p2Map K ⟨2⟩ (shiftCast Y (by omega : n = (n - 1) + 1))).comp
              ((LinearMap.fst _ _ _).comp ((LinearMap.snd _ _ _).comp
                ((LinearMap.snd _ _ _).comp (zProj2 K Y n))))).prod
            (((LinearMap.fst _ _ _).comp ((LinearMap.snd _ _ _).comp
                ((LinearMap.snd _ _ _).comp ((LinearMap.snd _ _ _).comp (zProj2 K Y n))))).prod
              ((LinearMap.snd _ _ _).comp ((LinearMap.snd _ _ _).comp
                ((LinearMap.snd _ _ _).comp ((LinearMap.snd _ _ _).comp (zProj2 K Y n))))))))))

private lemma fProj0_piNat_sec_f (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (m : (((U2 K).mapHomologicalComplex _).obj (Z_obj K Y)).X n) :
    fProj0 K Y n ((piNat_sec_f K Y n).hom m) = mkG0 K Y n (zProj0 K Y n m) := rfl

private lemma fProj1_piNat_sec_f (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (m : (((U2 K).mapHomologicalComplex _).obj (Z_obj K Y)).X n) :
    fProj1 K Y n ((piNat_sec_f K Y n).hom m) = mkG1 K Y n (zProj1 K Y n m, 0, 0) := rfl

private lemma fProj2_piNat_sec_f (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (m : (((U2 K).mapHomologicalComplex _).obj (Z_obj K Y)).X n) :
    fProj2 K Y n ((piNat_sec_f K Y n).hom m) =
      (mkG0 K Y n (zProj2 K Y n m).1,
       mkG1 K Y n ((zProj2 K Y n m).2.1, 0, 0),
       mkG2 K Y (n - 1)
         (p2Map K ⟨2⟩ (shiftCast Y (by omega : n = (n - 1) + 1)) (zProj2 K Y n m).2.2.1,
          (zProj2 K Y n m).2.2.2.1,
          (zProj2 K Y n m).2.2.2.2)) := rfl

private noncomputable def piNat_sec (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) :
    ((U2 K).mapHomologicalComplex _).obj (Z_obj K Y) ⟶
      ((U2 K).mapHomologicalComplex _).obj (F_obj K (G_obj K Y)) where
  f n := piNat_sec_f K Y n
  comm' i j hij := by
    by_cases h : i + 1 = j
    · refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
      dsimp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      rw [U2_F_obj_d_eq K Y h, U2_Z_obj_d_eq K Y h]
      refine tri_ext_U2_F K ?_ ?_ ?_
      · rw [fProj0_U2_F_objD, fProj0_piNat_sec_f, fProj0_piNat_sec_f, zProj0_U2_Z_objD]
        apply_fun (unG0 K Y j) using fun u v huv => by
          rw [← mkG0_unG0 K Y j u, ← mkG0_unG0 K Y j v, huv]
        rw [unG0_p1Map_G_objD K Y h, unG0_mkG0, unG0_mkG0]
      · rw [fProj1_U2_F_objD, fProj1_piNat_sec_f, fProj1_piNat_sec_f, zProj1_U2_Z_objD]
        apply_fun (unG1 K Y j) using fun u v huv => by
          rw [← mkG1_unG1 K Y j u, ← mkG1_unG1 K Y j v, huv]
        rw [unG1_p1Map_G_objD K Y h, unG1_mkG1, unG1_mkG1]
        dsimp only [Prod.fst, Prod.snd]
        simp
      · rw [fProj2_U2_F_objD, fProj2_piNat_sec_f, fProj2_piNat_sec_f, zProj2_U2_Z_objD]
        dsimp only [Prod.fst, Prod.snd]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · apply_fun (unG0 K Y j) using fun u v huv => by
            rw [← mkG0_unG0 K Y j u, ← mkG0_unG0 K Y j v, huv]
          rw [unG0_p1Map_G_objD K Y h, unG0_mkG0, unG0_mkG0]
        · apply_fun (unG1 K Y j) using fun u v huv => by
            rw [← mkG1_unG1 K Y j u, ← mkG1_unG1 K Y j v, huv]
          rw [unG1_p1Map_G_objD K Y h, unG1_mkG1, unG1_mkG1]
          dsimp only [Prod.fst, Prod.snd]
          simp
        · apply_fun (unG2 K Y (j - 1)) using fun u v huv => by
            rw [← mkG2_unG2 K Y (j - 1) u, ← mkG2_unG2 K Y (j - 1) v, huv]
          simp only [map_sub, unG2_p1Map_shiftCast, map_add, unG2_c1Map, unG2_b1Map, unG2_mkG2,
            unG2_p1Map_G_objD K Y (by omega : (i - 1) + 1 = j - 1), unG0_mkG0, unG1_mkG1]
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · dsimp only [Prod.fst_sub, Prod.fst_add, Prod.fst_neg]
            have hsc2 : p2Map K ⟨2⟩ (Y.d (i - 1 + 1) (j - 1 + 1))
                (p2Map K ⟨2⟩ (shiftCast Y (by omega : i = (i - 1) + 1))
                  (zProj2 K Y i m).2.2.1) =
                p2Map K ⟨2⟩ (shiftCast Y (by omega : j = (j - 1) + 1))
                  (p2Map K ⟨2⟩ (Y.d i j) (zProj2 K Y i m).2.2.1) := by
              rw [p2Map_comp_apply, p2Map_comp_apply,
                ← shiftCast_d Y (by omega : i = (i - 1) + 1) (by omega : j = (j - 1) + 1)]
            rw [map_zero, map_zero, map_zero, zero_add, hsc2, zero_sub, neg_neg]
          · dsimp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
            have hα := LinearMap.congr_fun (α2Map_nat K (shiftCast Y (by omega : i = (i - 1) + 1)))
              (zProj2 K Y i m).2.2.1
            simp only [LinearMap.comp_apply] at hα
            rw [map_zero, add_zero, ← hα, p2Map_comp_apply, shiftCast_comp]
            abel
          · dsimp only [Prod.snd_sub, Prod.snd_add]
            have hγ := LinearMap.congr_fun (γ2Map_nat K (shiftCast Y (by omega : i = (i - 1) + 1)))
              (zProj2 K Y i m).2.2.1
            simp only [LinearMap.comp_apply] at hγ
            simp only [map_zero]
            rw [← hγ, p2Map_comp_apply, shiftCast_comp]
            abel
    · rw [(((U2 K).mapHomologicalComplex _).obj (Z_obj K Y)).shape i j h,
        (((U2 K).mapHomologicalComplex _).obj (F_obj K (G_obj K Y))).shape i j h]
      simp

private lemma fProj0_piNat_sec (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (m : (((U2 K).mapHomologicalComplex _).obj (Z_obj K Y)).X n) :
    fProj0 K Y n (((piNat_sec K Y).f n).hom m) = mkG0 K Y n (zProj0 K Y n m) := rfl

private lemma fProj1_piNat_sec (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (m : (((U2 K).mapHomologicalComplex _).obj (Z_obj K Y)).X n) :
    fProj1 K Y n (((piNat_sec K Y).f n).hom m) = mkG1 K Y n (zProj1 K Y n m, 0, 0) := rfl

private lemma fProj2_piNat_sec (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) (n : ℤ)
    (m : (((U2 K).mapHomologicalComplex _).obj (Z_obj K Y)).X n) :
    fProj2 K Y n (((piNat_sec K Y).f n).hom m) =
      (mkG0 K Y n (zProj2 K Y n m).1,
       mkG1 K Y n ((zProj2 K Y n m).2.1, 0, 0),
       mkG2 K Y (n - 1)
         (p2Map K ⟨2⟩ (shiftCast Y (by omega : n = (n - 1) + 1)) (zProj2 K Y n m).2.2.1,
          (zProj2 K Y n m).2.2.2.1,
          (zProj2 K Y n m).2.2.2.2)) := rfl

private noncomputable def piNat_hom_pos (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : j + 1 = i) :
    (((U2 K).mapHomologicalComplex _).obj (F_obj K (G_obj K Y))).X i ⟶
      (((U2 K).mapHomologicalComplex _).obj (F_obj K (G_obj K Y))).X j :=
  mkTriRepHom2 K
    0
    ((mkG1 K Y j).comp
      ((0 : _ →ₗ[K] _).prod ((0 : _ →ₗ[K] _).prod
        ((p2Map K ⟨0⟩ (shiftCast Y (by omega : i = j + 1))).comp
          ((LinearMap.fst _ _ _).comp ((LinearMap.snd _ _ _).comp
            ((unG1 K Y i).comp (fProj1 K Y i))))))))
    ((0 : _ →ₗ[K] _).prod
      (((mkG1 K Y j).comp
          ((0 : _ →ₗ[K] _).prod ((0 : _ →ₗ[K] _).prod
            ((p2Map K ⟨0⟩ (shiftCast Y (by omega : i = j + 1))).comp
              ((LinearMap.fst _ _ _).comp ((LinearMap.snd _ _ _).comp
                ((unG1 K Y i).comp
                  ((LinearMap.fst _ _ _).comp ((LinearMap.snd _ _ _).comp (fProj2 K Y i)))))))))).prod
        0))

private lemma fProj0_piNat_hom_pos (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : j + 1 = i)
    (m : (((U2 K).mapHomologicalComplex _).obj (F_obj K (G_obj K Y))).X i) :
    fProj0 K Y j ((piNat_hom_pos K Y h).hom m) = 0 := rfl

private lemma fProj1_piNat_hom_pos (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : j + 1 = i)
    (m : (((U2 K).mapHomologicalComplex _).obj (F_obj K (G_obj K Y))).X i) :
    fProj1 K Y j ((piNat_hom_pos K Y h).hom m) =
      mkG1 K Y j (0, 0, p2Map K ⟨0⟩ (shiftCast Y (by omega : i = j + 1))
        (unG1 K Y i (fProj1 K Y i m)).2.1) := rfl

private lemma fProj2_piNat_hom_pos (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ)
    {i j : ℤ} (h : j + 1 = i)
    (m : (((U2 K).mapHomologicalComplex _).obj (F_obj K (G_obj K Y))).X i) :
    fProj2 K Y j ((piNat_hom_pos K Y h).hom m) =
      (0,
       mkG1 K Y j (0, 0, p2Map K ⟨0⟩ (shiftCast Y (by omega : i = j + 1))
         (unG1 K Y i (fProj2 K Y i m).2.1).2.1),
       0) := rfl

private lemma piNat_app_quasiIso (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) :
    QuasiIso (piNat_app K Y) := by
  refine (HomologicalComplex.quasiIso_map_iff_of_preservesHomology (piNat_app K Y) (U2 K)).mp ?_
  let heq : HomotopyEquiv
      (((U2 K).mapHomologicalComplex _).obj (F_obj K (G_obj K Y)))
      (((U2 K).mapHomologicalComplex _).obj (Z_obj K Y)) :=
    { hom := ((U2 K).mapHomologicalComplex _).map (piNat_app K Y)
      inv := piNat_sec K Y
      homotopyHomInvId := Homotopy.symm
        { hom := fun i j => if h : j + 1 = i then piNat_hom_pos K Y h else 0
          zero := fun i j hij => dif_neg hij
          comm := fun i => by
            refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
            dsimp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
              HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
            rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) by change i + 1 = i + 1; rfl),
              prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i by change (i - 1) + 1 = i; omega)]
            dsimp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
              CategoryTheory.Functor.mapHomologicalComplex_map_f]
            rw [dif_pos (rfl : i + 1 = i + 1), dif_pos (by omega : (i - 1) + 1 = i)]
            rw [U2_F_obj_d_eq K Y (rfl : i + 1 = i + 1),
              U2_F_obj_d_eq K Y (by omega : (i - 1) + 1 = i)]
            refine tri_ext_U2_F K ?_ ?_ ?_
            · rw [map_add (fProj0 K Y i), map_add (fProj0 K Y i),
                fProj0_piNat_hom_pos, fProj0_U2_F_objD, fProj0_piNat_hom_pos,
                map_zero, zero_add, zero_add, fProj0_piNat_sec, zProj0_piNat_app]
              exact (mkG0_unG0 K Y i _).symm
            · simp only [map_add (fProj1 K Y i), fProj1_piNat_hom_pos, fProj1_U2_F_objD,
                fProj1_piNat_sec, zProj1_piNat_app]
              apply_fun (unG1 K Y i) using fun u v huv => by
                rw [← mkG1_unG1 K Y i u, ← mkG1_unG1 K Y i v, huv]
              rw [map_add, map_add, unG1_p1Map_G_objD K Y rfl,
                unG1_p1Map_G_objD K Y (by omega : (i - 1) + 1 = i),
                unG1_mkG1, unG1_mkG1, unG1_mkG1]
              dsimp only [Prod.fst, Prod.snd]
              refine Prod.ext ?_ (Prod.ext ?_ ?_)
              · simp
              · simp [p2Map_comp_apply, shiftCast_comp, shiftCast_rfl, p2Map_id]
              · have hd : p2Map K ⟨0⟩ (Y.d i (i + 1)) (unG1 K Y i (fProj1 K Y i m)).2.1 =
                    p2Map K ⟨0⟩ (shiftCast Y (by omega : i = (i - 1) + 1) ≫ Y.d (i - 1 + 1) (i + 1))
                      (unG1 K Y i (fProj1 K Y i m)).2.1 := by
                  rw [← shiftCast_d Y (by omega : i = (i - 1) + 1) rfl,
                    shiftCast_rfl, Category.comp_id]
                simp only [LinearMap.id_apply, map_zero, zero_add, p2Map_comp_apply,
                  shiftCast_comp, shiftCast_rfl, p2Map_id, Prod.snd_add]
                rw [hd]
                abel
            · simp only [map_add (fProj2 K Y i), fProj2_piNat_hom_pos, fProj2_U2_F_objD,
                fProj2_piNat_sec, zProj2_piNat_app]
              refine Prod.ext ?_ (Prod.ext ?_ ?_)
              · simp only [Prod.fst_add, map_zero, zero_add]
                exact (mkG0_unG0 K Y i _).symm
              · simp only [Prod.fst_add, Prod.snd_add]
                apply_fun (unG1 K Y i) using fun u v huv => by
                  rw [← mkG1_unG1 K Y i u, ← mkG1_unG1 K Y i v, huv]
                rw [map_add, map_add, unG1_p1Map_G_objD K Y rfl,
                  unG1_p1Map_G_objD K Y (by omega : (i - 1) + 1 = i),
                  unG1_mkG1, unG1_mkG1, unG1_mkG1]
                dsimp only [Prod.fst, Prod.snd]
                refine Prod.ext ?_ (Prod.ext ?_ ?_)
                · simp
                · simp [p2Map_comp_apply, shiftCast_comp, shiftCast_rfl, p2Map_id]
                · have hd : p2Map K ⟨0⟩ (Y.d i (i + 1)) (unG1 K Y i (fProj2 K Y i m).2.1).2.1 =
                      p2Map K ⟨0⟩ (shiftCast Y (by omega : i = (i - 1) + 1) ≫ Y.d (i - 1 + 1) (i + 1))
                        (unG1 K Y i (fProj2 K Y i m).2.1).2.1 := by
                    rw [← shiftCast_d Y (by omega : i = (i - 1) + 1) rfl,
                      shiftCast_rfl, Category.comp_id]
                  simp only [LinearMap.id_apply, map_zero, zero_add, p2Map_comp_apply,
                    shiftCast_comp, shiftCast_rfl, p2Map_id, Prod.snd_add]
                  rw [hd]
                  abel
              · simp only [Prod.snd_add, zero_add]
                apply_fun (unG2 K Y (i - 1)) using fun u v huv => by
                  rw [← mkG2_unG2 K Y (i - 1) u, ← mkG2_unG2 K Y (i - 1) v, huv]
                rw [map_add, unG2_mkG2, map_sub, unG2_p1Map_shiftCast, map_add,
                  unG2_c1Map, unG2_b1Map, unG2_p1Map_G_objD K Y (by omega : (i - 1 - 1) + 1 = i - 1),
                  map_zero]
                simp only [unG1_mkG1, map_zero, add_zero, zero_add, neg_zero,
                  Prod.fst_zero, Prod.snd_zero, Prod.fst_add, Prod.snd_add]
                refine Prod.ext ?_ (Prod.ext (by simp) (by simp))
                have hβsc := LinearMap.congr_fun
                  (β2Map_nat K (shiftCast Y (by omega : i = (i - 1) + 1)))
                  (unG1 K Y i (fProj2 K Y i m).2.1).2.1
                simp only [LinearMap.comp_apply] at hβsc
                dsimp only [Prod.fst_add, Prod.fst_sub]
                rw [sub_zero, map_sub, p2Map_comp_apply, shiftCast_comp, shiftCast_rfl, p2Map_id,
                  LinearMap.id_apply, ← hβsc]
                abel }
      homotopyInvHomId := Homotopy.ofEq (by
        refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
        dsimp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.hom_comp,
          ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply,
          CategoryTheory.Functor.mapHomologicalComplex_map_f]
        refine tri_ext_U2_Z K ?_ ?_ ?_
        · rw [zProj0_piNat_app, fProj0_piNat_sec, unG0_mkG0]
        · rw [zProj1_piNat_app, fProj1_piNat_sec, unG1_mkG1]
        · rw [zProj2_piNat_app, fProj2_piNat_sec]
          dsimp only [Prod.fst, Prod.snd]
          rw [unG0_mkG0, unG1_mkG1, unG2_mkG2]
          dsimp only [Prod.fst, Prod.snd]
          rw [p2Map_comp_apply, shiftCast_comp, shiftCast_rfl, p2Map_id, LinearMap.id_apply,
            map_zero, sub_zero]) }
  exact heq.quasiIso_hom

private lemma piNat_quasiIso (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) :
    QuasiIso ((piNat K).app Y) := piNat_app_quasiIso K Y

end EquivCounitUnit

section TriangulatedAndQuasiIso

variable (K : Type) [Field K]

open CategoryTheory Pretriangulated HomologicalComplex

private lemma upRel {i j : ℤ} (h : i + 1 = j) : (ComplexShape.up ℤ).Rel i j := h

private lemma upRel_succ (i : ℤ) : (ComplexShape.up ℤ).Rel i (i + 1) := rfl

private lemma upRel_pred (i : ℤ) : (ComplexShape.up ℤ).Rel (i - 1) i := by
  change (i - 1) + 1 = i; omega

private lemma p1Map_units_smul {M N : ModuleCat.{0} (A1 K)} (v : Q1V) (u : ℤˣ) (f : M ⟶ N) :
    p1Map K v (u • f) = u • p1Map K v f :=
  p1Map_zsmul K v (u : ℤ) f

private lemma p1Map_units_smul_apply {M N : ModuleCat.{0} (A1 K)} (v : Q1V) (u : ℤˣ) (f : M ⟶ N)
    (x : (piece1 K v).obj M) :
    p1Map K v (u • f) x = u • p1Map K v f x := by
  rw [p1Map_units_smul]; rfl

private lemma p1Map_units_smul_arg {M N : ModuleCat.{0} (A1 K)} (v : Q1V) (u : ℤˣ) (f : M ⟶ N)
    (x : (piece1 K v).obj M) :
    p1Map K v f (u • x) = u • p1Map K v f x := by
  rw [Units.smul_def, map_zsmul, ← Units.smul_def]

private lemma F_map_add_eq {X Y : CochainComplex (ModuleCat.{0} (A1 K)) ℤ} (f g : X ⟶ Y) :
    F_map K (f + g) = F_map K f + F_map K g := by
  refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun m => TriRep.ext ?_ ?_ ?_)
  · change p1Map K ⟨0⟩ (f.f n + g.f n) m.x0 = p1Map K ⟨0⟩ (f.f n) m.x0 + p1Map K ⟨0⟩ (g.f n) m.x0
    rw [p1Map_add]; rfl
  · change p1Map K ⟨1⟩ (f.f n + g.f n) m.x1 = p1Map K ⟨1⟩ (f.f n) m.x1 + p1Map K ⟨1⟩ (g.f n) m.x1
    rw [p1Map_add]; rfl
  · rcases m with ⟨x₀, x₁, ⟨u₀, u₁, u₂⟩⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change p1Map K ⟨0⟩ (f.f n + g.f n) u₀ = p1Map K ⟨0⟩ (f.f n) u₀ + p1Map K ⟨0⟩ (g.f n) u₀
      rw [p1Map_add]; rfl
    · change p1Map K ⟨1⟩ (f.f n + g.f n) u₁ = p1Map K ⟨1⟩ (f.f n) u₁ + p1Map K ⟨1⟩ (g.f n) u₁
      rw [p1Map_add]; rfl
    · change p1Map K ⟨2⟩ (f.f (n - 1) + g.f (n - 1)) u₂ =
        p1Map K ⟨2⟩ (f.f (n - 1)) u₂ + p1Map K ⟨2⟩ (g.f (n - 1)) u₂
      rw [p1Map_add]; rfl

private instance F_ch_additive : (F_ch K).Additive where
  map_add := @fun _ _ f g => F_map_add_eq K f g

private noncomputable def F_homotopy_pos {X Y : CochainComplex (ModuleCat.{0} (A1 K)) ℤ}
    {f g : X ⟶ Y} (h : Homotopy f g) {i j : ℤ} (_hij : j + 1 = i) :
    F_objX K X i ⟶ F_objX K Y j :=
  let h₀ : V1 K X ⟨0⟩ i →ₗ[K] V1 K Y ⟨0⟩ j := p1Map K ⟨0⟩ (h.hom i j)
  let h₁ : V1 K X ⟨1⟩ i →ₗ[K] V1 K Y ⟨1⟩ j := p1Map K ⟨1⟩ (h.hom i j)
  let h₂ : V1 K X ⟨0⟩ i × V1 K X ⟨1⟩ i × V1 K X ⟨2⟩ (i - 1) →ₗ[K]
      V1 K Y ⟨0⟩ j × V1 K Y ⟨1⟩ j × V1 K Y ⟨2⟩ (j - 1) :=
    { toFun := fun p => (h₀ p.1, h₁ p.2.1, -p1Map K ⟨2⟩ (h.hom (i - 1) (j - 1)) p.2.2)
      map_add' := fun a b =>
        Prod.ext (map_add _ _ _) (Prod.ext (map_add _ _ _)
          (by change -p1Map K ⟨2⟩ _ (a.2.2 + b.2.2) = -p1Map K ⟨2⟩ _ a.2.2 + -p1Map K ⟨2⟩ _ b.2.2; rw [map_add]; abel))
      map_smul' := fun r p =>
        Prod.ext (map_smul _ _ _) (Prod.ext (map_smul _ _ _)
          (by change -p1Map K ⟨2⟩ _ (r • p.2.2) = r • (-p1Map K ⟨2⟩ _ p.2.2); rw [map_smul, smul_neg])) }
  mkA2Hom K h₀ h₁ h₂ rfl
    (by
      refine LinearMap.ext fun x₀ => Prod.ext (map_zero h₀) (Prod.ext ?_ ?_)
      · simpa [h₂, h₁, h₀] using LinearMap.congr_fun (a1Map_nat K (h.hom i j)) x₀
      · change -p1Map K ⟨2⟩ (h.hom (i - 1) (j - 1)) 0 = 0; simp)
    rfl

private noncomputable def F_homotopy {X Y : CochainComplex (ModuleCat.{0} (A1 K)) ℤ}
    {f g : X ⟶ Y} (h : Homotopy f g) : Homotopy ((F_ch K).map f) ((F_ch K).map g) where
  hom i j := if hij : j + 1 = i then F_homotopy_pos K h hij else 0
  zero i j hij := dif_neg hij
  comm i := by
    rw [dNext_eq _ (upRel_succ i), prevD_eq _ (upRel_pred i)]
    change F_map_f K f i =
      (F_objD K X i (i + 1) ≫ (if hij : i + 1 = i + 1 then F_homotopy_pos K h hij else 0)) +
        (if hij : i - 1 + 1 = i then F_homotopy_pos K h hij else 0) ≫ F_objD K Y (i - 1) i +
        F_map_f K g i
    rw [dif_pos (rfl : i + 1 = i + 1), dif_pos (by omega : (i - 1) + 1 = i)]
    rw [F_objD_eq K X rfl, F_objD_eq K Y (by omega : (i - 1) + 1 = i)]
    have hc_i := h.comm i
    have hc_im := h.comm (i - 1)
    rw [dNext_eq _ (upRel_succ i), prevD_eq _ (upRel_pred i)] at hc_i
    rw [dNext_eq _ (upRel_pred i), prevD_eq _ (upRel_pred (i - 1))] at hc_im
    refine ModuleCat.hom_ext (LinearMap.ext fun m => TriRep.ext ?_ ?_ ?_)
    · change p1Map K ⟨0⟩ (f.f i) m.x0 =
        p1Map K ⟨0⟩ (h.hom (i + 1) i) (p1Map K ⟨0⟩ (X.d i (i + 1)) m.x0) +
          p1Map K ⟨0⟩ (Y.d (i - 1) i) (p1Map K ⟨0⟩ (h.hom i (i - 1)) m.x0) +
          p1Map K ⟨0⟩ (g.f i) m.x0
      have h0 : f.f i = X.d i (i + 1) ≫ h.hom (i + 1) i + h.hom i (i - 1) ≫ Y.d (i - 1) i + g.f i :=
        hc_i
      rw [h0, p1Map_add, p1Map_add, LinearMap.add_apply, LinearMap.add_apply,
        p1Map_comp_apply, p1Map_comp_apply]
    · change p1Map K ⟨1⟩ (f.f i) m.x1 =
        p1Map K ⟨1⟩ (h.hom (i + 1) i) (p1Map K ⟨1⟩ (X.d i (i + 1)) m.x1) +
          p1Map K ⟨1⟩ (Y.d (i - 1) i) (p1Map K ⟨1⟩ (h.hom i (i - 1)) m.x1) +
          p1Map K ⟨1⟩ (g.f i) m.x1
      have h0 : f.f i = X.d i (i + 1) ≫ h.hom (i + 1) i + h.hom i (i - 1) ≫ Y.d (i - 1) i + g.f i :=
        hc_i
      rw [h0, p1Map_add, p1Map_add, LinearMap.add_apply, LinearMap.add_apply,
        p1Map_comp_apply, p1Map_comp_apply]
    · rcases m with ⟨x₀, x₁, ⟨u₀, u₁, u₂⟩⟩
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change p1Map K ⟨0⟩ (f.f i) u₀ =
          p1Map K ⟨0⟩ (h.hom (i + 1) i) (p1Map K ⟨0⟩ (X.d i (i + 1)) u₀) +
            p1Map K ⟨0⟩ (Y.d (i - 1) i) (p1Map K ⟨0⟩ (h.hom i (i - 1)) u₀) +
            p1Map K ⟨0⟩ (g.f i) u₀
        have h0 : f.f i = X.d i (i + 1) ≫ h.hom (i + 1) i + h.hom i (i - 1) ≫ Y.d (i - 1) i + g.f i :=
          hc_i
        rw [h0, p1Map_add, p1Map_add, LinearMap.add_apply, LinearMap.add_apply,
          p1Map_comp_apply, p1Map_comp_apply]
      · change p1Map K ⟨1⟩ (f.f i) u₁ =
          p1Map K ⟨1⟩ (h.hom (i + 1) i) (p1Map K ⟨1⟩ (X.d i (i + 1)) u₁) +
            p1Map K ⟨1⟩ (Y.d (i - 1) i) (p1Map K ⟨1⟩ (h.hom i (i - 1)) u₁) +
            p1Map K ⟨1⟩ (g.f i) u₁
        have h0 : f.f i = X.d i (i + 1) ≫ h.hom (i + 1) i + h.hom i (i - 1) ≫ Y.d (i - 1) i + g.f i :=
          hc_i
        rw [h0, p1Map_add, p1Map_add, LinearMap.add_apply, LinearMap.add_apply,
          p1Map_comp_apply, p1Map_comp_apply]
      · change p1Map K ⟨2⟩ (f.f (i - 1)) u₂ =
          -p1Map K ⟨2⟩ (h.hom (i + 1 - 1) (i - 1))
              (p1Map K ⟨2⟩ (shiftCast X (by omega : i = (i + 1) - 1))
                  (c1Map K (X.X i) u₀ + b1Map K (X.X i) u₁) -
                p1Map K ⟨2⟩ (X.d (i - 1) (i + 1 - 1)) u₂) +
            (p1Map K ⟨2⟩ (shiftCast Y (by omega : (i - 1) = i - 1))
                (c1Map K (Y.X (i - 1)) (p1Map K ⟨0⟩ (h.hom i (i - 1)) u₀) +
                  b1Map K (Y.X (i - 1)) (p1Map K ⟨1⟩ (h.hom i (i - 1)) u₁)) -
              p1Map K ⟨2⟩ (Y.d (i - 1 - 1) (i - 1)) (-p1Map K ⟨2⟩ (h.hom (i - 1) (i - 1 - 1)) u₂)) +
            p1Map K ⟨2⟩ (g.f (i - 1)) u₂
        have hc := LinearMap.congr_fun (c1Map_nat K (h.hom i (i - 1))) u₀
        have hb := LinearMap.congr_fun (b1Map_nat K (h.hom i (i - 1))) u₁
        simp only [LinearMap.comp_apply] at hc hb
        have hsc1 : p1Map K ⟨2⟩ (h.hom ((i + 1) - 1) (i - 1))
            (p1Map K ⟨2⟩ (shiftCast X (by omega : i = (i + 1) - 1))
              (c1Map K (X.X i) u₀ + b1Map K (X.X i) u₁)) =
            p1Map K ⟨2⟩ (h.hom i (i - 1)) (c1Map K (X.X i) u₀ + b1Map K (X.X i) u₁) := by
          have haux : ∀ (j : ℤ) (hj : i = j),
              shiftCast X hj ≫ h.hom j (i - 1) = h.hom i (i - 1) := by
            rintro j rfl; rw [shiftCast_rfl, Category.id_comp]
          rw [p1Map_comp_apply, haux ((i + 1) - 1) (by omega)]
        have h1 : p1Map K ⟨2⟩ (h.hom ((i + 1) - 1) (i - 1)) (p1Map K ⟨2⟩ (X.d (i - 1) ((i + 1) - 1)) u₂) =
            p1Map K ⟨2⟩ (X.d (i - 1) i ≫ h.hom i (i - 1)) u₂ := by
          have haux : ∀ (j : ℤ) (hj : j = i),
              X.d (i - 1) j ≫ h.hom j (i - 1) = X.d (i - 1) i ≫ h.hom i (i - 1) := by
            rintro j rfl; rfl
          rw [p1Map_comp_apply, haux ((i + 1) - 1) (by omega)]
        have h2 : p1Map K ⟨2⟩ (Y.d (i - 1 - 1) (i - 1)) (-p1Map K ⟨2⟩ (h.hom (i - 1) (i - 1 - 1)) u₂) =
            -p1Map K ⟨2⟩ (h.hom (i - 1) (i - 2) ≫ Y.d (i - 2) (i - 1)) u₂ := by
          have haux : ∀ (j : ℤ) (hj : j = i - 2),
              h.hom (i - 1) j ≫ Y.d j (i - 1) = h.hom (i - 1) (i - 2) ≫ Y.d (i - 2) (i - 1) := by
            rintro j rfl; rfl
          rw [map_neg, p1Map_comp_apply, haux (i - 1 - 1) (by omega)]
        have hm' : f.f (i - 1) = X.d (i - 1) i ≫ h.hom i (i - 1) +
            h.hom (i - 1) (i - 2) ≫ Y.d (i - 2) (i - 1) + g.f (i - 1) := by
          have hc_im' := hc_im
          rw [show (i - 1 - 1 : ℤ) = i - 2 from by omega] at hc_im'
          exact hc_im'
        rw [map_sub, neg_sub, h1, h2, sub_neg_eq_add, shiftCast_rfl, p1Map_id, LinearMap.id_apply,
          ← hc, ← hb, ← map_add, hsc1]
        rw [hm', p1Map_add, p1Map_add, LinearMap.add_apply, LinearMap.add_apply]
        abel

private noncomputable def F_h :
    HomotopyCategory (ModuleCat.{0} (A1 K)) (ComplexShape.up ℤ) ⥤
      HomotopyCategory (ModuleCat.{0} (A2 K)) (ComplexShape.up ℤ) :=
  CategoryTheory.Quotient.lift (homotopic _ _) (F_ch K ⋙ HomotopyCategory.quotient _ _)
    (fun _ _ _ _ ⟨h⟩ => HomotopyCategory.eq_of_homotopy _ _ (F_homotopy K h))

private noncomputable def F_h_factors :
    HomotopyCategory.quotient (ModuleCat.{0} (A1 K)) (ComplexShape.up ℤ) ⋙ F_h K ≅
      F_ch K ⋙ HomotopyCategory.quotient (ModuleCat.{0} (A2 K)) (ComplexShape.up ℤ) :=
  CategoryTheory.Quotient.lift.isLift _ _ _

private instance F_h_additive : (F_h K).Additive where
  map_add {X Y} f g := by
    obtain ⟨X', rfl⟩ := HomotopyCategory.quotient_obj_surjective X
    obtain ⟨Y', rfl⟩ := HomotopyCategory.quotient_obj_surjective Y
    obtain ⟨f', rfl⟩ := (HomotopyCategory.quotient (ModuleCat.{0} (A1 K)) (ComplexShape.up ℤ)).map_surjective f
    obtain ⟨g', rfl⟩ := (HomotopyCategory.quotient (ModuleCat.{0} (A1 K)) (ComplexShape.up ℤ)).map_surjective g
    rw [← Functor.map_add, ← cancel_mono ((F_h_factors K).hom.app Y')]
    have hn := (F_h_factors K).hom.naturality
    dsimp only [Functor.comp_obj, Functor.comp_map] at hn ⊢
    rw [Preadditive.add_comp, hn (f' + g'), hn f', hn g']
    simp only [Functor.map_add, Preadditive.comp_add]

private noncomputable def F_ch_commShift_hom_f (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (m n : ℤ) :
    F_objX K ((CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{0} (A1 K)) ℤ) m).obj X) n ⟶
      F_objX K X (n + m) :=
  let g₀ : V1 K (X⟦m⟧) ⟨0⟩ n →ₗ[K] V1 K X ⟨0⟩ (n + m) := LinearMap.id
  let g₁ : V1 K (X⟦m⟧) ⟨1⟩ n →ₗ[K] V1 K X ⟨1⟩ (n + m) := LinearMap.id
  let g₂ : V1 K (X⟦m⟧) ⟨0⟩ n × V1 K (X⟦m⟧) ⟨1⟩ n × V1 K (X⟦m⟧) ⟨2⟩ (n - 1) →ₗ[K]
      V1 K X ⟨0⟩ (n + m) × V1 K X ⟨1⟩ (n + m) × V1 K X ⟨2⟩ (n + m - 1) :=
    { toFun := fun p =>
        (p.1, p.2.1, m.negOnePow • p1Map K ⟨2⟩ (shiftCast X (by omega : n - 1 + m = n + m - 1)) p.2.2)
      map_add' := fun _ _ =>
        Prod.ext rfl (Prod.ext rfl (by erw [LinearMap.map_add, smul_add]; rfl))
      map_smul' := fun _ _ =>
        Prod.ext rfl (Prod.ext rfl (by erw [LinearMap.map_smul, smul_comm]; rfl)) }
  mkA2Hom K g₀ g₁ g₂ rfl
    (by
      refine LinearMap.ext fun x₀ => Prod.ext rfl (Prod.ext rfl ?_)
      change m.negOnePow • p1Map K ⟨2⟩ (shiftCast X (by omega : n - 1 + m = n + m - 1)) 0 = 0
      rw [map_zero, smul_zero])
    rfl

private noncomputable def F_ch_commShift_inv_f (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (m n : ℤ) :
    F_objX K X (n + m) ⟶
      F_objX K ((CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{0} (A1 K)) ℤ) m).obj X) n :=
  let g₀ : V1 K X ⟨0⟩ (n + m) →ₗ[K] V1 K (X⟦m⟧) ⟨0⟩ n := LinearMap.id
  let g₁ : V1 K X ⟨1⟩ (n + m) →ₗ[K] V1 K (X⟦m⟧) ⟨1⟩ n := LinearMap.id
  let g₂ : V1 K X ⟨0⟩ (n + m) × V1 K X ⟨1⟩ (n + m) × V1 K X ⟨2⟩ (n + m - 1) →ₗ[K]
      V1 K (X⟦m⟧) ⟨0⟩ n × V1 K (X⟦m⟧) ⟨1⟩ n × V1 K (X⟦m⟧) ⟨2⟩ (n - 1) :=
    { toFun := fun p =>
        (p.1, p.2.1, m.negOnePow • p1Map K ⟨2⟩ (shiftCast X (by omega : n + m - 1 = n - 1 + m)) p.2.2)
      map_add' := fun _ _ =>
        Prod.ext rfl (Prod.ext rfl (by erw [LinearMap.map_add, smul_add]; rfl))
      map_smul' := fun _ _ =>
        Prod.ext rfl (Prod.ext rfl (by erw [LinearMap.map_smul, smul_comm]; rfl)) }
  mkA2Hom K g₀ g₁ g₂ rfl
    (by
      refine LinearMap.ext fun x₀ => Prod.ext rfl (Prod.ext rfl ?_)
      change m.negOnePow • p1Map K ⟨2⟩ (shiftCast X (by omega : n + m - 1 = n - 1 + m)) 0 = 0
      rw [map_zero, smul_zero])
    rfl

private noncomputable def F_ch_commShift_hom (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (m : ℤ) :
    F_obj K (X⟦m⟧) ⟶ (F_obj K X)⟦m⟧ where
  f n := F_ch_commShift_hom_f K X m n
  comm' i j hij := by
    change i + 1 = j at hij
    dsimp [F_obj]
    rw [F_objD_eq K (X⟦m⟧) hij, F_objD_eq K X (by omega : i + m + 1 = j + m)]
    refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
    dsimp only [F_objX, V1] at y
    refine TriRep.ext ?_ ?_ ?_
    · dsimp only [CochainComplex.shiftFunctor_obj_X'] at y ⊢
      change p1Map K ⟨0⟩ (m.negOnePow • X.d (i + m) (j + m)) y.x0 =
        m.negOnePow • p1Map K ⟨0⟩ (X.d (i + m) (j + m)) y.x0
      rw [p1Map_units_smul_apply]
    · dsimp only [CochainComplex.shiftFunctor_obj_X'] at y ⊢
      change p1Map K ⟨1⟩ (m.negOnePow • X.d (i + m) (j + m)) y.x1 =
        m.negOnePow • p1Map K ⟨1⟩ (X.d (i + m) (j + m)) y.x1
      rw [p1Map_units_smul_apply]
    · rcases y with ⟨x₀, x₁, ⟨u₀, u₁, u₂⟩⟩
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · dsimp only [CochainComplex.shiftFunctor_obj_X'] at u₀ ⊢
        change p1Map K ⟨0⟩ (m.negOnePow • X.d (i + m) (j + m)) u₀ =
          m.negOnePow • p1Map K ⟨0⟩ (X.d (i + m) (j + m)) u₀
        rw [p1Map_units_smul_apply]
      · dsimp only [CochainComplex.shiftFunctor_obj_X'] at u₁ ⊢
        change p1Map K ⟨1⟩ (m.negOnePow • X.d (i + m) (j + m)) u₁ =
          m.negOnePow • p1Map K ⟨1⟩ (X.d (i + m) (j + m)) u₁
        rw [p1Map_units_smul_apply]
      · dsimp only [CochainComplex.shiftFunctor_obj_X'] at u₀ u₁ u₂ ⊢
        change m.negOnePow •
            (p1Map K ⟨2⟩ (shiftCast X (by omega : i + m = j + m - 1))
                (c1Map K (X.X (i + m)) u₀ + b1Map K (X.X (i + m)) u₁) -
              p1Map K ⟨2⟩ (X.d (i + m - 1) (j + m - 1))
                (m.negOnePow • p1Map K ⟨2⟩ (shiftCast X (by omega : i - 1 + m = i + m - 1)) u₂)) =
          m.negOnePow • p1Map K ⟨2⟩ (shiftCast X (by omega : j - 1 + m = j + m - 1))
            (p1Map K ⟨2⟩ (shiftCast X (by omega : i + m = j - 1 + m))
                (c1Map K (X.X (i + m)) u₀ + b1Map K (X.X (i + m)) u₁) -
              p1Map K ⟨2⟩ (m.negOnePow • X.d (i - 1 + m) (j - 1 + m)) u₂)
        rw [map_sub, smul_sub, smul_sub,
          p1Map_units_smul_apply, p1Map_units_smul_arg, p1Map_units_smul_arg,
          smul_smul, smul_smul, Int.units_mul_self, one_smul, one_smul]
        have h1 : p1Map K ⟨2⟩ (shiftCast X (by omega : j - 1 + m = j + m - 1))
            (p1Map K ⟨2⟩ (shiftCast X (by omega : i + m = j - 1 + m))
              (c1Map K (X.X (i + m)) u₀ + b1Map K (X.X (i + m)) u₁)) =
            p1Map K ⟨2⟩ (shiftCast X (by omega : i + m = j + m - 1))
              (c1Map K (X.X (i + m)) u₀ + b1Map K (X.X (i + m)) u₁) := by
          rw [p1Map_comp_apply, shiftCast_comp]
        have h2 : p1Map K ⟨2⟩ (shiftCast X (by omega : j - 1 + m = j + m - 1))
            (p1Map K ⟨2⟩ (X.d (i - 1 + m) (j - 1 + m)) u₂) =
            p1Map K ⟨2⟩ (X.d (i + m - 1) (j + m - 1))
              (p1Map K ⟨2⟩ (shiftCast X (by omega : i - 1 + m = i + m - 1)) u₂) := by
          rw [p1Map_comp_apply, p1Map_comp_apply,
            shiftCast_d X (by omega : i - 1 + m = i + m - 1) (by omega : j - 1 + m = j + m - 1)]
        exact (congrArg₂ (· - ·) (congrArg (fun t => m.negOnePow • t) h1) h2).symm

private noncomputable def F_ch_commShift_iso_app (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (m : ℤ) :
    F_obj K (X⟦m⟧) ≅ (F_obj K X)⟦m⟧ :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n =>
      { hom := F_ch_commShift_hom_f K X m n
        inv := F_ch_commShift_inv_f K X m n
        hom_inv_id := by
          refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
          dsimp only [F_ch, F_obj, Functor.comp_obj, F_objX, V1, CochainComplex.shiftFunctor_obj_X'] at y
          rcases y with ⟨x₀, x₁, ⟨u₀, u₁, u₂⟩⟩
          refine TriRep.ext rfl rfl (Prod.ext rfl (Prod.ext rfl ?_))
          change m.negOnePow • p1Map K ⟨2⟩ (shiftCast X (by omega : n + m - 1 = n - 1 + m))
              (m.negOnePow • p1Map K ⟨2⟩ (shiftCast X (by omega : n - 1 + m = n + m - 1)) u₂) = u₂
          rw [p1Map_units_smul_arg, smul_smul, Int.units_mul_self, one_smul, p1Map_comp_apply, shiftCast_comp,
            shiftCast_rfl, p1Map_id, LinearMap.id_apply]
        inv_hom_id := by
          refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
          dsimp only [F_ch, F_obj, Functor.comp_obj, F_objX, V1, CochainComplex.shiftFunctor_obj_X'] at y
          rcases y with ⟨x₀, x₁, ⟨u₀, u₁, u₂⟩⟩
          refine TriRep.ext rfl rfl (Prod.ext rfl (Prod.ext rfl ?_))
          change m.negOnePow • p1Map K ⟨2⟩ (shiftCast X (by omega : n - 1 + m = n + m - 1))
              (m.negOnePow • p1Map K ⟨2⟩ (shiftCast X (by omega : n + m - 1 = n - 1 + m)) u₂) = u₂
          rw [p1Map_units_smul_arg, smul_smul, Int.units_mul_self, one_smul, p1Map_comp_apply, shiftCast_comp,
            shiftCast_rfl, p1Map_id, LinearMap.id_apply] })
    (fun i j hij => (F_ch_commShift_hom K X m).comm i j)

private noncomputable def F_ch_commShiftIso (m : ℤ) :
    CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{0} (A1 K)) ℤ) m ⋙ F_ch K ≅
      F_ch K ⋙ CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{0} (A2 K)) ℤ) m :=
  NatIso.ofComponents (fun X => F_ch_commShift_iso_app K X m)
    (fun {X Y} f => by
      refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
      dsimp only [F_ch, F_obj, Functor.comp_obj, F_objX, V1, CochainComplex.shiftFunctor_obj_X'] at y
      rcases y with ⟨x₀, x₁, ⟨u₀, u₁, u₂⟩⟩
      refine TriRep.ext rfl rfl (Prod.ext rfl (Prod.ext rfl ?_))
      change m.negOnePow • p1Map K ⟨2⟩ (shiftCast Y (by omega : n - 1 + m = n + m - 1))
          (p1Map K ⟨2⟩ (f.f (n - 1 + m)) u₂) =
        p1Map K ⟨2⟩ (f.f (n + m - 1))
          (m.negOnePow • p1Map K ⟨2⟩ (shiftCast X (by omega : n - 1 + m = n + m - 1)) u₂)
      rw [p1Map_units_smul_arg, p1Map_comp_apply, p1Map_comp_apply, shiftCast_naturality f])

private lemma F_objX_eqToHom (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) {a b : ℤ}
    (h : a = b) (m : F_objX K X a) :
    (eqToHom (congrArg (fun k => F_objX K X k) h)).hom m =
      ⟨p1Map K ⟨0⟩ (shiftCast X h) m.x0,
       p1Map K ⟨1⟩ (shiftCast X h) m.x1,
       (p1Map K ⟨0⟩ (shiftCast X h) m.x2.1,
        p1Map K ⟨1⟩ (shiftCast X h) m.x2.2.1,
        p1Map K ⟨2⟩ (shiftCast X (congrArg (· - 1) h)) m.x2.2.2)⟩ := by
  subst h
  rw [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply, shiftCast_rfl, shiftCast_rfl,
    p1Map_id, p1Map_id, p1Map_id, LinearMap.id_apply, LinearMap.id_apply, LinearMap.id_apply]
  rfl

private lemma F_obj_XIsoOfEq (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) {a b : ℤ}
    (h : a = b) (m : F_objX K X a) :
    ((F_obj K X).XIsoOfEq h).hom.hom m =
      ⟨p1Map K ⟨0⟩ (shiftCast X h) m.x0,
       p1Map K ⟨1⟩ (shiftCast X h) m.x1,
       (p1Map K ⟨0⟩ (shiftCast X h) m.x2.1,
        p1Map K ⟨1⟩ (shiftCast X h) m.x2.2.1,
        p1Map K ⟨2⟩ (shiftCast X (congrArg (· - 1) h)) m.x2.2.2)⟩ :=
  F_objX_eqToHom K X h m

private lemma F_ch_commShift_zero_f (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (n : ℤ) :
    F_ch_commShift_hom_f K X 0 n ≫ ((F_obj K X).XIsoOfEq (add_zero n)).hom =
      F_map_f K ((CategoryTheory.shiftFunctorZero _ ℤ).hom.app X) n := by
  refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
  erw [ModuleCat.hom_comp, LinearMap.comp_apply, F_obj_XIsoOfEq]
  change F_objX K (X⟦(0 : ℤ)⟧) n at m
  rcases m with ⟨x₀, x₁, ⟨u₀, u₁, u₂⟩⟩
  refine TriRep.ext ?_ ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change p1Map K ⟨0⟩ (shiftCast X _) x₀ =
      p1Map K ⟨0⟩ (((CategoryTheory.shiftFunctorZero _ ℤ).hom.app X).f n) x₀
    rw [CochainComplex.shiftFunctorZero_hom_app_f]; rfl
  · change p1Map K ⟨1⟩ (shiftCast X _) x₁ =
      p1Map K ⟨1⟩ (((CategoryTheory.shiftFunctorZero _ ℤ).hom.app X).f n) x₁
    rw [CochainComplex.shiftFunctorZero_hom_app_f]; rfl
  · change p1Map K ⟨0⟩ (shiftCast X _) u₀ =
      p1Map K ⟨0⟩ (((CategoryTheory.shiftFunctorZero _ ℤ).hom.app X).f n) u₀
    rw [CochainComplex.shiftFunctorZero_hom_app_f]; rfl
  · change p1Map K ⟨1⟩ (shiftCast X _) u₁ =
      p1Map K ⟨1⟩ (((CategoryTheory.shiftFunctorZero _ ℤ).hom.app X).f n) u₁
    rw [CochainComplex.shiftFunctorZero_hom_app_f]; rfl
  · change (piece1 K ⟨2⟩).obj (X.X (n - 1 + 0)) at u₂
    have hxi : ((CategoryTheory.shiftFunctorZero _ ℤ).hom.app X).f (n - 1) =
        shiftCast X (by omega : n - 1 + 0 = n - 1) := by
      rw [CochainComplex.shiftFunctorZero_hom_app_f]; rfl
    change p1Map K ⟨2⟩ (shiftCast X (by omega : n + 0 - 1 = n - 1))
        ((0 : ℤ).negOnePow • p1Map K ⟨2⟩ (shiftCast X (by omega : n - 1 + 0 = n + 0 - 1)) u₂) =
      p1Map K ⟨2⟩ (((CategoryTheory.shiftFunctorZero _ ℤ).hom.app X).f (n - 1)) u₂
    rw [Int.negOnePow_zero, one_smul, hxi, p1Map_comp_apply, shiftCast_comp]
    exact congrArg (fun f => p1Map K ⟨2⟩ f u₂) (congrArg (shiftCast X) (Subsingleton.elim _ _))

private lemma F_ch_commShift_zero :
    F_ch_commShiftIso K 0 = CategoryTheory.Functor.CommShift.isoZero (F_ch K) ℤ := by
  refine Iso.ext (NatTrans.ext (funext fun X => ?_))
  rw [CategoryTheory.Functor.CommShift.isoZero_hom_app,
    ← cancel_mono ((CategoryTheory.shiftFunctorZero _ ℤ).hom.app ((F_ch K).obj X))]
  simp only [Category.assoc, Iso.inv_hom_id_app, Functor.id_obj, Category.comp_id]
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  erw [HomologicalComplex.comp_f, CochainComplex.shiftFunctorZero_hom_app_f]
  exact F_ch_commShift_zero_f K X n

private lemma F_ch_commShift_add_u2 (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ)
    (a b n : ℤ) (u₂ : (piece1 K ⟨2⟩).obj (X.X (n - 1 + (a + b)))) :
    p1Map K ⟨2⟩ (shiftCast X (by omega : n + (a + b) - 1 = n + b + a - 1))
        ((a + b).negOnePow • p1Map K ⟨2⟩ (shiftCast X (by omega : n - 1 + (a + b) = n + (a + b) - 1)) u₂) =
      a.negOnePow • p1Map K ⟨2⟩ (shiftCast X (by omega : n + b - 1 + a = n + b + a - 1))
        (b.negOnePow • p1Map K ⟨2⟩ (shiftCast (X⟦a⟧) (by omega : n - 1 + b = n + b - 1))
          (p1Map K ⟨2⟩ (((CategoryTheory.shiftFunctorAdd _ a b).hom.app X).f (n - 1)) u₂)) := by
  have hsc_shift : ∀ {p q : ℤ} (h : p = q),
      shiftCast (X⟦a⟧) h = shiftCast X (congrArg (· + a) h) := by
    rintro p _ rfl; rfl
  have hxi : ((CategoryTheory.shiftFunctorAdd _ a b).hom.app X).f (n - 1) =
      shiftCast X (by omega : n - 1 + (a + b) = n - 1 + b + a) := by
    rw [CochainComplex.shiftFunctorAdd_hom_app_f]; rfl
  have hrhs : p1Map K ⟨2⟩ (shiftCast X (by omega : n + b - 1 + a = n + b + a - 1))
      (p1Map K ⟨2⟩ (shiftCast (X⟦a⟧) (by omega : n - 1 + b = n + b - 1))
        (p1Map K ⟨2⟩ (((CategoryTheory.shiftFunctorAdd _ a b).hom.app X).f (n - 1)) u₂)) =
      p1Map K ⟨2⟩ (shiftCast X (by omega : n - 1 + (a + b) = n + b + a - 1)) u₂ := by
    erw [hsc_shift, hxi, p1Map_comp_apply, p1Map_comp_apply, shiftCast_comp, shiftCast_comp]
    exact congrArg (fun f => p1Map K ⟨2⟩ f u₂) (congrArg (shiftCast X) (Subsingleton.elim _ _))
  erw [p1Map_units_smul_arg, p1Map_units_smul_arg, Int.negOnePow_add, mul_smul]
  congr 2
  rw [p1Map_comp_apply, shiftCast_comp, hrhs]

private lemma cochain_shiftFunctorAdd_hom_app_f_apply
    {R : Type} [Ring R] (Y : CochainComplex (ModuleCat.{0} R) ℤ) (a b n : ℤ)
    (x : ((Y⟦a + b⟧).X n)) :
    (((CategoryTheory.shiftFunctorAdd (CochainComplex (ModuleCat.{0} R) ℤ) a b).hom.app Y).f n).hom x =
      (Y.XIsoOfEq (by omega : n + (a + b) = n + b + a)).hom.hom x := by
  erw [CochainComplex.shiftFunctorAdd_hom_app_f]
  rfl

private lemma cochain_shiftFunctor_map_f_apply
    {R : Type} [Ring R] {Y₁ Y₂ : CochainComplex (ModuleCat.{0} R) ℤ} (φ : Y₁ ⟶ Y₂) (b n : ℤ)
    (x : ((Y₁⟦b⟧).X n)) :
    (((CategoryTheory.shiftFunctor (CochainComplex (ModuleCat.{0} R) ℤ) b).map φ).f n).hom x =
      (φ.f (n + b)).hom x := rfl

private lemma F_obj_XIsoOfEq' (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) {a b : ℤ}
    (h : a = b) (m : (F_obj K X).X a) :
    ((F_obj K X).XIsoOfEq h).hom.hom m =
      ⟨p1Map K ⟨0⟩ (shiftCast X h) (TriRep.x0 m),
       p1Map K ⟨1⟩ (shiftCast X h) (TriRep.x1 m),
       (p1Map K ⟨0⟩ (shiftCast X h) (TriRep.x2 m).1,
        p1Map K ⟨1⟩ (shiftCast X h) (TriRep.x2 m).2.1,
        p1Map K ⟨2⟩ (shiftCast X (congrArg (· - 1) h)) (TriRep.x2 m).2.2)⟩ :=
  F_obj_XIsoOfEq K X h m

private lemma F_iso_app_x0 (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (m n : ℤ)
    (y : (F_obj K (X⟦m⟧)).X n) :
    TriRep.x0 (((F_ch_commShift_iso_app K X m).hom.f n).hom y) = TriRep.x0 y := rfl

private lemma F_iso_app_x1 (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (m n : ℤ)
    (y : (F_obj K (X⟦m⟧)).X n) :
    TriRep.x1 (((F_ch_commShift_iso_app K X m).hom.f n).hom y) = TriRep.x1 y := rfl

private lemma F_iso_app_u0 (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (m n : ℤ)
    (y : (F_obj K (X⟦m⟧)).X n) :
    (TriRep.x2 (((F_ch_commShift_iso_app K X m).hom.f n).hom y)).1 = (TriRep.x2 y).1 := rfl

private lemma F_iso_app_u1 (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (m n : ℤ)
    (y : (F_obj K (X⟦m⟧)).X n) :
    (TriRep.x2 (((F_ch_commShift_iso_app K X m).hom.f n).hom y)).2.1 = (TriRep.x2 y).2.1 := rfl

private lemma F_iso_app_u2 (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (m n : ℤ)
    (y : (F_obj K (X⟦m⟧)).X n) :
    (TriRep.x2 (((F_ch_commShift_iso_app K X m).hom.f n).hom y)).2.2 =
      m.negOnePow • p1Map K ⟨2⟩ (shiftCast X (by omega : n - 1 + m = n + m - 1))
        (TriRep.x2 y).2.2 := rfl

private lemma F_map_x0 {X Y : CochainComplex (ModuleCat.{0} (A1 K)) ℤ}
    (f : X ⟶ Y) (n : ℤ) (y : (F_obj K X).X n) :
    TriRep.x0 (((F_map K f).f n).hom y) = p1Map K ⟨0⟩ (f.f n) (TriRep.x0 y) := rfl

private lemma F_map_x1 {X Y : CochainComplex (ModuleCat.{0} (A1 K)) ℤ}
    (f : X ⟶ Y) (n : ℤ) (y : (F_obj K X).X n) :
    TriRep.x1 (((F_map K f).f n).hom y) = p1Map K ⟨1⟩ (f.f n) (TriRep.x1 y) := rfl

private lemma F_map_u0 {X Y : CochainComplex (ModuleCat.{0} (A1 K)) ℤ}
    (f : X ⟶ Y) (n : ℤ) (y : (F_obj K X).X n) :
    (TriRep.x2 (((F_map K f).f n).hom y)).1 = p1Map K ⟨0⟩ (f.f n) (TriRep.x2 y).1 := rfl

private lemma F_map_u1 {X Y : CochainComplex (ModuleCat.{0} (A1 K)) ℤ}
    (f : X ⟶ Y) (n : ℤ) (y : (F_obj K X).X n) :
    (TriRep.x2 (((F_map K f).f n).hom y)).2.1 = p1Map K ⟨1⟩ (f.f n) (TriRep.x2 y).2.1 := rfl

private lemma F_map_u2 {X Y : CochainComplex (ModuleCat.{0} (A1 K)) ℤ}
    (f : X ⟶ Y) (n : ℤ) (y : (F_obj K X).X n) :
    (TriRep.x2 (((F_map K f).f n).hom y)).2.2 = p1Map K ⟨2⟩ (f.f (n - 1)) (TriRep.x2 y).2.2 := rfl

private lemma F_obj_XIsoOfEq_shift (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (a b n : ℤ)
    (m : (F_obj K (X⟦a + b⟧)).X n) :
    (((CategoryTheory.shiftFunctorAdd (CochainComplex (ModuleCat.{0} (A2 K)) ℤ) a b).hom.app
        (F_obj K X)).f n).hom (((F_ch_commShift_iso_app K X (a + b)).hom.f n).hom m) =
      ⟨p1Map K ⟨0⟩ (shiftCast X (by omega : n + (a + b) = n + b + a)) (TriRep.x0 m),
       p1Map K ⟨1⟩ (shiftCast X (by omega : n + (a + b) = n + b + a)) (TriRep.x1 m),
       (p1Map K ⟨0⟩ (shiftCast X (by omega : n + (a + b) = n + b + a)) (TriRep.x2 m).1,
        p1Map K ⟨1⟩ (shiftCast X (by omega : n + (a + b) = n + b + a)) (TriRep.x2 m).2.1,
        p1Map K ⟨2⟩ (shiftCast X (by omega : n + (a + b) - 1 = n + b + a - 1))
          ((a + b).negOnePow • p1Map K ⟨2⟩ (shiftCast X (by omega : n - 1 + (a + b) = n + (a + b) - 1))
            (TriRep.x2 m).2.2))⟩ := by
  rw [cochain_shiftFunctorAdd_hom_app_f_apply]
  erw [F_obj_XIsoOfEq']
  rw [F_iso_app_x0, F_iso_app_x1, F_iso_app_u0, F_iso_app_u1, F_iso_app_u2]

private lemma F_obj_commShift_add_x0 (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (a b n : ℤ)
    (m : (F_obj K (X⟦a + b⟧)).X n) :
    p1Map K ⟨0⟩ (shiftCast X (by omega : n + (a + b) = n + b + a)) (TriRep.x0 m) =
      TriRep.x0 (((F_ch_commShift_iso_app K X a).hom.f (n + b)).hom
        (((F_ch_commShift_iso_app K (X⟦a⟧) b).hom.f n).hom
          (((F_map K ((CategoryTheory.shiftFunctorAdd _ a b).hom.app X)).f n).hom m))) := by
  erw [F_iso_app_x0, F_iso_app_x0, F_map_x0, CochainComplex.shiftFunctorAdd_hom_app_f]; rfl

private lemma F_obj_commShift_add_x1 (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (a b n : ℤ)
    (m : (F_obj K (X⟦a + b⟧)).X n) :
    p1Map K ⟨1⟩ (shiftCast X (by omega : n + (a + b) = n + b + a)) (TriRep.x1 m) =
      TriRep.x1 (((F_ch_commShift_iso_app K X a).hom.f (n + b)).hom
        (((F_ch_commShift_iso_app K (X⟦a⟧) b).hom.f n).hom
          (((F_map K ((CategoryTheory.shiftFunctorAdd _ a b).hom.app X)).f n).hom m))) := by
  erw [F_iso_app_x1, F_iso_app_x1, F_map_x1, CochainComplex.shiftFunctorAdd_hom_app_f]; rfl

private lemma F_obj_commShift_add_u0 (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (a b n : ℤ)
    (m : (F_obj K (X⟦a + b⟧)).X n) :
    p1Map K ⟨0⟩ (shiftCast X (by omega : n + (a + b) = n + b + a)) (TriRep.x2 m).1 =
      (TriRep.x2 (((F_ch_commShift_iso_app K X a).hom.f (n + b)).hom
        (((F_ch_commShift_iso_app K (X⟦a⟧) b).hom.f n).hom
          (((F_map K ((CategoryTheory.shiftFunctorAdd _ a b).hom.app X)).f n).hom m)))).1 := by
  erw [F_iso_app_u0, F_iso_app_u0, F_map_u0, CochainComplex.shiftFunctorAdd_hom_app_f]; rfl

private lemma F_obj_commShift_add_u1 (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (a b n : ℤ)
    (m : (F_obj K (X⟦a + b⟧)).X n) :
    p1Map K ⟨1⟩ (shiftCast X (by omega : n + (a + b) = n + b + a)) (TriRep.x2 m).2.1 =
      (TriRep.x2 (((F_ch_commShift_iso_app K X a).hom.f (n + b)).hom
        (((F_ch_commShift_iso_app K (X⟦a⟧) b).hom.f n).hom
          (((F_map K ((CategoryTheory.shiftFunctorAdd _ a b).hom.app X)).f n).hom m)))).2.1 := by
  erw [F_iso_app_u1, F_iso_app_u1, F_map_u1, CochainComplex.shiftFunctorAdd_hom_app_f]; rfl

private lemma F_obj_commShift_add_u2 (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (a b n : ℤ)
    (m : (F_obj K (X⟦a + b⟧)).X n) :
    p1Map K ⟨2⟩ (shiftCast X (by omega : n + (a + b) - 1 = n + b + a - 1))
        ((a + b).negOnePow • p1Map K ⟨2⟩ (shiftCast X (by omega : n - 1 + (a + b) = n + (a + b) - 1))
          (TriRep.x2 m).2.2) =
      (TriRep.x2 (((F_ch_commShift_iso_app K X a).hom.f (n + b)).hom
        (((F_ch_commShift_iso_app K (X⟦a⟧) b).hom.f n).hom
          (((F_map K ((CategoryTheory.shiftFunctorAdd _ a b).hom.app X)).f n).hom m)))).2.2 := by
  erw [F_iso_app_u2, F_iso_app_u2, F_map_u2]
  exact F_ch_commShift_add_u2 K X a b n (TriRep.x2 m).2.2

private lemma F_obj_commShift_add (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (a b : ℤ) :
    (F_ch_commShift_iso_app K X (a + b)).hom ≫
        (CategoryTheory.shiftFunctorAdd _ a b).hom.app (F_obj K X) =
      F_map K ((CategoryTheory.shiftFunctorAdd _ a b).hom.app X) ≫
        (F_ch_commShift_iso_app K (X⟦a⟧) b).hom ≫
        (CategoryTheory.shiftFunctor _ b).map ((F_ch_commShift_iso_app K X a).hom) := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply,
    F_obj_XIsoOfEq_shift, cochain_shiftFunctor_map_f_apply]
  exact TriRep.ext
    (F_obj_commShift_add_x0 K X a b n m)
    (F_obj_commShift_add_x1 K X a b n m)
    (Prod.ext
      (F_obj_commShift_add_u0 K X a b n m)
      (Prod.ext
        (F_obj_commShift_add_u1 K X a b n m)
        (F_obj_commShift_add_u2 K X a b n m)))

private lemma F_ch_commShift_add (a b : ℤ) :
    F_ch_commShiftIso K (a + b) =
      CategoryTheory.Functor.CommShift.isoAdd (F_ch_commShiftIso K a) (F_ch_commShiftIso K b) := by
  refine Iso.ext (NatTrans.ext (funext fun X => ?_))
  rw [CategoryTheory.Functor.CommShift.isoAdd_hom_app,
    ← cancel_mono ((CategoryTheory.shiftFunctorAdd _ a b).hom.app ((F_ch K).obj X))]
  simp only [Category.assoc, Iso.inv_hom_id_app, Functor.comp_obj, Category.comp_id]
  dsimp only [F_ch_commShiftIso, NatIso.ofComponents_hom_app, F_ch]
  exact F_obj_commShift_add K X a b

private noncomputable instance F_ch_commShift : (F_ch K).CommShift ℤ where
  commShiftIso := F_ch_commShiftIso K
  commShiftIso_zero := F_ch_commShift_zero K
  commShiftIso_add := F_ch_commShift_add K

private noncomputable instance F_h_commShift : (F_h K).CommShift ℤ :=
  CategoryTheory.Quotient.liftCommShift _ _ _ _

private lemma F_h_factors_commShift :
    NatTrans.CommShift (F_h_factors K).hom ℤ :=
  CategoryTheory.Quotient.liftCommShift_compatibility _ _ _ _

private noncomputable def F_cone_p1 {X Y : CochainComplex (ModuleCat.{0} (A1 K)) ℤ}
    (φ : X ⟶ Y) (n : ℤ) :
    F_objX K (CochainComplex.mappingCone φ) n ⟶ F_objX K X (n + 1) :=
  let f₀ : V1 K (CochainComplex.mappingCone φ) ⟨0⟩ n →ₗ[K] V1 K X ⟨0⟩ (n + 1) :=
    p1Map K ⟨0⟩ (homotopyCofiber.fstX φ n (n + 1) (upRel rfl))
  let f₁ : V1 K (CochainComplex.mappingCone φ) ⟨1⟩ n →ₗ[K] V1 K X ⟨1⟩ (n + 1) :=
    p1Map K ⟨1⟩ (homotopyCofiber.fstX φ n (n + 1) (upRel rfl))
  let f₂ : V1 K (CochainComplex.mappingCone φ) ⟨0⟩ n ×
        V1 K (CochainComplex.mappingCone φ) ⟨1⟩ n ×
        V1 K (CochainComplex.mappingCone φ) ⟨2⟩ (n - 1) →ₗ[K]
      V1 K X ⟨0⟩ (n + 1) × V1 K X ⟨1⟩ (n + 1) × V1 K X ⟨2⟩ ((n + 1) - 1) :=
    { toFun := fun p =>
        (f₀ p.1, f₁ p.2.1,
          -p1Map K ⟨2⟩ (homotopyCofiber.fstX φ (n - 1) n (upRel (by omega)) ≫
            shiftCast X (by omega : n = (n + 1) - 1)) p.2.2)
      map_add' := fun a b =>
        Prod.ext (map_add _ _ _) (Prod.ext (map_add _ _ _)
          (by change -p1Map K ⟨2⟩ _ (a.2.2 + b.2.2) = -p1Map K ⟨2⟩ _ a.2.2 + -p1Map K ⟨2⟩ _ b.2.2; rw [map_add]; abel))
      map_smul' := fun r p =>
        Prod.ext (map_smul _ _ _) (Prod.ext (map_smul _ _ _)
          (by change -p1Map K ⟨2⟩ _ (r • p.2.2) = r • (-p1Map K ⟨2⟩ _ p.2.2); rw [map_smul, smul_neg])) }
  mkA2Hom K f₀ f₁ f₂ rfl
    (by
      refine LinearMap.ext fun x₀ => Prod.ext (map_zero f₀) (Prod.ext ?_ ?_)
      · exact LinearMap.congr_fun (a1Map_nat K (homotopyCofiber.fstX φ n (n + 1) (upRel rfl))) x₀
      · change -p1Map K ⟨2⟩ _ 0 = 0; simp)
    rfl

private noncomputable def F_cone_i1 {X Y : CochainComplex (ModuleCat.{0} (A1 K)) ℤ}
    (φ : X ⟶ Y) (n : ℤ) :
    F_objX K X (n + 1) ⟶ F_objX K (CochainComplex.mappingCone φ) n :=
  let g₀ : V1 K X ⟨0⟩ (n + 1) →ₗ[K] V1 K (CochainComplex.mappingCone φ) ⟨0⟩ n :=
    p1Map K ⟨0⟩ (homotopyCofiber.inlX φ (n + 1) n (upRel rfl))
  let g₁ : V1 K X ⟨1⟩ (n + 1) →ₗ[K] V1 K (CochainComplex.mappingCone φ) ⟨1⟩ n :=
    p1Map K ⟨1⟩ (homotopyCofiber.inlX φ (n + 1) n (upRel rfl))
  let g₂ : V1 K X ⟨0⟩ (n + 1) × V1 K X ⟨1⟩ (n + 1) × V1 K X ⟨2⟩ ((n + 1) - 1) →ₗ[K]
      V1 K (CochainComplex.mappingCone φ) ⟨0⟩ n ×
        V1 K (CochainComplex.mappingCone φ) ⟨1⟩ n ×
        V1 K (CochainComplex.mappingCone φ) ⟨2⟩ (n - 1) :=
    { toFun := fun p =>
        (g₀ p.1, g₁ p.2.1,
          -p1Map K ⟨2⟩ (shiftCast X (by omega : (n + 1) - 1 = n) ≫
            homotopyCofiber.inlX φ n (n - 1) (upRel (by omega))) p.2.2)
      map_add' := fun a b =>
        Prod.ext (map_add _ _ _) (Prod.ext (map_add _ _ _)
          (by change -p1Map K ⟨2⟩ _ (a.2.2 + b.2.2) = -p1Map K ⟨2⟩ _ a.2.2 + -p1Map K ⟨2⟩ _ b.2.2; rw [map_add]; abel))
      map_smul' := fun r p =>
        Prod.ext (map_smul _ _ _) (Prod.ext (map_smul _ _ _)
          (by change -p1Map K ⟨2⟩ _ (r • p.2.2) = r • (-p1Map K ⟨2⟩ _ p.2.2); rw [map_smul, smul_neg])) }
  mkA2Hom K g₀ g₁ g₂ rfl
    (by
      refine LinearMap.ext fun x₀ => Prod.ext (map_zero g₀) (Prod.ext ?_ ?_)
      · exact LinearMap.congr_fun (a1Map_nat K (homotopyCofiber.inlX φ (n + 1) n (upRel rfl))) x₀
      · change -p1Map K ⟨2⟩ _ 0 = 0; simp)
    rfl

private noncomputable def F_cone_p2 {X Y : CochainComplex (ModuleCat.{0} (A1 K)) ℤ}
    (φ : X ⟶ Y) (n : ℤ) :
    F_objX K (CochainComplex.mappingCone φ) n ⟶ F_objX K Y n :=
  let f₀ : V1 K (CochainComplex.mappingCone φ) ⟨0⟩ n →ₗ[K] V1 K Y ⟨0⟩ n :=
    p1Map K ⟨0⟩ (homotopyCofiber.sndX φ n)
  let f₁ : V1 K (CochainComplex.mappingCone φ) ⟨1⟩ n →ₗ[K] V1 K Y ⟨1⟩ n :=
    p1Map K ⟨1⟩ (homotopyCofiber.sndX φ n)
  let f₂ : V1 K (CochainComplex.mappingCone φ) ⟨0⟩ n ×
        V1 K (CochainComplex.mappingCone φ) ⟨1⟩ n ×
        V1 K (CochainComplex.mappingCone φ) ⟨2⟩ (n - 1) →ₗ[K]
      V1 K Y ⟨0⟩ n × V1 K Y ⟨1⟩ n × V1 K Y ⟨2⟩ (n - 1) :=
    { toFun := fun p => (f₀ p.1, f₁ p.2.1, p1Map K ⟨2⟩ (homotopyCofiber.sndX φ (n - 1)) p.2.2)
      map_add' := fun _ _ => Prod.ext (map_add _ _ _) (Prod.ext (map_add _ _ _) (map_add _ _ _))
      map_smul' := fun _ _ => Prod.ext (map_smul _ _ _) (Prod.ext (map_smul _ _ _) (map_smul _ _ _)) }
  mkA2Hom K f₀ f₁ f₂ rfl
    (by
      refine LinearMap.ext fun x₀ => Prod.ext (map_zero f₀) (Prod.ext ?_ ?_)
      · exact LinearMap.congr_fun (a1Map_nat K (homotopyCofiber.sndX φ n)) x₀
      · change p1Map K ⟨2⟩ _ 0 = 0; simp)
    rfl

private lemma F_cone_p1_i1 {X Y : CochainComplex (ModuleCat.{0} (A1 K)) ℤ} (φ : X ⟶ Y) (n : ℤ) :
    F_cone_i1 K φ n ≫ F_cone_p1 K φ n = 𝟙 _ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun ⟨x₀, x₁, ⟨u₀, u₁, u₂⟩⟩ => TriRep.ext ?_ ?_ ?_)
  · change p1Map K ⟨0⟩ (homotopyCofiber.fstX φ n (n + 1) (upRel rfl))
        (p1Map K ⟨0⟩ (homotopyCofiber.inlX φ (n + 1) n (upRel rfl)) x₀) = x₀
    rw [p1Map_comp_apply, homotopyCofiber.inlX_fstX, p1Map_id, LinearMap.id_apply]
  · change p1Map K ⟨1⟩ (homotopyCofiber.fstX φ n (n + 1) (upRel rfl))
        (p1Map K ⟨1⟩ (homotopyCofiber.inlX φ (n + 1) n (upRel rfl)) x₁) = x₁
    rw [p1Map_comp_apply, homotopyCofiber.inlX_fstX, p1Map_id, LinearMap.id_apply]
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change p1Map K ⟨0⟩ (homotopyCofiber.fstX φ n (n + 1) (upRel rfl))
          (p1Map K ⟨0⟩ (homotopyCofiber.inlX φ (n + 1) n (upRel rfl)) u₀) = u₀
      rw [p1Map_comp_apply, homotopyCofiber.inlX_fstX, p1Map_id, LinearMap.id_apply]
    · change p1Map K ⟨1⟩ (homotopyCofiber.fstX φ n (n + 1) (upRel rfl))
          (p1Map K ⟨1⟩ (homotopyCofiber.inlX φ (n + 1) n (upRel rfl)) u₁) = u₁
      rw [p1Map_comp_apply, homotopyCofiber.inlX_fstX, p1Map_id, LinearMap.id_apply]
    · change -p1Map K ⟨2⟩ (homotopyCofiber.fstX φ (n - 1) n (upRel (by omega)) ≫
            shiftCast X (by omega : n = (n + 1) - 1))
          (-p1Map K ⟨2⟩ (shiftCast X (by omega : (n + 1) - 1 = n) ≫
            homotopyCofiber.inlX φ n (n - 1) (upRel (by omega))) u₂) = u₂
      rw [map_neg, neg_neg, p1Map_comp_apply, Category.assoc,
        homotopyCofiber.inlX_fstX_assoc, shiftCast_comp, shiftCast_rfl,
        p1Map_id, LinearMap.id_apply]

private lemma F_cone_i1_p2 {X Y : CochainComplex (ModuleCat.{0} (A1 K)) ℤ} (φ : X ⟶ Y) (n : ℤ) :
    F_cone_i1 K φ n ≫ F_cone_p2 K φ n = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun ⟨x₀, x₁, ⟨u₀, u₁, u₂⟩⟩ => TriRep.ext ?_ ?_ ?_)
  · change p1Map K ⟨0⟩ (homotopyCofiber.sndX φ n)
        (p1Map K ⟨0⟩ (homotopyCofiber.inlX φ (n + 1) n (upRel rfl)) x₀) = 0
    rw [p1Map_comp_apply, homotopyCofiber.inlX_sndX, p1Map_zero, LinearMap.zero_apply]
  · change p1Map K ⟨1⟩ (homotopyCofiber.sndX φ n)
        (p1Map K ⟨1⟩ (homotopyCofiber.inlX φ (n + 1) n (upRel rfl)) x₁) = 0
    rw [p1Map_comp_apply, homotopyCofiber.inlX_sndX, p1Map_zero, LinearMap.zero_apply]
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change p1Map K ⟨0⟩ (homotopyCofiber.sndX φ n)
          (p1Map K ⟨0⟩ (homotopyCofiber.inlX φ (n + 1) n (upRel rfl)) u₀) = 0
      rw [p1Map_comp_apply, homotopyCofiber.inlX_sndX, p1Map_zero, LinearMap.zero_apply]
    · change p1Map K ⟨1⟩ (homotopyCofiber.sndX φ n)
          (p1Map K ⟨1⟩ (homotopyCofiber.inlX φ (n + 1) n (upRel rfl)) u₁) = 0
      rw [p1Map_comp_apply, homotopyCofiber.inlX_sndX, p1Map_zero, LinearMap.zero_apply]
    · change p1Map K ⟨2⟩ (homotopyCofiber.sndX φ (n - 1))
          (-p1Map K ⟨2⟩ (shiftCast X (by omega : (n + 1) - 1 = n) ≫
            homotopyCofiber.inlX φ n (n - 1) (upRel (by omega))) u₂) = 0
      rw [map_neg, p1Map_comp_apply, Category.assoc, homotopyCofiber.inlX_sndX,
        Limits.comp_zero, p1Map_zero, LinearMap.zero_apply, neg_zero]

private lemma F_cone_inr_p1 {X Y : CochainComplex (ModuleCat.{0} (A1 K)) ℤ} (φ : X ⟶ Y) (n : ℤ) :
    F_map_f K (CochainComplex.mappingCone.inr φ) n ≫ F_cone_p1 K φ n = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun ⟨x₀, x₁, ⟨u₀, u₁, u₂⟩⟩ => TriRep.ext ?_ ?_ ?_)
  · change p1Map K ⟨0⟩ (homotopyCofiber.fstX φ n (n + 1) (upRel rfl))
        (p1Map K ⟨0⟩ (homotopyCofiber.inrX φ n) x₀) = 0
    rw [p1Map_comp_apply, homotopyCofiber.inrX_fstX, p1Map_zero, LinearMap.zero_apply]
  · change p1Map K ⟨1⟩ (homotopyCofiber.fstX φ n (n + 1) (upRel rfl))
        (p1Map K ⟨1⟩ (homotopyCofiber.inrX φ n) x₁) = 0
    rw [p1Map_comp_apply, homotopyCofiber.inrX_fstX, p1Map_zero, LinearMap.zero_apply]
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change p1Map K ⟨0⟩ (homotopyCofiber.fstX φ n (n + 1) (upRel rfl))
          (p1Map K ⟨0⟩ (homotopyCofiber.inrX φ n) u₀) = 0
      rw [p1Map_comp_apply, homotopyCofiber.inrX_fstX, p1Map_zero, LinearMap.zero_apply]
    · change p1Map K ⟨1⟩ (homotopyCofiber.fstX φ n (n + 1) (upRel rfl))
          (p1Map K ⟨1⟩ (homotopyCofiber.inrX φ n) u₁) = 0
      rw [p1Map_comp_apply, homotopyCofiber.inrX_fstX, p1Map_zero, LinearMap.zero_apply]
    · change -p1Map K ⟨2⟩ (homotopyCofiber.fstX φ (n - 1) n (upRel (by omega)) ≫
            shiftCast X (by omega : n = (n + 1) - 1))
          (p1Map K ⟨2⟩ (homotopyCofiber.inrX φ (n - 1)) u₂) = 0
      rw [p1Map_comp_apply, ← Category.assoc, homotopyCofiber.inrX_fstX,
        Limits.zero_comp, p1Map_zero, LinearMap.zero_apply, neg_zero]

private lemma F_cone_inr_p2 {X Y : CochainComplex (ModuleCat.{0} (A1 K)) ℤ} (φ : X ⟶ Y) (n : ℤ) :
    F_map_f K (CochainComplex.mappingCone.inr φ) n ≫ F_cone_p2 K φ n = 𝟙 _ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun ⟨x₀, x₁, ⟨u₀, u₁, u₂⟩⟩ => TriRep.ext ?_ ?_ ?_)
  · change p1Map K ⟨0⟩ (homotopyCofiber.sndX φ n) (p1Map K ⟨0⟩ (homotopyCofiber.inrX φ n) x₀) = x₀
    rw [p1Map_comp_apply, homotopyCofiber.inrX_sndX, p1Map_id, LinearMap.id_apply]
  · change p1Map K ⟨1⟩ (homotopyCofiber.sndX φ n) (p1Map K ⟨1⟩ (homotopyCofiber.inrX φ n) x₁) = x₁
    rw [p1Map_comp_apply, homotopyCofiber.inrX_sndX, p1Map_id, LinearMap.id_apply]
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change p1Map K ⟨0⟩ (homotopyCofiber.sndX φ n) (p1Map K ⟨0⟩ (homotopyCofiber.inrX φ n) u₀) = u₀
      rw [p1Map_comp_apply, homotopyCofiber.inrX_sndX, p1Map_id, LinearMap.id_apply]
    · change p1Map K ⟨1⟩ (homotopyCofiber.sndX φ n) (p1Map K ⟨1⟩ (homotopyCofiber.inrX φ n) u₁) = u₁
      rw [p1Map_comp_apply, homotopyCofiber.inrX_sndX, p1Map_id, LinearMap.id_apply]
    · change p1Map K ⟨2⟩ (homotopyCofiber.sndX φ (n - 1))
          (p1Map K ⟨2⟩ (homotopyCofiber.inrX φ (n - 1)) u₂) = u₂
      rw [p1Map_comp_apply, homotopyCofiber.inrX_sndX, p1Map_id, LinearMap.id_apply]

private lemma F_cone_decomp {X Y : CochainComplex (ModuleCat.{0} (A1 K)) ℤ} (φ : X ⟶ Y) (n : ℤ) :
    F_cone_p1 K φ n ≫ F_cone_i1 K φ n +
      F_cone_p2 K φ n ≫ F_map_f K (CochainComplex.mappingCone.inr φ) n = 𝟙 _ := by
  have h1 := homotopyCofiber.ext_to_X φ n (n + 1) (upRel rfl)
    (f := homotopyCofiber.fstX φ n (n + 1) (upRel rfl) ≫ homotopyCofiber.inlX φ (n + 1) n (upRel rfl) +
      homotopyCofiber.sndX φ n ≫ homotopyCofiber.inrX φ n) (g := 𝟙 _) (by simp) (by simp)
  have h2 := homotopyCofiber.ext_to_X φ (n - 1) n (upRel (by omega))
    (f := homotopyCofiber.fstX φ (n - 1) n (upRel (by omega)) ≫
        homotopyCofiber.inlX φ n (n - 1) (upRel (by omega)) +
      homotopyCofiber.sndX φ (n - 1) ≫ homotopyCofiber.inrX φ (n - 1)) (g := 𝟙 _) (by simp) (by simp)
  refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
  dsimp only [F_objX, V1, CochainComplex.mappingCone] at y
  rcases y with ⟨x₀, x₁, ⟨u₀, u₁, u₂⟩⟩
  refine TriRep.ext ?_ ?_ ?_
  · change p1Map K ⟨0⟩ (homotopyCofiber.inlX φ (n + 1) n (upRel rfl))
        (p1Map K ⟨0⟩ (homotopyCofiber.fstX φ n (n + 1) (upRel rfl)) x₀) +
      p1Map K ⟨0⟩ (homotopyCofiber.inrX φ n) (p1Map K ⟨0⟩ (homotopyCofiber.sndX φ n) x₀) = x₀
    rw [p1Map_comp_apply, p1Map_comp_apply, ← LinearMap.add_apply, ← p1Map_add, h1, p1Map_id,
      LinearMap.id_apply]
  · change p1Map K ⟨1⟩ (homotopyCofiber.inlX φ (n + 1) n (upRel rfl))
        (p1Map K ⟨1⟩ (homotopyCofiber.fstX φ n (n + 1) (upRel rfl)) x₁) +
      p1Map K ⟨1⟩ (homotopyCofiber.inrX φ n) (p1Map K ⟨1⟩ (homotopyCofiber.sndX φ n) x₁) = x₁
    rw [p1Map_comp_apply, p1Map_comp_apply, ← LinearMap.add_apply, ← p1Map_add, h1, p1Map_id,
      LinearMap.id_apply]
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change p1Map K ⟨0⟩ (homotopyCofiber.inlX φ (n + 1) n (upRel rfl))
          (p1Map K ⟨0⟩ (homotopyCofiber.fstX φ n (n + 1) (upRel rfl)) u₀) +
        p1Map K ⟨0⟩ (homotopyCofiber.inrX φ n) (p1Map K ⟨0⟩ (homotopyCofiber.sndX φ n) u₀) = u₀
      rw [p1Map_comp_apply, p1Map_comp_apply, ← LinearMap.add_apply, ← p1Map_add, h1, p1Map_id,
        LinearMap.id_apply]
    · change p1Map K ⟨1⟩ (homotopyCofiber.inlX φ (n + 1) n (upRel rfl))
          (p1Map K ⟨1⟩ (homotopyCofiber.fstX φ n (n + 1) (upRel rfl)) u₁) +
        p1Map K ⟨1⟩ (homotopyCofiber.inrX φ n) (p1Map K ⟨1⟩ (homotopyCofiber.sndX φ n) u₁) = u₁
      rw [p1Map_comp_apply, p1Map_comp_apply, ← LinearMap.add_apply, ← p1Map_add, h1, p1Map_id,
        LinearMap.id_apply]
    · change -p1Map K ⟨2⟩ (shiftCast X (by omega : (n + 1) - 1 = n) ≫
            homotopyCofiber.inlX φ n (n - 1) (upRel (by omega)))
          (-p1Map K ⟨2⟩ (homotopyCofiber.fstX φ (n - 1) n (upRel (by omega)) ≫
            shiftCast X (by omega : n = (n + 1) - 1)) u₂) +
        p1Map K ⟨2⟩ (homotopyCofiber.inrX φ (n - 1)) (p1Map K ⟨2⟩ (homotopyCofiber.sndX φ (n - 1)) u₂) = u₂
      rw [map_neg, neg_neg, p1Map_comp_apply, p1Map_comp_apply]
      have hsc : shiftCast X (by omega : n = (n + 1) - 1) ≫
          (shiftCast X (by omega : (n + 1) - 1 = n) ≫
            homotopyCofiber.inlX φ n (n - 1) (upRel (by omega))) =
          homotopyCofiber.inlX φ n (n - 1) (upRel (by omega)) := by
        rw [← Category.assoc, shiftCast_comp, shiftCast_rfl, Category.id_comp]
      have hcomp : (homotopyCofiber.fstX φ (n - 1) n (upRel (by omega)) ≫
          shiftCast X (by omega : n = (n + 1) - 1)) ≫
          (shiftCast X (by omega : (n + 1) - 1 = n) ≫
            homotopyCofiber.inlX φ n (n - 1) (upRel (by omega))) =
          homotopyCofiber.fstX φ (n - 1) n (upRel (by omega)) ≫
            homotopyCofiber.inlX φ n (n - 1) (upRel (by omega)) := by
        rw [Category.assoc, hsc]
      rw [hcomp, ← LinearMap.add_apply, ← p1Map_add, h2, p1Map_id, LinearMap.id_apply]

private lemma F_cone_d_comm_p1 {X Y : CochainComplex (ModuleCat.{0} (A1 K)) ℤ}
    (φ : X ⟶ Y) (i : ℤ) :
    F_objD_pos K (CochainComplex.mappingCone φ) (rfl : i + 1 = i + 1) ≫ F_cone_p1 K φ (i + 1) =
      F_cone_p1 K φ i ≫ (-F_objD_pos K X (rfl : i + 1 + 1 = i + 1 + 1)) := by
  have hd_fst : (CochainComplex.mappingCone φ).d i (i + 1) ≫
        homotopyCofiber.fstX φ (i + 1) (i + 1 + 1) (upRel rfl) =
      -homotopyCofiber.fstX φ i (i + 1) (upRel rfl) ≫ X.d (i + 1) (i + 1 + 1) :=
    homotopyCofiber.d_fstX φ i (i + 1) (i + 1 + 1) (upRel rfl) (upRel rfl)
  dsimp only [CochainComplex.mappingCone] at hd_fst
  refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
  dsimp only [F_objX, V1, CochainComplex.mappingCone] at y
  rcases y with ⟨x₀, x₁, ⟨u₀, u₁, u₂⟩⟩
  refine TriRep.ext ?_ ?_ ?_
  · change p1Map K ⟨0⟩ (homotopyCofiber.fstX φ (i + 1) (i + 1 + 1) (upRel rfl))
        (p1Map K ⟨0⟩ ((homotopyCofiber φ).d i (i + 1)) x₀) =
      -(p1Map K ⟨0⟩ (X.d (i + 1) (i + 1 + 1)) (p1Map K ⟨0⟩ (homotopyCofiber.fstX φ i (i + 1) (upRel rfl)) x₀))
    rw [p1Map_comp_apply, p1Map_comp_apply, hd_fst, p1Map_neg, LinearMap.neg_apply]
  · change p1Map K ⟨1⟩ (homotopyCofiber.fstX φ (i + 1) (i + 1 + 1) (upRel rfl))
        (p1Map K ⟨1⟩ ((homotopyCofiber φ).d i (i + 1)) x₁) =
      -(p1Map K ⟨1⟩ (X.d (i + 1) (i + 1 + 1)) (p1Map K ⟨1⟩ (homotopyCofiber.fstX φ i (i + 1) (upRel rfl)) x₁))
    rw [p1Map_comp_apply, p1Map_comp_apply, hd_fst, p1Map_neg, LinearMap.neg_apply]
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change p1Map K ⟨0⟩ (homotopyCofiber.fstX φ (i + 1) (i + 1 + 1) (upRel rfl))
          (p1Map K ⟨0⟩ ((homotopyCofiber φ).d i (i + 1)) u₀) =
        -(p1Map K ⟨0⟩ (X.d (i + 1) (i + 1 + 1)) (p1Map K ⟨0⟩ (homotopyCofiber.fstX φ i (i + 1) (upRel rfl)) u₀))
      rw [p1Map_comp_apply, p1Map_comp_apply, hd_fst, p1Map_neg, LinearMap.neg_apply]
    · change p1Map K ⟨1⟩ (homotopyCofiber.fstX φ (i + 1) (i + 1 + 1) (upRel rfl))
          (p1Map K ⟨1⟩ ((homotopyCofiber φ).d i (i + 1)) u₁) =
        -(p1Map K ⟨1⟩ (X.d (i + 1) (i + 1 + 1)) (p1Map K ⟨1⟩ (homotopyCofiber.fstX φ i (i + 1) (upRel rfl)) u₁))
      rw [p1Map_comp_apply, p1Map_comp_apply, hd_fst, p1Map_neg, LinearMap.neg_apply]
    · change -p1Map K ⟨2⟩ (homotopyCofiber.fstX φ (i + 1 - 1) (i + 1) (upRel (by omega)) ≫
            shiftCast X (by omega : i + 1 = (i + 1 + 1) - 1))
          (p1Map K ⟨2⟩ (shiftCast (homotopyCofiber φ) (by omega : i = (i + 1) - 1))
              (c1Map K ((homotopyCofiber φ).X i) u₀ +
                b1Map K ((homotopyCofiber φ).X i) u₁) -
            p1Map K ⟨2⟩ ((homotopyCofiber φ).d (i - 1) (i + 1 - 1)) u₂) =
        -(p1Map K ⟨2⟩ (shiftCast X (by omega : i + 1 = (i + 1 + 1) - 1))
            (c1Map K (X.X (i + 1)) (p1Map K ⟨0⟩ (homotopyCofiber.fstX φ i (i + 1) (upRel rfl)) u₀) +
              b1Map K (X.X (i + 1)) (p1Map K ⟨1⟩ (homotopyCofiber.fstX φ i (i + 1) (upRel rfl)) u₁)) -
          p1Map K ⟨2⟩ (X.d ((i + 1) - 1) ((i + 1 + 1) - 1))
            (-p1Map K ⟨2⟩ (homotopyCofiber.fstX φ (i - 1) i (upRel (by omega)) ≫
              shiftCast X (by omega : i = (i + 1) - 1)) u₂))
      have hc := LinearMap.congr_fun (c1Map_nat K (homotopyCofiber.fstX φ i (i + 1) (upRel rfl))) u₀
      have hb := LinearMap.congr_fun (b1Map_nat K (homotopyCofiber.fstX φ i (i + 1) (upRel rfl))) u₁
      simp only [LinearMap.comp_apply] at hc hb
      have hfst_sc_aux : ∀ (k : ℤ) (hk : i = k) (hrel : k + 1 = i + 1),
          shiftCast (homotopyCofiber φ) hk ≫
            homotopyCofiber.fstX φ k (i + 1) (upRel hrel) ≫
              shiftCast X (by omega : i + 1 = (i + 1 + 1) - 1) =
            homotopyCofiber.fstX φ i (i + 1) (upRel rfl) ≫
              shiftCast X (by omega : i + 1 = (i + 1 + 1) - 1) := by
        rintro k rfl _; rw [shiftCast_rfl, Category.id_comp]
      have hfst_sc : p1Map K ⟨2⟩ (homotopyCofiber.fstX φ (i + 1 - 1) (i + 1) (upRel (by omega)) ≫
            shiftCast X (by omega : i + 1 = (i + 1 + 1) - 1))
          (p1Map K ⟨2⟩ (shiftCast (homotopyCofiber φ) (by omega : i = (i + 1) - 1))
            (c1Map K ((homotopyCofiber φ).X i) u₀ +
              b1Map K ((homotopyCofiber φ).X i) u₁)) =
          p1Map K ⟨2⟩ (shiftCast X (by omega : i + 1 = (i + 1 + 1) - 1))
            (p1Map K ⟨2⟩ (homotopyCofiber.fstX φ i (i + 1) (upRel rfl))
              (c1Map K ((homotopyCofiber φ).X i) u₀ +
                b1Map K ((homotopyCofiber φ).X i) u₁)) := by
        rw [p1Map_comp_apply, p1Map_comp_apply,
          hfst_sc_aux (i + 1 - 1) (by omega) (by omega)]
      have hd0 : (homotopyCofiber φ).d (i - 1) (i + 1 - 1) ≫
            homotopyCofiber.fstX φ (i + 1 - 1) (i + 1) (upRel (by omega)) =
          -(homotopyCofiber.fstX φ (i - 1) (i + 1 - 1) (upRel (by omega)) ≫
            X.d (i + 1 - 1) (i + 1)) :=
        homotopyCofiber.d_fstX φ (i - 1) (i + 1 - 1) (i + 1) (upRel (by omega)) (upRel (by omega))
      have hfst_aux : ∀ (j : ℤ) (hj : i = j),
          homotopyCofiber.fstX φ (i - 1) i (upRel (by omega)) ≫ shiftCast X hj =
            homotopyCofiber.fstX φ (i - 1) j (upRel (by omega)) := by
        rintro j rfl; rw [shiftCast_rfl, Category.comp_id]
      have hd_fst' : (homotopyCofiber φ).d (i - 1) (i + 1 - 1) ≫
          homotopyCofiber.fstX φ (i + 1 - 1) (i + 1) (upRel (by omega)) ≫
            shiftCast X (by omega : i + 1 = (i + 1 + 1) - 1) =
          -((homotopyCofiber.fstX φ (i - 1) i (upRel (by omega)) ≫
              shiftCast X (by omega : i = (i + 1) - 1)) ≫
            X.d ((i + 1) - 1) ((i + 1 + 1) - 1)) := by
        rw [← Category.assoc, hd0, Preadditive.neg_comp, Category.assoc,
          shiftCast_d X (rfl : i + 1 - 1 = i + 1 - 1) (by omega : i + 1 = (i + 1 + 1) - 1),
          shiftCast_rfl, Category.id_comp, hfst_aux (i + 1 - 1) (by omega)]
      have hcb : p1Map K ⟨2⟩ (homotopyCofiber.fstX φ i (i + 1) (upRel rfl))
            (c1Map K ((homotopyCofiber φ).X i) u₀ + b1Map K ((homotopyCofiber φ).X i) u₁) =
          c1Map K (X.X (i + 1)) (p1Map K ⟨0⟩ (homotopyCofiber.fstX φ i (i + 1) (upRel rfl)) u₀) +
            b1Map K (X.X (i + 1)) (p1Map K ⟨1⟩ (homotopyCofiber.fstX φ i (i + 1) (upRel rfl)) u₁) := by
        erw [LinearMap.map_add, hc, hb]
      rw [map_sub, neg_sub, p1Map_comp_apply (f := (homotopyCofiber φ).d (i - 1) (i + 1 - 1)),
        hd_fst', p1Map_neg, LinearMap.neg_apply, ← p1Map_comp_apply, hfst_sc, hcb]
      rw [map_neg, neg_sub]

private lemma F_cone_d_comm_p2 {X Y : CochainComplex (ModuleCat.{0} (A1 K)) ℤ}
    (φ : X ⟶ Y) (i : ℤ) :
    F_objD_pos K (CochainComplex.mappingCone φ) (rfl : i + 1 = i + 1) ≫ F_cone_p2 K φ (i + 1) =
      F_cone_p1 K φ i ≫ F_map_f K φ (i + 1) + F_cone_p2 K φ i ≫ F_objD_pos K Y (rfl : i + 1 = i + 1) := by
  have hd_snd : (CochainComplex.mappingCone φ).d i (i + 1) ≫ homotopyCofiber.sndX φ (i + 1) =
      homotopyCofiber.fstX φ i (i + 1) (upRel rfl) ≫ φ.f (i + 1) +
        homotopyCofiber.sndX φ i ≫ Y.d i (i + 1) :=
    homotopyCofiber.d_sndX φ i (i + 1) (upRel rfl)
  dsimp only [CochainComplex.mappingCone] at hd_snd
  refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
  dsimp only [F_objX, V1, CochainComplex.mappingCone] at y
  rcases y with ⟨x₀, x₁, ⟨u₀, u₁, u₂⟩⟩
  refine TriRep.ext ?_ ?_ ?_
  · change p1Map K ⟨0⟩ (homotopyCofiber.sndX φ (i + 1)) (p1Map K ⟨0⟩ ((homotopyCofiber φ).d i (i + 1)) x₀) =
      p1Map K ⟨0⟩ (φ.f (i + 1)) (p1Map K ⟨0⟩ (homotopyCofiber.fstX φ i (i + 1) (upRel rfl)) x₀) +
        p1Map K ⟨0⟩ (Y.d i (i + 1)) (p1Map K ⟨0⟩ (homotopyCofiber.sndX φ i) x₀)
    rw [p1Map_comp_apply, hd_snd, p1Map_add, LinearMap.add_apply, p1Map_comp_apply, p1Map_comp_apply]
  · change p1Map K ⟨1⟩ (homotopyCofiber.sndX φ (i + 1)) (p1Map K ⟨1⟩ ((homotopyCofiber φ).d i (i + 1)) x₁) =
      p1Map K ⟨1⟩ (φ.f (i + 1)) (p1Map K ⟨1⟩ (homotopyCofiber.fstX φ i (i + 1) (upRel rfl)) x₁) +
        p1Map K ⟨1⟩ (Y.d i (i + 1)) (p1Map K ⟨1⟩ (homotopyCofiber.sndX φ i) x₁)
    rw [p1Map_comp_apply, hd_snd, p1Map_add, LinearMap.add_apply, p1Map_comp_apply, p1Map_comp_apply]
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change p1Map K ⟨0⟩ (homotopyCofiber.sndX φ (i + 1)) (p1Map K ⟨0⟩ ((homotopyCofiber φ).d i (i + 1)) u₀) =
        p1Map K ⟨0⟩ (φ.f (i + 1)) (p1Map K ⟨0⟩ (homotopyCofiber.fstX φ i (i + 1) (upRel rfl)) u₀) +
          p1Map K ⟨0⟩ (Y.d i (i + 1)) (p1Map K ⟨0⟩ (homotopyCofiber.sndX φ i) u₀)
      rw [p1Map_comp_apply, hd_snd, p1Map_add, LinearMap.add_apply, p1Map_comp_apply, p1Map_comp_apply]
    · change p1Map K ⟨1⟩ (homotopyCofiber.sndX φ (i + 1)) (p1Map K ⟨1⟩ ((homotopyCofiber φ).d i (i + 1)) u₁) =
        p1Map K ⟨1⟩ (φ.f (i + 1)) (p1Map K ⟨1⟩ (homotopyCofiber.fstX φ i (i + 1) (upRel rfl)) u₁) +
          p1Map K ⟨1⟩ (Y.d i (i + 1)) (p1Map K ⟨1⟩ (homotopyCofiber.sndX φ i) u₁)
      rw [p1Map_comp_apply, hd_snd, p1Map_add, LinearMap.add_apply, p1Map_comp_apply, p1Map_comp_apply]
    · change p1Map K ⟨2⟩ (homotopyCofiber.sndX φ (i + 1 - 1))
          (p1Map K ⟨2⟩ (shiftCast (homotopyCofiber φ) (by omega : i = (i + 1) - 1))
              (c1Map K ((homotopyCofiber φ).X i) u₀ +
                b1Map K ((homotopyCofiber φ).X i) u₁) -
            p1Map K ⟨2⟩ ((homotopyCofiber φ).d (i - 1) (i + 1 - 1)) u₂) =
        p1Map K ⟨2⟩ (φ.f ((i + 1) - 1))
            (-p1Map K ⟨2⟩ (homotopyCofiber.fstX φ (i - 1) i (upRel (by omega)) ≫
              shiftCast X (by omega : i = (i + 1) - 1)) u₂) +
          (p1Map K ⟨2⟩ (shiftCast Y (by omega : i = (i + 1) - 1))
              (c1Map K (Y.X i) (p1Map K ⟨0⟩ (homotopyCofiber.sndX φ i) u₀) +
                b1Map K (Y.X i) (p1Map K ⟨1⟩ (homotopyCofiber.sndX φ i) u₁)) -
            p1Map K ⟨2⟩ (Y.d (i - 1) (i + 1 - 1)) (p1Map K ⟨2⟩ (homotopyCofiber.sndX φ (i - 1)) u₂))
      have hc := LinearMap.congr_fun (c1Map_nat K (homotopyCofiber.sndX φ i)) u₀
      have hb := LinearMap.congr_fun (b1Map_nat K (homotopyCofiber.sndX φ i)) u₁
      simp only [LinearMap.comp_apply] at hc hb
      have hsnd_sc_aux : ∀ (k : ℤ) (hk : i = k),
          shiftCast (homotopyCofiber φ) hk ≫ homotopyCofiber.sndX φ k =
            homotopyCofiber.sndX φ i ≫ shiftCast Y hk := by
        rintro k rfl; rw [shiftCast_rfl, shiftCast_rfl, Category.id_comp, Category.comp_id]
      have hsnd_sc : p1Map K ⟨2⟩ (homotopyCofiber.sndX φ (i + 1 - 1))
            (p1Map K ⟨2⟩ (shiftCast (homotopyCofiber φ) (by omega : i = (i + 1) - 1))
              (c1Map K ((homotopyCofiber φ).X i) u₀ +
                b1Map K ((homotopyCofiber φ).X i) u₁)) =
          p1Map K ⟨2⟩ (shiftCast Y (by omega : i = (i + 1) - 1))
            (p1Map K ⟨2⟩ (homotopyCofiber.sndX φ i)
              (c1Map K ((homotopyCofiber φ).X i) u₀ +
                b1Map K ((homotopyCofiber φ).X i) u₁)) := by
        rw [p1Map_comp_apply, p1Map_comp_apply, hsnd_sc_aux (i + 1 - 1) (by omega)]
      have hd_snd' : (homotopyCofiber φ).d (i - 1) (i + 1 - 1) ≫
            homotopyCofiber.sndX φ (i + 1 - 1) =
          homotopyCofiber.fstX φ (i - 1) (i + 1 - 1) (upRel (by omega)) ≫ φ.f (i + 1 - 1) +
            homotopyCofiber.sndX φ (i - 1) ≫ Y.d (i - 1) (i + 1 - 1) :=
        homotopyCofiber.d_sndX φ (i - 1) (i + 1 - 1) (upRel (by omega))
      have hfst_aux : ∀ (j : ℤ) (hj : i = j),
          homotopyCofiber.fstX φ (i - 1) i (upRel (by omega)) ≫ shiftCast X hj =
            homotopyCofiber.fstX φ (i - 1) j (upRel (by omega)) := by
        rintro j rfl; rw [shiftCast_rfl, Category.comp_id]
      have hfst_eq := hfst_aux (i + 1 - 1) (by omega)
      have hφ : p1Map K ⟨2⟩ (φ.f ((i + 1) - 1))
            (-p1Map K ⟨2⟩ (homotopyCofiber.fstX φ (i - 1) i (upRel (by omega)) ≫
              shiftCast X (by omega : i = (i + 1) - 1)) u₂) =
          -p1Map K ⟨2⟩ (homotopyCofiber.fstX φ (i - 1) (i + 1 - 1) (upRel (by omega)) ≫
            φ.f (i + 1 - 1)) u₂ := by
        rw [map_neg, hfst_eq, p1Map_comp_apply]
      have hcb : p1Map K ⟨2⟩ (homotopyCofiber.sndX φ i)
            (c1Map K ((homotopyCofiber φ).X i) u₀ + b1Map K ((homotopyCofiber φ).X i) u₁) =
          c1Map K (Y.X i) (p1Map K ⟨0⟩ (homotopyCofiber.sndX φ i) u₀) +
            b1Map K (Y.X i) (p1Map K ⟨1⟩ (homotopyCofiber.sndX φ i) u₁) := by
        erw [LinearMap.map_add, hc, hb]
      rw [map_sub, hsnd_sc, hcb,
        p1Map_comp_apply (f := (homotopyCofiber φ).d (i - 1) (i + 1 - 1)), hd_snd',
        p1Map_add, LinearMap.add_apply, p1Map_comp_apply, hφ]
      abel

private lemma F_obj_d_pos (Z : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) (i : ℤ) :
    (F_obj K Z).d i (i + 1) = F_objD_pos K Z rfl :=
  F_objD_eq K Z rfl

private lemma F_coneIso_hom_inv_id {X Y : CochainComplex (ModuleCat.{0} (A1 K)) ℤ}
    (φ : X ⟶ Y) (n : ℤ) :
    (F_cone_p1 K φ n ≫ homotopyCofiber.inlX (F_map K φ) (n + 1) n (upRel rfl) +
        F_cone_p2 K φ n ≫ homotopyCofiber.inrX (F_map K φ) n) ≫
      (homotopyCofiber.fstX (F_map K φ) n (n + 1) (upRel rfl) ≫ F_cone_i1 K φ n +
        homotopyCofiber.sndX (F_map K φ) n ≫ F_map_f K (CochainComplex.mappingCone.inr φ) n) =
      𝟙 ((F_obj K (CochainComplex.mappingCone φ)).X n) := by
  let p1 : (F_obj K (CochainComplex.mappingCone φ)).X n ⟶ (F_obj K X).X (n + 1) := F_cone_p1 K φ n
  let p2 : (F_obj K (CochainComplex.mappingCone φ)).X n ⟶ (F_obj K Y).X n := F_cone_p2 K φ n
  let i1 : (F_obj K X).X (n + 1) ⟶ (F_obj K (CochainComplex.mappingCone φ)).X n := F_cone_i1 K φ n
  let i2 : (F_obj K Y).X n ⟶ (F_obj K (CochainComplex.mappingCone φ)).X n :=
    F_map_f K (CochainComplex.mappingCone.inr φ) n
  let inl : (F_obj K X).X (n + 1) ⟶ homotopyCofiber.X (F_map K φ) n :=
    homotopyCofiber.inlX (F_map K φ) (n + 1) n (upRel rfl)
  let inr : (F_obj K Y).X n ⟶ homotopyCofiber.X (F_map K φ) n :=
    homotopyCofiber.inrX (F_map K φ) n
  let fst : homotopyCofiber.X (F_map K φ) n ⟶ (F_obj K X).X (n + 1) :=
    homotopyCofiber.fstX (F_map K φ) n (n + 1) (upRel rfl)
  let snd : homotopyCofiber.X (F_map K φ) n ⟶ (F_obj K Y).X n :=
    homotopyCofiber.sndX (F_map K φ) n
  have hdecomp : p1 ≫ i1 + p2 ≫ i2 = 𝟙 _ := F_cone_decomp K φ n
  change (p1 ≫ inl + p2 ≫ inr) ≫ (fst ≫ i1 + snd ≫ i2) = 𝟙 _
  rw [Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add,
    Category.assoc, Category.assoc, Category.assoc, Category.assoc]
  have ha1 : inl ≫ (fst ≫ i1) = i1 := by
    dsimp only [inl, fst]; rw [homotopyCofiber.inlX_fstX_assoc]
  have ha2 : inl ≫ (snd ≫ i2) = 0 := by
    dsimp only [inl, snd]; rw [homotopyCofiber.inlX_sndX_assoc, Limits.zero_comp]
  have hb1 : inr ≫ (fst ≫ i1) = 0 := by
    dsimp only [inr, fst]; rw [homotopyCofiber.inrX_fstX_assoc, Limits.zero_comp]
  have hb2 : inr ≫ (snd ≫ i2) = i2 := by
    dsimp only [inr, snd]; rw [homotopyCofiber.inrX_sndX_assoc]
  rw [ha1, ha2, hb1, hb2, Limits.comp_zero, Limits.comp_zero, add_zero, zero_add]
  exact hdecomp

private lemma F_coneIso_inv_hom_id {X Y : CochainComplex (ModuleCat.{0} (A1 K)) ℤ}
    (φ : X ⟶ Y) (n : ℤ) :
    (homotopyCofiber.fstX (F_map K φ) n (n + 1) (upRel rfl) ≫ F_cone_i1 K φ n +
        homotopyCofiber.sndX (F_map K φ) n ≫ F_map_f K (CochainComplex.mappingCone.inr φ) n) ≫
      (F_cone_p1 K φ n ≫ homotopyCofiber.inlX (F_map K φ) (n + 1) n (upRel rfl) +
        F_cone_p2 K φ n ≫ homotopyCofiber.inrX (F_map K φ) n) =
      𝟙 (homotopyCofiber.X (F_map K φ) n) := by
  let p1 : (F_obj K (CochainComplex.mappingCone φ)).X n ⟶ (F_obj K X).X (n + 1) := F_cone_p1 K φ n
  let p2 : (F_obj K (CochainComplex.mappingCone φ)).X n ⟶ (F_obj K Y).X n := F_cone_p2 K φ n
  let i1 : (F_obj K X).X (n + 1) ⟶ (F_obj K (CochainComplex.mappingCone φ)).X n := F_cone_i1 K φ n
  let i2 : (F_obj K Y).X n ⟶ (F_obj K (CochainComplex.mappingCone φ)).X n :=
    F_map_f K (CochainComplex.mappingCone.inr φ) n
  let inl : (F_obj K X).X (n + 1) ⟶ homotopyCofiber.X (F_map K φ) n :=
    homotopyCofiber.inlX (F_map K φ) (n + 1) n (upRel rfl)
  let inr : (F_obj K Y).X n ⟶ homotopyCofiber.X (F_map K φ) n :=
    homotopyCofiber.inrX (F_map K φ) n
  let fst : homotopyCofiber.X (F_map K φ) n ⟶ (F_obj K X).X (n + 1) :=
    homotopyCofiber.fstX (F_map K φ) n (n + 1) (upRel rfl)
  let snd : homotopyCofiber.X (F_map K φ) n ⟶ (F_obj K Y).X n :=
    homotopyCofiber.sndX (F_map K φ) n
  have hp1_i1 : i1 ≫ p1 = 𝟙 _ := F_cone_p1_i1 K φ n
  have hinr_p1 : i2 ≫ p1 = 0 := F_cone_inr_p1 K φ n
  have hi1_p2 : i1 ≫ p2 = 0 := F_cone_i1_p2 K φ n
  have hinr_p2 : i2 ≫ p2 = 𝟙 _ := F_cone_inr_p2 K φ n
  have hL : (p1 ≫ inl + p2 ≫ inr) ≫ homotopyCofiber.fstX (F_map K φ) n (n + 1) (upRel rfl) = p1 := by
    dsimp only [inl, inr]
    rw [Preadditive.add_comp, Category.assoc, Category.assoc,
      homotopyCofiber.inlX_fstX, homotopyCofiber.inrX_fstX,
      Category.comp_id, Limits.comp_zero, add_zero]
  have hR : (p1 ≫ inl + p2 ≫ inr) ≫ homotopyCofiber.sndX (F_map K φ) n = p2 := by
    dsimp only [inl, inr]
    rw [Preadditive.add_comp, Category.assoc, Category.assoc,
      homotopyCofiber.inlX_sndX, homotopyCofiber.inrX_sndX,
      Limits.comp_zero, Category.comp_id, zero_add]
  have h1 : ((fst ≫ i1 + snd ≫ i2) ≫ (p1 ≫ inl + p2 ≫ inr)) ≫
        homotopyCofiber.fstX (F_map K φ) n (n + 1) (upRel rfl) =
      𝟙 (homotopyCofiber.X (F_map K φ) n) ≫
        homotopyCofiber.fstX (F_map K φ) n (n + 1) (upRel rfl) := by
    rw [Category.assoc, hL, Preadditive.add_comp, Category.assoc, Category.assoc,
      hp1_i1, hinr_p1, Category.comp_id, Limits.comp_zero, add_zero, Category.id_comp]
  have h2 : ((fst ≫ i1 + snd ≫ i2) ≫ (p1 ≫ inl + p2 ≫ inr)) ≫
        homotopyCofiber.sndX (F_map K φ) n =
      𝟙 (homotopyCofiber.X (F_map K φ) n) ≫
        homotopyCofiber.sndX (F_map K φ) n := by
    rw [Category.assoc, hR, Preadditive.add_comp, Category.assoc, Category.assoc,
      hi1_p2, hinr_p2, Limits.comp_zero, Category.comp_id, zero_add, Category.id_comp]
  exact homotopyCofiber.ext_to_X (F_map K φ) n (n + 1) (upRel rfl) h1 h2

private lemma F_coneIso_comm {X Y : CochainComplex (ModuleCat.{0} (A1 K)) ℤ}
    (φ : X ⟶ Y) (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j) :
    ((F_cone_p1 K φ i : (F_obj K (CochainComplex.mappingCone φ)).X i ⟶ (F_obj K X).X (i + 1)) ≫
          homotopyCofiber.inlX (F_map K φ) (i + 1) i (upRel rfl) +
        (F_cone_p2 K φ i : (F_obj K (CochainComplex.mappingCone φ)).X i ⟶ (F_obj K Y).X i) ≫
          homotopyCofiber.inrX (F_map K φ) i) ≫
      (CochainComplex.mappingCone (F_map K φ)).d i j =
    (F_obj K (CochainComplex.mappingCone φ)).d i j ≫
      ((F_cone_p1 K φ j : (F_obj K (CochainComplex.mappingCone φ)).X j ⟶ (F_obj K X).X (j + 1)) ≫
          homotopyCofiber.inlX (F_map K φ) (j + 1) j (upRel rfl) +
        (F_cone_p2 K φ j : (F_obj K (CochainComplex.mappingCone φ)).X j ⟶ (F_obj K Y).X j) ≫
          homotopyCofiber.inrX (F_map K φ) j) := by
  change i + 1 = j at hij
  subst hij
  rw [F_obj_d_pos]
  let p1_i : (F_obj K (CochainComplex.mappingCone φ)).X i ⟶ (F_obj K X).X (i + 1) := F_cone_p1 K φ i
  let p2_i : (F_obj K (CochainComplex.mappingCone φ)).X i ⟶ (F_obj K Y).X i := F_cone_p2 K φ i
  let p1_j : (F_obj K (CochainComplex.mappingCone φ)).X (i + 1) ⟶ (F_obj K X).X (i + 1 + 1) :=
    F_cone_p1 K φ (i + 1)
  let p2_j : (F_obj K (CochainComplex.mappingCone φ)).X (i + 1) ⟶ (F_obj K Y).X (i + 1) :=
    F_cone_p2 K φ (i + 1)
  let inl_i := homotopyCofiber.inlX (F_map K φ) (i + 1) i (upRel rfl)
  let inr_i := homotopyCofiber.inrX (F_map K φ) i
  let inl_j := homotopyCofiber.inlX (F_map K φ) (i + 1 + 1) (i + 1) (upRel rfl)
  let inr_j := homotopyCofiber.inrX (F_map K φ) (i + 1)
  let d_cone : (F_obj K (CochainComplex.mappingCone φ)).X i ⟶
      (F_obj K (CochainComplex.mappingCone φ)).X (i + 1) :=
    F_objD_pos K (CochainComplex.mappingCone φ) rfl
  change (p1_i ≫ inl_i + p2_i ≫ inr_i) ≫ homotopyCofiber.d (F_map K φ) i (i + 1) =
    d_cone ≫ (p1_j ≫ inl_j + p2_j ≫ inr_j)
  apply homotopyCofiber.ext_to_X (F_map K φ) (i + 1) (i + 1 + 1) (upRel rfl)
  · rw [Category.assoc, homotopyCofiber.d_fstX (F_map K φ) i (i + 1) (i + 1 + 1) (upRel rfl) (upRel rfl)]
    dsimp only [inl_i, inr_i, inl_j, inr_j]
    simp only [Preadditive.comp_neg, Preadditive.add_comp, Category.assoc,
      homotopyCofiber.inlX_fstX_assoc, homotopyCofiber.inrX_fstX_assoc,
      homotopyCofiber.inlX_fstX, homotopyCofiber.inrX_fstX,
      Limits.zero_comp, Limits.comp_zero, Category.comp_id, add_zero]
    let dX : (F_obj K X).X (i + 1) ⟶ (F_obj K X).X (i + 1 + 1) := F_objD_pos K X rfl
    have h1 : d_cone ≫ p1_j = p1_i ≫ (-dX) := F_cone_d_comm_p1 K φ i
    rw [h1, F_obj_d_pos]
    change -p1_i ≫ dX = p1_i ≫ (-dX)
    rw [Preadditive.comp_neg]
  · rw [Category.assoc, homotopyCofiber.d_sndX (F_map K φ) i (i + 1) (upRel rfl)]
    dsimp only [inl_i, inr_i, inl_j, inr_j]
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
      homotopyCofiber.inlX_fstX_assoc, homotopyCofiber.inrX_fstX_assoc,
      homotopyCofiber.inlX_sndX_assoc, homotopyCofiber.inrX_sndX_assoc,
      homotopyCofiber.inlX_sndX, homotopyCofiber.inrX_sndX,
      Limits.zero_comp, Limits.comp_zero, Category.comp_id, add_zero, zero_add]
    have h2 : d_cone ≫ p2_j = p1_i ≫ F_map_f K φ (i + 1) + p2_i ≫ F_objD_pos K Y rfl :=
      F_cone_d_comm_p2 K φ i
    rw [h2, F_obj_d_pos]
    rfl

private noncomputable def F_coneIso {X Y : CochainComplex (ModuleCat.{0} (A1 K)) ℤ} (φ : X ⟶ Y) :
    F_obj K (CochainComplex.mappingCone φ) ≅ CochainComplex.mappingCone (F_map K φ) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n =>
      { hom := F_cone_p1 K φ n ≫ homotopyCofiber.inlX (F_map K φ) (n + 1) n (upRel rfl) +
          F_cone_p2 K φ n ≫ homotopyCofiber.inrX (F_map K φ) n
        inv := homotopyCofiber.fstX (F_map K φ) n (n + 1) (upRel rfl) ≫ F_cone_i1 K φ n +
          homotopyCofiber.sndX (F_map K φ) n ≫ F_map_f K (CochainComplex.mappingCone.inr φ) n
        hom_inv_id := F_coneIso_hom_inv_id K φ n
        inv_hom_id := F_coneIso_inv_hom_id K φ n })
    (fun i j hij => F_coneIso_comm K φ i j hij)

private noncomputable def F_mapTriangleIso {X Y : CochainComplex (ModuleCat.{0} (A1 K)) ℤ}
    (φ : X ⟶ Y) :
    (F_ch K).mapTriangle.obj (CochainComplex.mappingCone.triangle φ) ≅
      CochainComplex.mappingCone.triangle ((F_ch K).map φ) := by
  refine Triangle.isoMk _ _ (Iso.refl ((F_ch K).obj X)) (Iso.refl ((F_ch K).obj Y)) (F_coneIso K φ) ?_ ?_ ?_
  · change (F_ch K).map φ ≫ 𝟙 ((F_ch K).obj Y) = 𝟙 ((F_ch K).obj X) ≫ (F_ch K).map φ
    rw [Category.comp_id, Category.id_comp]
  · refine HomologicalComplex.hom_ext _ _ fun n => ?_
    let p1 : (F_obj K (CochainComplex.mappingCone φ)).X n ⟶ (F_obj K X).X (n + 1) := F_cone_p1 K φ n
    let p2 : (F_obj K (CochainComplex.mappingCone φ)).X n ⟶ (F_obj K Y).X n := F_cone_p2 K φ n
    let i2 : (F_obj K Y).X n ⟶ (F_obj K (CochainComplex.mappingCone φ)).X n :=
      F_map_f K (CochainComplex.mappingCone.inr φ) n
    change i2 ≫ (p1 ≫ homotopyCofiber.inlX (F_map K φ) (n + 1) n (upRel rfl) +
        p2 ≫ homotopyCofiber.inrX (F_map K φ) n) =
      𝟙 ((F_obj K Y).X n) ≫ homotopyCofiber.inrX (F_map K φ) n
    have hp1 : i2 ≫ p1 = 0 := F_cone_inr_p1 K φ n
    have hp2 : i2 ≫ p2 = 𝟙 _ := F_cone_inr_p2 K φ n
    rw [Category.id_comp, Preadditive.comp_add, ← Category.assoc, hp1,
      Limits.zero_comp, zero_add, ← Category.assoc, hp2, Category.id_comp]
  · refine HomologicalComplex.hom_ext _ _ fun n => ?_
    let p1 : (F_obj K (CochainComplex.mappingCone φ)).X n ⟶ (F_obj K X).X (n + 1) := F_cone_p1 K φ n
    let p2 : (F_obj K (CochainComplex.mappingCone φ)).X n ⟶ (F_obj K Y).X n := F_cone_p2 K φ n
    let cs : (F_obj K (X⟦(1 : ℤ)⟧)).X n ⟶ (F_obj K X).X (n + 1) := F_ch_commShift_hom_f K X 1 n
    have hR : (p1 ≫ homotopyCofiber.inlX (F_map K φ) (n + 1) n (upRel rfl) +
          p2 ≫ homotopyCofiber.inrX (F_map K φ) n) ≫
        ((CochainComplex.mappingCone.triangle (F_map K φ)).mor₃.f n :
          homotopyCofiber.X (F_map K φ) n ⟶ (F_obj K X).X (n + 1)) = -p1 := by
      have hm : ((CochainComplex.mappingCone.triangle (F_map K φ)).mor₃.f n :
            homotopyCofiber.X (F_map K φ) n ⟶ (F_obj K X).X (n + 1)) =
          -homotopyCofiber.fstX (F_map K φ) n (n + 1) (upRel rfl) := by
        apply homotopyCofiber.ext_from_X (F_map K φ) (n + 1) n (upRel rfl)
        · erw [CochainComplex.mappingCone.inl_v_triangle_mor₃_f (F_map K φ) (n + 1) n (by omega)]
        · erw [Preadditive.comp_neg, homotopyCofiber.inrX_fstX]
      rw [hm]
      change (p1 ≫ homotopyCofiber.inlX (F_map K φ) (n + 1) n (upRel rfl) +
          p2 ≫ homotopyCofiber.inrX (F_map K φ) n) ≫
        (-homotopyCofiber.fstX (F_map K φ) n (n + 1) (upRel rfl)) = -p1
      rw [Preadditive.comp_neg, Preadditive.add_comp, Category.assoc, Category.assoc,
        homotopyCofiber.inlX_fstX, homotopyCofiber.inrX_fstX,
        Category.comp_id, Limits.comp_zero, add_zero]
    change (F_map_f K (CochainComplex.mappingCone.triangle φ).mor₃ n ≫ cs) ≫
        𝟙 ((F_obj K X).X (n + 1)) =
      (p1 ≫ homotopyCofiber.inlX (F_map K φ) (n + 1) n (upRel rfl) +
        p2 ≫ homotopyCofiber.inrX (F_map K φ) n) ≫
      ((CochainComplex.mappingCone.triangle (F_map K φ)).mor₃.f n :
        homotopyCofiber.X (F_map K φ) n ⟶ (F_obj K X).X (n + 1))
    rw [Category.comp_id, hR]
    have hdecomp (k : ℤ) :
        ((CochainComplex.mappingCone.triangle φ).mor₃.f k :
            homotopyCofiber.X φ k ⟶ X.X (k + 1)) =
          -homotopyCofiber.fstX φ k (k + 1) (upRel rfl) := by
      apply homotopyCofiber.ext_from_X φ (k + 1) k (upRel rfl)
      · erw [CochainComplex.mappingCone.inl_v_triangle_mor₃_f φ (k + 1) k (by omega)]
      · erw [Preadditive.comp_neg, homotopyCofiber.inrX_fstX]
    refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
    change F_objX K (CochainComplex.mappingCone φ) n at m
    rcases m with ⟨x₀, x₁, ⟨u₀, u₁, u₂⟩⟩
    refine TriRep.ext ?_ ?_ ?_
    · change p1Map K ⟨0⟩ ((CochainComplex.mappingCone.triangle φ).mor₃.f n :
          homotopyCofiber.X φ n ⟶ X.X (n + 1)) x₀ =
        -(p1Map K ⟨0⟩ (homotopyCofiber.fstX φ n (n + 1) (upRel rfl)) x₀)
      erw [hdecomp n, p1Map_neg, LinearMap.neg_apply]; rfl
    · change p1Map K ⟨1⟩ ((CochainComplex.mappingCone.triangle φ).mor₃.f n :
          homotopyCofiber.X φ n ⟶ X.X (n + 1)) x₁ =
        -(p1Map K ⟨1⟩ (homotopyCofiber.fstX φ n (n + 1) (upRel rfl)) x₁)
      erw [hdecomp n, p1Map_neg, LinearMap.neg_apply]; rfl
    · refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change p1Map K ⟨0⟩ ((CochainComplex.mappingCone.triangle φ).mor₃.f n :
            homotopyCofiber.X φ n ⟶ X.X (n + 1)) u₀ =
          -(p1Map K ⟨0⟩ (homotopyCofiber.fstX φ n (n + 1) (upRel rfl)) u₀)
        erw [hdecomp n, p1Map_neg, LinearMap.neg_apply]; rfl
      · change p1Map K ⟨1⟩ ((CochainComplex.mappingCone.triangle φ).mor₃.f n :
            homotopyCofiber.X φ n ⟶ X.X (n + 1)) u₁ =
          -(p1Map K ⟨1⟩ (homotopyCofiber.fstX φ n (n + 1) (upRel rfl)) u₁)
        erw [hdecomp n, p1Map_neg, LinearMap.neg_apply]; rfl
      · change (piece1 K ⟨2⟩).obj (homotopyCofiber.X φ (n - 1)) at u₂
        change (1 : ℤ).negOnePow • p1Map K ⟨2⟩ (shiftCast X (by omega : n - 1 + 1 = n + 1 - 1))
            (p1Map K ⟨2⟩ ((CochainComplex.mappingCone.triangle φ).mor₃.f (n - 1) :
              homotopyCofiber.X φ (n - 1) ⟶ X.X (n - 1 + 1)) u₂) =
          -(-p1Map K ⟨2⟩ (homotopyCofiber.fstX φ (n - 1) n (upRel (by omega)) ≫
            shiftCast X (by omega : n = (n + 1) - 1)) u₂)
        have hfst_aux : ∀ (k : ℤ) (hk : n - 1 + 1 = k),
            homotopyCofiber.fstX φ (n - 1) (n - 1 + 1) (upRel rfl) ≫ shiftCast X hk =
              homotopyCofiber.fstX φ (n - 1) k (upRel hk) := by
          rintro k rfl; rw [shiftCast_rfl, Category.comp_id]
        rw [hdecomp (n - 1)]
        change (1 : ℤ).negOnePow • p1Map K ⟨2⟩ (shiftCast X (by omega : n - 1 + 1 = n + 1 - 1))
            (p1Map K ⟨2⟩ (-homotopyCofiber.fstX φ (n - 1) (n - 1 + 1) (upRel rfl)) u₂) =
          -(-p1Map K ⟨2⟩ (homotopyCofiber.fstX φ (n - 1) n (upRel (by omega)) ≫
            shiftCast X (by omega : n = (n + 1) - 1)) u₂)
        rw [p1Map_neg, LinearMap.neg_apply, map_neg,
          show (1 : ℤ).negOnePow = -1 from rfl, Units.neg_smul, one_smul, neg_neg, neg_neg,
          p1Map_comp_apply,
          ← shiftCast_comp (M := X) (by omega : n - 1 + 1 = n) (by omega : n = (n + 1) - 1),
          ← Category.assoc, hfst_aux n (by omega)]

private noncomputable def F_mapTrianglehIso {X Y : CochainComplex (ModuleCat.{0} (A1 K)) ℤ}
    (φ : X ⟶ Y) :
    (F_h K).mapTriangle.obj (CochainComplex.mappingCone.triangleh φ) ≅
      CochainComplex.mappingCone.triangleh ((F_ch K).map φ) :=
  letI := F_h_factors_commShift K
  (Functor.mapTriangleCompIso _ _).symm.app _ ≪≫
    (Functor.mapTriangleIso (F_h_factors K)).app _ ≪≫
    (Functor.mapTriangleCompIso _ _).app _ ≪≫
    (HomotopyCategory.quotient (ModuleCat.{0} (A2 K)) (ComplexShape.up ℤ)).mapTriangle.mapIso
      (F_mapTriangleIso K φ)

private instance F_h_isTriangulated : (F_h K).IsTriangulated where
  map_distinguished := by
    rintro T ⟨X, Y, f, ⟨e⟩⟩
    exact ⟨_, _, _, ⟨(F_h K).mapTriangle.mapIso e ≪≫ F_mapTrianglehIso K f⟩⟩

private lemma quasiIso_of_shortExact_hom_aux {R : Type} [Ring R]
    [HasDerivedCategory (ModuleCat.{0} R)]
    {S₁ S₂ : ShortComplex (CochainComplex (ModuleCat.{0} R) ℤ)}
    (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂)
    (hτ₁ : QuasiIso φ.τ₁) (hτ₃ : QuasiIso φ.τ₃) :
    QuasiIso φ.τ₂ := by
  let Tφ : DerivedCategory.triangleOfSES h₁ ⟶ DerivedCategory.triangleOfSES h₂ :=
    { hom₁ := DerivedCategory.Q.map φ.τ₁
      hom₂ := DerivedCategory.Q.map φ.τ₂
      hom₃ := DerivedCategory.Q.map φ.τ₃
      comm₁ := by
        change DerivedCategory.Q.map S₁.f ≫ DerivedCategory.Q.map φ.τ₂ =
          DerivedCategory.Q.map φ.τ₁ ≫ DerivedCategory.Q.map S₂.f
        simp only [← Functor.map_comp, φ.comm₁₂]
      comm₂ := by
        change DerivedCategory.Q.map S₁.g ≫ DerivedCategory.Q.map φ.τ₃ =
          DerivedCategory.Q.map φ.τ₂ ≫ DerivedCategory.Q.map S₂.g
        simp only [← Functor.map_comp, φ.comm₂₃]
      comm₃ := DerivedCategory.triangleOfSESδ_naturality h₁ h₂ φ }
  have h1iso : IsIso Tφ.hom₁ :=
    Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso _ _) φ.τ₁ hτ₁
  have h3iso : IsIso Tφ.hom₃ :=
    Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso _ _) φ.τ₃ hτ₃
  have h2iso : IsIso (DerivedCategory.Q.map φ.τ₂) :=
    Pretriangulated.isIso₂_of_isIso₁₃ Tφ
      (DerivedCategory.triangleOfSES_distinguished h₁)
      (DerivedCategory.triangleOfSES_distinguished h₂)
      h1iso h3iso
  exact (HomologicalComplexUpToQuasiIso.isIso_Q_map_iff_mem_quasiIso φ.τ₂).mp h2iso

private lemma quasiIso_of_shortExact_hom {R : Type} [Ring R]
    {S₁ S₂ : ShortComplex (CochainComplex (ModuleCat.{0} R) ℤ)}
    (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂)
    (hτ₁ : QuasiIso φ.τ₁) (hτ₃ : QuasiIso φ.τ₃) :
    QuasiIso φ.τ₂ :=
  @quasiIso_of_shortExact_hom_aux R _ (_root_.HasDerivedCategory.standard (ModuleCat.{0} R))
    S₁ S₂ h₁ h₂ φ hτ₁ hτ₃

private lemma quasiIso_shift_aux {R : Type} [Ring R]
    [HasDerivedCategory (ModuleCat.{0} R)]
    {X₁ X₂ : CochainComplex (ModuleCat.{0} R) ℤ} (f : X₁ ⟶ X₂) (hf : QuasiIso f) (n : ℤ) :
    QuasiIso (f⟦n⟧') := by
  rw [← HomologicalComplex.mem_quasiIso_iff,
    ← HomologicalComplexUpToQuasiIso.isIso_Q_map_iff_mem_quasiIso]
  have hq : IsIso (DerivedCategory.Q.map f) :=
    Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso _ _) f hf
  let e : DerivedCategory.Q.obj (X₁⟦n⟧) ≅ DerivedCategory.Q.obj (X₂⟦n⟧) :=
    ((DerivedCategory.Q (C := ModuleCat.{0} R)).commShiftIso n).app X₁ ≪≫
      ((CategoryTheory.shiftFunctor _ n).mapIso (asIso (DerivedCategory.Q.map f))) ≪≫
      ((DerivedCategory.Q (C := ModuleCat.{0} R)).commShiftIso n).symm.app X₂
  have heq : DerivedCategory.Q.map (f⟦n⟧') = e.hom := by
    dsimp [e]
    rw [← cancel_mono (((DerivedCategory.Q (C := ModuleCat.{0} R)).commShiftIso n).hom.app X₂)]
    simp only [Category.assoc, Iso.inv_hom_id_app]
    erw [Category.comp_id]
    exact Functor.commShiftIso_hom_naturality (DerivedCategory.Q (C := ModuleCat.{0} R)) f n
  change IsIso (DerivedCategory.Q.map (f⟦n⟧'))
  rw [heq]
  exact e.isIso_hom

private lemma quasiIso_shift {R : Type} [Ring R]
    {X₁ X₂ : CochainComplex (ModuleCat.{0} R) ℤ} (f : X₁ ⟶ X₂) (hf : QuasiIso f) (n : ℤ) :
    QuasiIso (f⟦n⟧') :=
  @quasiIso_shift_aux R _ (_root_.HasDerivedCategory.standard (ModuleCat.{0} R)) X₁ X₂ f hf n

private lemma shortExact_of_degreewise_moduleCat {R : Type} [Ring R]
    (S : ShortComplex (CochainComplex (ModuleCat.{0} R) ℤ))
    (hmono : ∀ n x, (S.f.f n).hom x = 0 → x = 0)
    (hepi : ∀ n y, ∃ x, (S.g.f n).hom x = y)
    (hexact : ∀ n x, (S.g.f n).hom x = 0 → ∃ y, (S.f.f n).hom y = x) :
    S.ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact S fun n => ?_
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    exact fun x hx => hexact n x hx
  · rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
    exact hmono n
  · rw [ModuleCat.epi_iff_surjective]
    exact hepi n

private instance piece1_additive (v : Q1V) : (piece1 K v).Additive where
  map_add {_ _} _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => Subtype.ext rfl)

private instance piece2_additive (v : Q2V) : (piece2 K v).Additive where
  map_add {_ _} _ _ := ModuleCat.hom_ext (LinearMap.ext fun _ => Subtype.ext rfl)

private lemma piece1_preserves_quasiIso (v : Q1V)
    {X Y : CochainComplex (ModuleCat.{0} (A1 K)) ℤ} (f : X ⟶ Y) [hf : QuasiIso f] :
    QuasiIso (((piece1 K v).mapHomologicalComplex _).map f) := by
  have hU : QuasiIso (((U1 K).mapHomologicalComplex _).map f) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology f (U1 K)
  let r : RetractArrow (((piece1 K v).mapHomologicalComplex _).map f)
      (((U1 K).mapHomologicalComplex _).map f) :=
    { i := Arrow.homMk
        (((incl1 K v).mapHomologicalComplex _).app X)
        (((incl1 K v).mapHomologicalComplex _).app Y)
        (((incl1 K v).mapHomologicalComplex _).naturality f).symm
      r := Arrow.homMk
        (((proj1 K v).mapHomologicalComplex _).app X)
        (((proj1 K v).mapHomologicalComplex _).app Y)
        (((proj1 K v).mapHomologicalComplex _).naturality f).symm
      retract := by
        refine CommaMorphism.ext ?_ ?_
        · refine HomologicalComplex.hom_ext _ _ fun n => ?_
          dsimp only [Arrow.comp_left, Arrow.homMk_left, Arrow.id_left, HomologicalComplex.comp_f,
            HomologicalComplex.id_f, NatTrans.mapHomologicalComplex_app_f]
          change (incl1 K v).app (X.X n) ≫ (proj1 K v).app (X.X n) = 𝟙 _
          rw [← NatTrans.comp_app, incl1_proj1 K v]; rfl
        · refine HomologicalComplex.hom_ext _ _ fun n => ?_
          dsimp only [Arrow.comp_right, Arrow.homMk_right, Arrow.id_right, HomologicalComplex.comp_f,
            HomologicalComplex.id_f, NatTrans.mapHomologicalComplex_app_f]
          change (incl1 K v).app (Y.X n) ≫ (proj1 K v).app (Y.X n) = 𝟙 _
          rw [← NatTrans.comp_app, incl1_proj1 K v]; rfl }
  exact _root_.quasiIso_of_retractArrow r

private lemma piece2_preserves_quasiIso (v : Q2V)
    {Y₁ Y₂ : CochainComplex (ModuleCat.{0} (A2 K)) ℤ} (g : Y₁ ⟶ Y₂) [hg : QuasiIso g] :
    QuasiIso (((piece2 K v).mapHomologicalComplex _).map g) := by
  have hU : QuasiIso (((U2 K).mapHomologicalComplex _).map g) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology g (U2 K)
  let r : RetractArrow (((piece2 K v).mapHomologicalComplex _).map g)
      (((U2 K).mapHomologicalComplex _).map g) :=
    { i := Arrow.homMk
        (((incl2 K v).mapHomologicalComplex _).app Y₁)
        (((incl2 K v).mapHomologicalComplex _).app Y₂)
        (((incl2 K v).mapHomologicalComplex _).naturality g).symm
      r := Arrow.homMk
        (((proj2 K v).mapHomologicalComplex _).app Y₁)
        (((proj2 K v).mapHomologicalComplex _).app Y₂)
        (((proj2 K v).mapHomologicalComplex _).naturality g).symm
      retract := by
        refine CommaMorphism.ext ?_ ?_
        · refine HomologicalComplex.hom_ext _ _ fun n => ?_
          dsimp only [Arrow.comp_left, Arrow.homMk_left, Arrow.id_left, HomologicalComplex.comp_f,
            HomologicalComplex.id_f, NatTrans.mapHomologicalComplex_app_f]
          change (incl2 K v).app (Y₁.X n) ≫ (proj2 K v).app (Y₁.X n) = 𝟙 _
          rw [← NatTrans.comp_app, incl2_proj2 K v]; rfl
        · refine HomologicalComplex.hom_ext _ _ fun n => ?_
          dsimp only [Arrow.comp_right, Arrow.homMk_right, Arrow.id_right, HomologicalComplex.comp_f,
            HomologicalComplex.id_f, NatTrans.mapHomologicalComplex_app_f]
          change (incl2 K v).app (Y₂.X n) ≫ (proj2 K v).app (Y₂.X n) = 𝟙 _
          rw [← NatTrans.comp_app, incl2_proj2 K v]; rfl }
  exact _root_.quasiIso_of_retractArrow r

private noncomputable def prodComplex (A B : CochainComplex (ModuleCat.{0} K) ℤ) :
    CochainComplex (ModuleCat.{0} K) ℤ where
  X n := ModuleCat.of K (A.X n × B.X n)
  d i j := ModuleCat.ofHom
    { toFun := fun p => ((A.d i j).hom p.1, (B.d i j).hom p.2)
      map_add' := fun a b => Prod.ext (map_add _ _ _) (map_add _ _ _)
      map_smul' := fun r p => Prod.ext (map_smul _ _ _) (map_smul _ _ _) }
  shape i j hij := ModuleCat.hom_ext (LinearMap.ext fun p => by
    change ((A.d i j).hom p.1, (B.d i j).hom p.2) = 0
    rw [A.shape i j hij, B.shape i j hij]; rfl)
  d_comp_d' i j k hij hjk := ModuleCat.hom_ext (LinearMap.ext fun p => by
    change ((A.d j k).hom ((A.d i j).hom p.1), (B.d j k).hom ((B.d i j).hom p.2)) = 0
    have hA : (A.d i j ≫ A.d j k).hom p.1 = 0 := by rw [A.d_comp_d]; rfl
    have hB : (B.d i j ≫ B.d j k).hom p.2 = 0 := by rw [B.d_comp_d]; rfl
    exact Prod.ext hA hB)

private noncomputable def prodComplexMap {A₁ A₂ B₁ B₂ : CochainComplex (ModuleCat.{0} K) ℤ}
    (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂) : prodComplex K A₁ B₁ ⟶ prodComplex K A₂ B₂ where
  f n := ModuleCat.ofHom
    { toFun := fun p => ((f.f n).hom p.1, (g.f n).hom p.2)
      map_add' := fun a b => Prod.ext (map_add _ _ _) (map_add _ _ _)
      map_smul' := fun r p => Prod.ext (map_smul _ _ _) (map_smul _ _ _) }
  comm' i j hij := ModuleCat.hom_ext (LinearMap.ext fun p => by
    have hf : (f.f i ≫ A₂.d i j).hom p.1 = (A₁.d i j ≫ f.f j).hom p.1 := by rw [f.comm]
    have hg : (g.f i ≫ B₂.d i j).hom p.2 = (B₁.d i j ≫ g.f j).hom p.2 := by rw [g.comm]
    exact Prod.ext hf hg)

private lemma quasiIso_prodComplexMap {A₁ A₂ B₁ B₂ : CochainComplex (ModuleCat.{0} K) ℤ}
    (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂) (hf : QuasiIso f) (hg : QuasiIso g) :
    QuasiIso (prodComplexMap K f g) := by
  let inl (A B : CochainComplex (ModuleCat.{0} K) ℤ) : A ⟶ prodComplex K A B :=
    { f n := ModuleCat.ofHom (LinearMap.inl K (A.X n) (B.X n))
      comm' i j _ := ModuleCat.hom_ext (LinearMap.ext fun x => Prod.ext rfl
        (by change (B.d i j).hom 0 = 0; rw [map_zero])) }
  let snd (A B : CochainComplex (ModuleCat.{0} K) ℤ) : prodComplex K A B ⟶ B :=
    { f n := ModuleCat.ofHom (LinearMap.snd K (A.X n) (B.X n))
      comm' _ _ _ := rfl }
  let mkS (A B : CochainComplex (ModuleCat.{0} K) ℤ) :
      ShortComplex (CochainComplex (ModuleCat.{0} K) ℤ) :=
    ShortComplex.mk (inl A B) (snd A B) rfl
  have hS : ∀ A B, (mkS A B).ShortExact := fun A B =>
    shortExact_of_degreewise_moduleCat (mkS A B)
      (fun _ x hx => (Prod.ext_iff.mp hx).1)
      (fun _ y => ⟨(0, y), rfl⟩)
      (fun _ p hp => ⟨p.1, Prod.ext rfl hp.symm⟩)
  let φ : mkS A₁ B₁ ⟶ mkS A₂ B₂ :=
    { τ₁ := f
      τ₂ := prodComplexMap K f g
      τ₃ := g
      comm₁₂ := HomologicalComplex.hom_ext _ _ fun _ =>
        ModuleCat.hom_ext (LinearMap.ext fun _ => Prod.ext rfl (map_zero _).symm)
      comm₂₃ := rfl }
  exact quasiIso_of_shortExact_hom (hS A₁ B₁) (hS A₂ B₂) φ hf hg

private lemma quasiIso_of_pieces2 {Y₁ Y₂ : CochainComplex (ModuleCat.{0} (A2 K)) ℤ}
    (g : Y₁ ⟶ Y₂)
    (h0 : QuasiIso (((piece2 K ⟨0⟩).mapHomologicalComplex _).map g))
    (h1 : QuasiIso (((piece2 K ⟨1⟩).mapHomologicalComplex _).map g))
    (h2 : QuasiIso (((piece2 K ⟨2⟩).mapHomologicalComplex _).map g)) :
    QuasiIso g := by
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology g (U2 K)]
  let P (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) :=
    prodComplex K ((piece2 K ⟨1⟩).mapHomologicalComplex _ |>.obj Y)
      ((piece2 K ⟨2⟩).mapHomologicalComplex _ |>.obj Y)
  let i0 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) :
      ((piece2 K ⟨0⟩).mapHomologicalComplex _).obj Y ⟶ ((U2 K).mapHomologicalComplex _).obj Y :=
    ((incl2 K ⟨0⟩).mapHomologicalComplex _).app Y
  let p12 (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) :
      ((U2 K).mapHomologicalComplex _).obj Y ⟶ P Y :=
    { f n :=
        let fn : (((U2 K).mapHomologicalComplex _).obj Y).X n →ₗ[K] (P Y).X n :=
          { toFun := fun y => (uProj2 K Y ⟨1⟩ n y, uProj2 K Y ⟨2⟩ n y)
            map_add' := fun a b => Prod.ext ((uProj2 K Y ⟨1⟩ n).map_add a b) ((uProj2 K Y ⟨2⟩ n).map_add a b)
            map_smul' := fun r a => Prod.ext ((uProj2 K Y ⟨1⟩ n).map_smul r a) ((uProj2 K Y ⟨2⟩ n).map_smul r a) }
        ConcreteCategory.ofHom (C := ModuleCat.{0} K) fn
      comm' i j _ := ModuleCat.hom_ext (LinearMap.ext fun y => by
        change (p2Map K ⟨1⟩ (Y.d i j) (uProj2 K Y ⟨1⟩ i y),
            p2Map K ⟨2⟩ (Y.d i j) (uProj2 K Y ⟨2⟩ i y)) =
          (uProj2 K Y ⟨1⟩ j ((U2_obj_d K Y i j).hom y),
            uProj2 K Y ⟨2⟩ j ((U2_obj_d K Y i j).hom y))
        exact congrArg₂ Prod.mk (uProj2_d K Y ⟨1⟩ i j y) (uProj2_d K Y ⟨2⟩ i j y)) }
  let mkS (Y : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) :
      ShortComplex (CochainComplex (ModuleCat.{0} K) ℤ) :=
    ShortComplex.mk (i0 Y) (p12 Y) (HomologicalComplex.hom_ext _ _ fun n =>
      ModuleCat.hom_ext (LinearMap.ext fun y => by
        dsimp only [i0, p12, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_obj_X,
          Functor.mapHomologicalComplex_map_f, NatTrans.mapHomologicalComplex_app_f,
          ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, ConcreteCategory.hom_ofHom,
          LinearMap.coe_mk, AddHom.coe_mk]
        have hp : val2U K (Y := Y) ⟨0⟩ n y + val2U K (Y := Y) ⟨1⟩ n 0 + val2U K (Y := Y) ⟨2⟩ n 0 =
            val2U K (Y := Y) ⟨0⟩ n y := by
          have hz1 : val2U K (Y := Y) ⟨1⟩ n 0 = 0 := (val2U K (Y := Y) ⟨1⟩ n).map_zero
          have hz2 : val2U K (Y := Y) ⟨2⟩ n 0 = 0 := (val2U K (Y := Y) ⟨2⟩ n).map_zero
          rw [hz1, hz2, add_zero, add_zero]
        exact Prod.ext
          (by change uProj2 K Y ⟨1⟩ n (val2U K ⟨0⟩ n y) = 0; rw [← hp]; exact uProj2_val2U_sum_1 K Y n y 0 0)
          (by change uProj2 K Y ⟨2⟩ n (val2U K ⟨0⟩ n y) = 0; rw [← hp]; exact uProj2_val2U_sum_2 K Y n y 0 0)))
  have hS : ∀ Y, (mkS Y).ShortExact := fun Y =>
    shortExact_of_degreewise_moduleCat (mkS Y)
      (fun n y hy => by
        dsimp only [mkS, i0, Functor.mapHomologicalComplex_obj_X,
          NatTrans.mapHomologicalComplex_app_f, ModuleCat.hom_ofHom] at hy
        change V2 K Y ⟨0⟩ n at y
        change val2U K (Y := Y) ⟨0⟩ n y = 0 at hy
        have h := uProj2_val2U_sum_0 K Y n y 0 0
        have hz1 : val2U K (Y := Y) ⟨1⟩ n 0 = 0 := (val2U K (Y := Y) ⟨1⟩ n).map_zero
        have hz2 : val2U K (Y := Y) ⟨2⟩ n 0 = 0 := (val2U K (Y := Y) ⟨2⟩ n).map_zero
        rw [hz1, hz2, add_zero, add_zero] at h
        rw [← h, hy, (uProj2 K Y ⟨0⟩ n).map_zero]
        rfl)
      (fun n ⟨y₁, y₂⟩ => by
        change V2 K Y ⟨1⟩ n at y₁
        change V2 K Y ⟨2⟩ n at y₂
        refine ⟨val2U K (Y := Y) ⟨1⟩ n y₁ + val2U K (Y := Y) ⟨2⟩ n y₂, ?_⟩
        dsimp only [mkS, p12, ModuleCat.hom_ofHom, ConcreteCategory.hom_ofHom]
        have h0 : val2U K (Y := Y) ⟨0⟩ n 0 = 0 := (val2U K (Y := Y) ⟨0⟩ n).map_zero
        have hs1 := uProj2_val2U_sum_1 K Y n 0 y₁ y₂
        have hs2 := uProj2_val2U_sum_2 K Y n 0 y₁ y₂
        rw [h0, zero_add] at hs1 hs2
        change (uProj2 K Y ⟨1⟩ n (val2U K (Y := Y) ⟨1⟩ n y₁ + val2U K (Y := Y) ⟨2⟩ n y₂),
          uProj2 K Y ⟨2⟩ n (val2U K (Y := Y) ⟨1⟩ n y₁ + val2U K (Y := Y) ⟨2⟩ n y₂)) = (y₁, y₂)
        exact congrArg₂ Prod.mk hs1 hs2)
      (fun n y hy => by
        dsimp only [mkS, p12, ModuleCat.hom_ofHom, ConcreteCategory.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk] at hy
        have h1' : uProj2 K Y ⟨1⟩ n y = 0 := (Prod.ext_iff.mp hy).1
        have h2' : uProj2 K Y ⟨2⟩ n y = 0 := (Prod.ext_iff.mp hy).2
        refine ⟨uProj2 K Y ⟨0⟩ n y, ?_⟩
        dsimp only [mkS, i0, Functor.mapHomologicalComplex_obj_X,
          NatTrans.mapHomologicalComplex_app_f]
        change val2U K ⟨0⟩ n (uProj2 K Y ⟨0⟩ n y) = y
        have hd := decomp2_val2U K Y n y
        rw [h1', h2', map_zero, map_zero, add_zero, add_zero] at hd
        exact hd)
  let φ : mkS Y₁ ⟶ mkS Y₂ :=
    { τ₁ := ((piece2 K ⟨0⟩).mapHomologicalComplex _).map g
      τ₂ := ((U2 K).mapHomologicalComplex _).map g
      τ₃ := prodComplexMap K (((piece2 K ⟨1⟩).mapHomologicalComplex _).map g)
        (((piece2 K ⟨2⟩).mapHomologicalComplex _).map g)
      comm₁₂ := ((incl2 K ⟨0⟩).mapHomologicalComplex _).naturality g
      comm₂₃ := HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun y => by
        dsimp only [mkS, P, p12, prodComplexMap, HomologicalComplex.comp_f,
          Functor.mapHomologicalComplex_map_f, ModuleCat.hom_comp, LinearMap.comp_apply,
          ModuleCat.hom_ofHom, ConcreteCategory.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk]
        exact Prod.ext (p2Map_proj2 K ⟨1⟩ (g.f n) y).symm (p2Map_proj2 K ⟨2⟩ (g.f n) y).symm) }
  have hτ₃ : QuasiIso φ.τ₃ := quasiIso_prodComplexMap K
    (((piece2 K ⟨1⟩).mapHomologicalComplex _).map g)
    (((piece2 K ⟨2⟩).mapHomologicalComplex _).map g) h1 h2
  exact quasiIso_of_shortExact_hom (hS Y₁) (hS Y₂) φ h0 hτ₃

private lemma quasiIso_of_pieces1 {X₁ X₂ : CochainComplex (ModuleCat.{0} (A1 K)) ℤ}
    (f : X₁ ⟶ X₂)
    (h0 : QuasiIso (((piece1 K ⟨0⟩).mapHomologicalComplex _).map f))
    (h1 : QuasiIso (((piece1 K ⟨1⟩).mapHomologicalComplex _).map f))
    (h2 : QuasiIso (((piece1 K ⟨2⟩).mapHomologicalComplex _).map f)) :
    QuasiIso f := by
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology f (U1 K)]
  let P (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) :=
    prodComplex K ((piece1 K ⟨1⟩).mapHomologicalComplex _ |>.obj X)
      ((piece1 K ⟨2⟩).mapHomologicalComplex _ |>.obj X)
  let i0 (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) :
      ((piece1 K ⟨0⟩).mapHomologicalComplex _).obj X ⟶ ((U1 K).mapHomologicalComplex _).obj X :=
    ((incl1 K ⟨0⟩).mapHomologicalComplex _).app X
  let p12 (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) :
      ((U1 K).mapHomologicalComplex _).obj X ⟶ P X :=
    { f n :=
        let fn : (((U1 K).mapHomologicalComplex _).obj X).X n →ₗ[K] (P X).X n :=
          { toFun := fun x => (uProj1 K X ⟨1⟩ n x, uProj1 K X ⟨2⟩ n x)
            map_add' := fun a b => Prod.ext ((uProj1 K X ⟨1⟩ n).map_add a b) ((uProj1 K X ⟨2⟩ n).map_add a b)
            map_smul' := fun r a => Prod.ext ((uProj1 K X ⟨1⟩ n).map_smul r a) ((uProj1 K X ⟨2⟩ n).map_smul r a) }
        ConcreteCategory.ofHom (C := ModuleCat.{0} K) fn
      comm' i j _ := ModuleCat.hom_ext (LinearMap.ext fun x => by
        change (p1Map K ⟨1⟩ (X.d i j) (uProj1 K X ⟨1⟩ i x),
            p1Map K ⟨2⟩ (X.d i j) (uProj1 K X ⟨2⟩ i x)) =
          (uProj1 K X ⟨1⟩ j ((U1_obj_d K X i j).hom x),
            uProj1 K X ⟨2⟩ j ((U1_obj_d K X i j).hom x))
        exact congrArg₂ Prod.mk (uProj1_d K X ⟨1⟩ i j x) (uProj1_d K X ⟨2⟩ i j x)) }
  let mkS (X : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) :
      ShortComplex (CochainComplex (ModuleCat.{0} K) ℤ) :=
    ShortComplex.mk (i0 X) (p12 X) (HomologicalComplex.hom_ext _ _ fun n =>
      ModuleCat.hom_ext (LinearMap.ext fun x => by
        dsimp only [i0, p12, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_obj_X,
          Functor.mapHomologicalComplex_map_f, NatTrans.mapHomologicalComplex_app_f,
          ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, ConcreteCategory.hom_ofHom,
          LinearMap.coe_mk, AddHom.coe_mk]
        have hp : val1U K (X := X) ⟨0⟩ n x + val1U K (X := X) ⟨1⟩ n 0 + val1U K (X := X) ⟨2⟩ n 0 =
            val1U K (X := X) ⟨0⟩ n x := by
          have hz1 : val1U K (X := X) ⟨1⟩ n 0 = 0 := (val1U K (X := X) ⟨1⟩ n).map_zero
          have hz2 : val1U K (X := X) ⟨2⟩ n 0 = 0 := (val1U K (X := X) ⟨2⟩ n).map_zero
          rw [hz1, hz2, add_zero, add_zero]
        exact Prod.ext
          (by change uProj1 K X ⟨1⟩ n (val1U K ⟨0⟩ n x) = 0; rw [← hp]; exact uProj1_val1U_sum_1 K X n x 0 0)
          (by change uProj1 K X ⟨2⟩ n (val1U K ⟨0⟩ n x) = 0; rw [← hp]; exact uProj1_val1U_sum_2 K X n x 0 0)))
  have hS : ∀ X, (mkS X).ShortExact := fun X =>
    shortExact_of_degreewise_moduleCat (mkS X)
      (fun n x hx => by
        dsimp only [mkS, i0, Functor.mapHomologicalComplex_obj_X,
          NatTrans.mapHomologicalComplex_app_f, ModuleCat.hom_ofHom] at hx
        change V1 K X ⟨0⟩ n at x
        change val1U K (X := X) ⟨0⟩ n x = 0 at hx
        have h := uProj1_val1U_sum_0 K X n x 0 0
        have hz1 : val1U K (X := X) ⟨1⟩ n 0 = 0 := (val1U K (X := X) ⟨1⟩ n).map_zero
        have hz2 : val1U K (X := X) ⟨2⟩ n 0 = 0 := (val1U K (X := X) ⟨2⟩ n).map_zero
        rw [hz1, hz2, add_zero, add_zero] at h
        rw [← h, hx, (uProj1 K X ⟨0⟩ n).map_zero]
        rfl)
      (fun n ⟨x₁, x₂⟩ => by
        change V1 K X ⟨1⟩ n at x₁
        change V1 K X ⟨2⟩ n at x₂
        refine ⟨val1U K (X := X) ⟨1⟩ n x₁ + val1U K (X := X) ⟨2⟩ n x₂, ?_⟩
        dsimp only [mkS, p12, ModuleCat.hom_ofHom, ConcreteCategory.hom_ofHom]
        have h0 : val1U K (X := X) ⟨0⟩ n 0 = 0 := (val1U K (X := X) ⟨0⟩ n).map_zero
        have hs1 := uProj1_val1U_sum_1 K X n 0 x₁ x₂
        have hs2 := uProj1_val1U_sum_2 K X n 0 x₁ x₂
        rw [h0, zero_add] at hs1 hs2
        change (uProj1 K X ⟨1⟩ n (val1U K (X := X) ⟨1⟩ n x₁ + val1U K (X := X) ⟨2⟩ n x₂),
          uProj1 K X ⟨2⟩ n (val1U K (X := X) ⟨1⟩ n x₁ + val1U K (X := X) ⟨2⟩ n x₂)) = (x₁, x₂)
        exact congrArg₂ Prod.mk hs1 hs2)
      (fun n x hx => by
        dsimp only [mkS, p12, ModuleCat.hom_ofHom, ConcreteCategory.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk] at hx
        have h1' : uProj1 K X ⟨1⟩ n x = 0 := (Prod.ext_iff.mp hx).1
        have h2' : uProj1 K X ⟨2⟩ n x = 0 := (Prod.ext_iff.mp hx).2
        refine ⟨uProj1 K X ⟨0⟩ n x, ?_⟩
        dsimp only [mkS, i0, Functor.mapHomologicalComplex_obj_X,
          NatTrans.mapHomologicalComplex_app_f]
        change val1U K ⟨0⟩ n (uProj1 K X ⟨0⟩ n x) = x
        have hd := decomp1_val1U K X n x
        rw [h1', h2', map_zero, map_zero, add_zero, add_zero] at hd
        exact hd)
  let φ : mkS X₁ ⟶ mkS X₂ :=
    { τ₁ := ((piece1 K ⟨0⟩).mapHomologicalComplex _).map f
      τ₂ := ((U1 K).mapHomologicalComplex _).map f
      τ₃ := prodComplexMap K (((piece1 K ⟨1⟩).mapHomologicalComplex _).map f)
        (((piece1 K ⟨2⟩).mapHomologicalComplex _).map f)
      comm₁₂ := ((incl1 K ⟨0⟩).mapHomologicalComplex _).naturality f
      comm₂₃ := HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x => by
        dsimp only [mkS, P, p12, prodComplexMap, HomologicalComplex.comp_f,
          Functor.mapHomologicalComplex_map_f, ModuleCat.hom_comp, LinearMap.comp_apply,
          ModuleCat.hom_ofHom, ConcreteCategory.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk]
        exact Prod.ext (p1Map_proj1 K ⟨1⟩ (f.f n) x).symm (p1Map_proj1 K ⟨2⟩ (f.f n) x).symm) }
  have hτ₃ : QuasiIso φ.τ₃ := quasiIso_prodComplexMap K
    (((piece1 K ⟨1⟩).mapHomologicalComplex _).map f)
    (((piece1 K ⟨2⟩).mapHomologicalComplex _).map f) h1 h2
  exact quasiIso_of_shortExact_hom (hS X₁) (hS X₂) φ h0 hτ₃

private lemma F_ch_preserves_quasiIso {X Y : CochainComplex (ModuleCat.{0} (A1 K)) ℤ}
    (f : X ⟶ Y) [hf : QuasiIso f] :
    QuasiIso ((F_ch K).map f) := by
  refine quasiIso_of_pieces2 K ((F_ch K).map f) ?_ ?_ ?_
  · have hq0 : QuasiIso (((piece1 K ⟨0⟩).mapHomologicalComplex _).map f) :=
      piece1_preserves_quasiIso K ⟨0⟩ f
    let e (Z : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) :
        ((piece1 K ⟨0⟩).mapHomologicalComplex _).obj Z ≅
          ((piece2 K ⟨0⟩).mapHomologicalComplex _).obj (F_obj K Z) :=
      HomologicalComplex.Hom.isoOfComponents
        (fun n =>
          { hom := ModuleCat.ofHom (mkF0 K Z n)
            inv := ModuleCat.ofHom (unF0 K Z n)
            hom_inv_id := rfl
            inv_hom_id := ModuleCat.hom_ext (LinearMap.ext (mkF0_unF0 K Z n)) })
        (fun i j h => by
          change i + 1 = j at h
          refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
          change V1 K Z ⟨0⟩ i at x
          apply_fun (unF0 K Z j) using fun u v huv => by
            rw [← mkF0_unF0 K Z j u, ← mkF0_unF0 K Z j v, huv]
          change unF0 K Z j (p2Map K ⟨0⟩ ((F_obj K Z).d i j) (mkF0 K Z i x)) =
            p1Map K ⟨0⟩ (Z.d i j) x
          rw [unF0_p2Map_F_objD K Z h, unF0_mkF0])
    have hsq : ((piece1 K ⟨0⟩).mapHomologicalComplex _).map f ≫ (e Y).hom =
        (e X).hom ≫ ((piece2 K ⟨0⟩).mapHomologicalComplex _).map (F_map K f) := by
      refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      change V1 K X ⟨0⟩ n at x
      apply_fun (unF0 K Y n) using fun u v huv => by
        rw [← mkF0_unF0 K Y n u, ← mkF0_unF0 K Y n v, huv]
      change unF0 K Y n (mkF0 K Y n (p1Map K ⟨0⟩ (f.f n) x)) =
        unF0 K Y n (p2Map K ⟨0⟩ ((F_map K f).f n) (mkF0 K X n x))
      rw [unF0_mkF0, unF0_p2Map_F_map, unF0_mkF0]
    let arrIso : Arrow.mk (((piece1 K ⟨0⟩).mapHomologicalComplex _).map f) ≅
        Arrow.mk (((piece2 K ⟨0⟩).mapHomologicalComplex _).map (F_map K f)) :=
      Arrow.isoMk (e X) (e Y) hsq.symm
    exact ((HomologicalComplex.quasiIso (ModuleCat.{0} K) _).arrow_mk_iso_iff arrIso).mp hq0
  · have hq1 : QuasiIso (((piece1 K ⟨1⟩).mapHomologicalComplex _).map f) :=
      piece1_preserves_quasiIso K ⟨1⟩ f
    let e (Z : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) :
        ((piece1 K ⟨1⟩).mapHomologicalComplex _).obj Z ≅
          ((piece2 K ⟨1⟩).mapHomologicalComplex _).obj (F_obj K Z) :=
      HomologicalComplex.Hom.isoOfComponents
        (fun n =>
          { hom := ModuleCat.ofHom (mkF1 K Z n)
            inv := ModuleCat.ofHom (unF1 K Z n)
            hom_inv_id := rfl
            inv_hom_id := ModuleCat.hom_ext (LinearMap.ext (mkF1_unF1 K Z n)) })
        (fun i j h => by
          change i + 1 = j at h
          refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
          change V1 K Z ⟨1⟩ i at x
          apply_fun (unF1 K Z j) using fun u v huv => by
            rw [← mkF1_unF1 K Z j u, ← mkF1_unF1 K Z j v, huv]
          change unF1 K Z j (p2Map K ⟨1⟩ ((F_obj K Z).d i j) (mkF1 K Z i x)) =
            p1Map K ⟨1⟩ (Z.d i j) x
          rw [unF1_p2Map_F_objD K Z h, unF1_mkF1])
    have hsq : ((piece1 K ⟨1⟩).mapHomologicalComplex _).map f ≫ (e Y).hom =
        (e X).hom ≫ ((piece2 K ⟨1⟩).mapHomologicalComplex _).map (F_map K f) := by
      refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      change V1 K X ⟨1⟩ n at x
      apply_fun (unF1 K Y n) using fun u v huv => by
        rw [← mkF1_unF1 K Y n u, ← mkF1_unF1 K Y n v, huv]
      change unF1 K Y n (mkF1 K Y n (p1Map K ⟨1⟩ (f.f n) x)) =
        unF1 K Y n (p2Map K ⟨1⟩ ((F_map K f).f n) (mkF1 K X n x))
      rw [unF1_mkF1, unF1_p2Map_F_map, unF1_mkF1]
    let arrIso : Arrow.mk (((piece1 K ⟨1⟩).mapHomologicalComplex _).map f) ≅
        Arrow.mk (((piece2 K ⟨1⟩).mapHomologicalComplex _).map (F_map K f)) :=
      Arrow.isoMk (e X) (e Y) hsq.symm
    exact ((HomologicalComplex.quasiIso (ModuleCat.{0} K) _).arrow_mk_iso_iff arrIso).mp hq1
  · let P01 (Z : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) :=
      prodComplex K ((piece1 K ⟨0⟩).mapHomologicalComplex _ |>.obj Z)
        ((piece1 K ⟨1⟩).mapHomologicalComplex _ |>.obj Z)
    let Sh2 (Z : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) :=
      ((piece1 K ⟨2⟩).mapHomologicalComplex _ |>.obj Z)⟦(-1 : ℤ)⟧
    let i2 (Z : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) :
        Sh2 Z ⟶ ((piece2 K ⟨2⟩).mapHomologicalComplex _).obj (F_obj K Z) :=
      { f n := ModuleCat.ofHom ((mkF2 K Z n).comp ((0 : _ →ₗ[K] _).prod
          ((0 : _ →ₗ[K] _).prod (p1Map K ⟨2⟩ (shiftCast Z (by omega : n + (-1) = n - 1))))))
        comm' i j h := by
          change i + 1 = j at h
          refine ModuleCat.hom_ext (LinearMap.ext fun u₂ => ?_)
          change V1 K Z ⟨2⟩ (i + -1) at u₂
          apply_fun (unF2 K Z j) using fun u v huv => by
            rw [← mkF2_unF2 K Z j u, ← mkF2_unF2 K Z j v, huv]
          change unF2 K Z j (p2Map K ⟨2⟩ ((F_obj K Z).d i j)
              (mkF2 K Z i (0, 0, p1Map K ⟨2⟩ (shiftCast Z (by omega : i + (-1) = i - 1)) u₂))) =
            (0, 0, p1Map K ⟨2⟩ (shiftCast Z (by omega : j + (-1) = j - 1))
              ((-1 : ℤ).negOnePow • p1Map K ⟨2⟩ (Z.d (i + -1) (j + -1)) u₂))
          rw [unF2_p2Map_F_objD K Z h, unF2_mkF2]
          dsimp only [Prod.fst, Prod.snd]
          refine Prod.ext (map_zero _) (Prod.ext (map_zero _) ?_)
          simp only [LinearMap.map_zero, add_zero, zero_sub]
          rw [p1Map_units_smul_arg, show (-1 : ℤ).negOnePow = -1 from rfl,
            Units.neg_smul, one_smul, p1Map_comp_apply, p1Map_comp_apply,
            shiftCast_d Z (by omega : i + (-1) = i - 1) (by omega : j + (-1) = j - 1)] }
    let p01 (Z : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) :
        ((piece2 K ⟨2⟩).mapHomologicalComplex _).obj (F_obj K Z) ⟶ P01 Z :=
      { f n := ModuleCat.ofHom
          ((LinearMap.fst _ _ _).comp (unF2 K Z n) |>.prod
            ((LinearMap.fst _ _ _).comp ((LinearMap.snd _ _ _).comp (unF2 K Z n))))
        comm' i j h := by
          change i + 1 = j at h
          refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
          change V2 K (F_obj K Z) ⟨2⟩ i at m
          change (p1Map K ⟨0⟩ (Z.d i j) (unF2 K Z i m).1,
              p1Map K ⟨1⟩ (Z.d i j) (unF2 K Z i m).2.1) =
            ((unF2 K Z j (p2Map K ⟨2⟩ ((F_obj K Z).d i j) m)).1,
              (unF2 K Z j (p2Map K ⟨2⟩ ((F_obj K Z).d i j) m)).2.1)
          rw [unF2_p2Map_F_objD K Z h] }
    let mkS (Z : CochainComplex (ModuleCat.{0} (A1 K)) ℤ) :
        ShortComplex (CochainComplex (ModuleCat.{0} K) ℤ) :=
      ShortComplex.mk (i2 Z) (p01 Z) (HomologicalComplex.hom_ext _ _ fun n =>
        ModuleCat.hom_ext (LinearMap.ext fun _ => Prod.ext rfl rfl))
    have hS : ∀ Z, (mkS Z).ShortExact := fun Z =>
      shortExact_of_degreewise_moduleCat (mkS Z)
        (fun n u₂ hu₂ => by
          change V1 K Z ⟨2⟩ (n + -1) at u₂
          have h := congrArg (fun t => (unF2 K Z n t).2.2) hu₂
          change (unF2 K Z n (mkF2 K Z n (0, 0,
            p1Map K ⟨2⟩ (shiftCast Z (by omega : n + (-1) = n - 1)) u₂))).2.2 =
            (unF2 K Z n 0).2.2 at h
          rw [unF2_mkF2, map_zero] at h
          change p1Map K ⟨2⟩ (shiftCast Z (by omega : n + (-1) = n - 1)) u₂ = 0 at h
          have h2 := congrArg (p1Map K ⟨2⟩ (shiftCast Z (by omega : n - 1 = n + (-1)))) h
          rw [map_zero, p1Map_comp_apply, shiftCast_comp, shiftCast_rfl, p1Map_id,
            LinearMap.id_apply] at h2
          exact h2)
        (fun n ⟨u₀, u₁⟩ => ⟨mkF2 K Z n (u₀, u₁, 0), rfl⟩)
        (fun n m hm => by
          change V2 K (F_obj K Z) ⟨2⟩ n at m
          refine ⟨p1Map K ⟨2⟩ (shiftCast Z (by omega : n - 1 = n + (-1)))
            (unF2 K Z n m).2.2, ?_⟩
          apply_fun (unF2 K Z n) using fun u v huv => by
            rw [← mkF2_unF2 K Z n u, ← mkF2_unF2 K Z n v, huv]
          change unF2 K Z n (mkF2 K Z n (0, 0,
            p1Map K ⟨2⟩ (shiftCast Z (by omega : n + (-1) = n - 1))
              (p1Map K ⟨2⟩ (shiftCast Z (by omega : n - 1 = n + (-1)))
                (unF2 K Z n m).2.2))) =
            unF2 K Z n m
          rw [unF2_mkF2, p1Map_comp_apply, shiftCast_comp, shiftCast_rfl, p1Map_id, LinearMap.id_apply]
          exact Prod.ext (Prod.ext_iff.mp hm).1.symm
            (Prod.ext (Prod.ext_iff.mp hm).2.symm rfl))
    let φ : mkS X ⟶ mkS Y :=
      { τ₁ := (((piece1 K ⟨2⟩).mapHomologicalComplex _).map f)⟦(-1 : ℤ)⟧'
        τ₂ := ((piece2 K ⟨2⟩).mapHomologicalComplex _).map (F_map K f)
        τ₃ := prodComplexMap K (((piece1 K ⟨0⟩).mapHomologicalComplex _).map f)
          (((piece1 K ⟨1⟩).mapHomologicalComplex _).map f)
        comm₁₂ := HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun u₂ => by
          change V1 K X ⟨2⟩ (n + -1) at u₂
          apply_fun (unF2 K Y n) using fun u v huv => by
            rw [← mkF2_unF2 K Y n u, ← mkF2_unF2 K Y n v, huv]
          change unF2 K Y n (mkF2 K Y n (0, 0,
              p1Map K ⟨2⟩ (shiftCast Y (by omega : n + (-1) = n - 1))
                (p1Map K ⟨2⟩ (f.f (n + -1)) u₂))) =
            unF2 K Y n (p2Map K ⟨2⟩ ((F_map K f).f n) (mkF2 K X n (0, 0,
              p1Map K ⟨2⟩ (shiftCast X (by omega : n + (-1) = n - 1)) u₂)))
          rw [unF2_mkF2, unF2_p2Map_F_map, unF2_mkF2]
          refine Prod.ext (map_zero _).symm (Prod.ext (map_zero _).symm ?_)
          rw [p1Map_comp_apply, p1Map_comp_apply, shiftCast_naturality f])
        comm₂₃ := HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun m => by
          change V2 K (F_obj K X) ⟨2⟩ n at m
          change ((unF2 K Y n (p2Map K ⟨2⟩ ((F_map K f).f n) m)).1,
              (unF2 K Y n (p2Map K ⟨2⟩ ((F_map K f).f n) m)).2.1) =
            (p1Map K ⟨0⟩ (f.f n) (unF2 K X n m).1,
              p1Map K ⟨1⟩ (f.f n) (unF2 K X n m).2.1)
          rw [unF2_p2Map_F_map]) }
    have hq0 : QuasiIso (((piece1 K ⟨0⟩).mapHomologicalComplex _).map f) := piece1_preserves_quasiIso K ⟨0⟩ f
    have hq1 : QuasiIso (((piece1 K ⟨1⟩).mapHomologicalComplex _).map f) := piece1_preserves_quasiIso K ⟨1⟩ f
    have hq2 : QuasiIso (((piece1 K ⟨2⟩).mapHomologicalComplex _).map f) := piece1_preserves_quasiIso K ⟨2⟩ f
    have hτ₁ : QuasiIso φ.τ₁ := quasiIso_shift (((piece1 K ⟨2⟩).mapHomologicalComplex _).map f) hq2 (-1)
    have hτ₃ : QuasiIso φ.τ₃ := quasiIso_prodComplexMap K
      (((piece1 K ⟨0⟩).mapHomologicalComplex _).map f)
      (((piece1 K ⟨1⟩).mapHomologicalComplex _).map f) hq0 hq1
    exact quasiIso_of_shortExact_hom (hS X) (hS Y) φ hτ₁ hτ₃

private lemma G_ch_preserves_quasiIso {Y₁ Y₂ : CochainComplex (ModuleCat.{0} (A2 K)) ℤ}
    (g : Y₁ ⟶ Y₂) [hg : QuasiIso g] :
    QuasiIso ((G_ch K).map g) := by
  refine quasiIso_of_pieces1 K ((G_ch K).map g) ?_ ?_ ?_
  · have hq0 : QuasiIso (((piece2 K ⟨0⟩).mapHomologicalComplex _).map g) :=
      piece2_preserves_quasiIso K ⟨0⟩ g
    let e (Z : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) :
        ((piece2 K ⟨0⟩).mapHomologicalComplex _).obj Z ≅
          ((piece1 K ⟨0⟩).mapHomologicalComplex _).obj (G_obj K Z) :=
      HomologicalComplex.Hom.isoOfComponents
        (fun n =>
          { hom := ModuleCat.ofHom (mkG0 K Z n)
            inv := ModuleCat.ofHom (unG0 K Z n)
            hom_inv_id := rfl
            inv_hom_id := ModuleCat.hom_ext (LinearMap.ext (mkG0_unG0 K Z n)) })
        (fun i j h => by
          change i + 1 = j at h
          refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
          change V2 K Z ⟨0⟩ i at y
          apply_fun (unG0 K Z j) using fun u v huv => by
            rw [← mkG0_unG0 K Z j u, ← mkG0_unG0 K Z j v, huv]
          change unG0 K Z j (p1Map K ⟨0⟩ ((G_obj K Z).d i j) (mkG0 K Z i y)) =
            p2Map K ⟨0⟩ (Z.d i j) y
          rw [unG0_p1Map_G_objD K Z h, unG0_mkG0])
    have hsq : ((piece2 K ⟨0⟩).mapHomologicalComplex _).map g ≫ (e Y₂).hom =
        (e Y₁).hom ≫ ((piece1 K ⟨0⟩).mapHomologicalComplex _).map (G_map K g) := by
      refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
      change V2 K Y₁ ⟨0⟩ n at y
      apply_fun (unG0 K Y₂ n) using fun u v huv => by
        rw [← mkG0_unG0 K Y₂ n u, ← mkG0_unG0 K Y₂ n v, huv]
      change unG0 K Y₂ n (mkG0 K Y₂ n (p2Map K ⟨0⟩ (g.f n) y)) =
        unG0 K Y₂ n (p1Map K ⟨0⟩ ((G_map K g).f n) (mkG0 K Y₁ n y))
      rw [unG0_mkG0, unG0_p1Map_G_map, unG0_mkG0]
    let arrIso : Arrow.mk (((piece2 K ⟨0⟩).mapHomologicalComplex _).map g) ≅
        Arrow.mk (((piece1 K ⟨0⟩).mapHomologicalComplex _).map (G_map K g)) :=
      Arrow.isoMk (e Y₁) (e Y₂) hsq.symm
    exact ((HomologicalComplex.quasiIso (ModuleCat.{0} K) _).arrow_mk_iso_iff arrIso).mp hq0
  · have hq1 : QuasiIso (((piece2 K ⟨1⟩).mapHomologicalComplex _).map g) :=
      piece2_preserves_quasiIso K ⟨1⟩ g
    let inclG1 (Z : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) :
        ((piece2 K ⟨1⟩).mapHomologicalComplex _).obj Z ⟶
          ((piece1 K ⟨1⟩).mapHomologicalComplex _).obj (G_obj K Z) :=
      { f n := ModuleCat.ofHom ((mkG1 K Z n).comp
          (LinearMap.id.prod ((0 : _ →ₗ[K] _).prod (0 : _ →ₗ[K] _))))
        comm' i j h := by
          change i + 1 = j at h
          refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
          change V2 K Z ⟨1⟩ i at y
          apply_fun (unG1 K Z j) using fun u v huv => by
            rw [← mkG1_unG1 K Z j u, ← mkG1_unG1 K Z j v, huv]
          change unG1 K Z j (p1Map K ⟨1⟩ ((G_obj K Z).d i j) (mkG1 K Z i (y, 0, 0))) =
            (p2Map K ⟨1⟩ (Z.d i j) y, 0, 0)
          rw [unG1_p1Map_G_objD K Z h, unG1_mkG1]
          simp }
    let projG1 (Z : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) :
        ((piece1 K ⟨1⟩).mapHomologicalComplex _).obj (G_obj K Z) ⟶
          ((piece2 K ⟨1⟩).mapHomologicalComplex _).obj Z :=
      { f n := ModuleCat.ofHom ((LinearMap.fst _ _ _).comp (unG1 K Z n))
        comm' i j h := by
          change i + 1 = j at h
          refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
          change V1 K (G_obj K Z) ⟨1⟩ i at m
          change p2Map K ⟨1⟩ (Z.d i j) (unG1 K Z i m).1 =
            (unG1 K Z j (p1Map K ⟨1⟩ ((G_obj K Z).d i j) m)).1
          rw [unG1_p1Map_G_objD K Z h] }
    have hqi : ∀ Z, QuasiIso (projG1 Z) := fun Z => by
      let heq : HomotopyEquiv
          (((piece1 K ⟨1⟩).mapHomologicalComplex _).obj (G_obj K Z))
          (((piece2 K ⟨1⟩).mapHomologicalComplex _).obj Z) :=
        { hom := projG1 Z
          inv := inclG1 Z
          homotopyHomInvId := Homotopy.symm
            { hom := fun i j => if h : j + 1 = i then
                ModuleCat.ofHom ((mkG1 K Z j).comp ((0 : _ →ₗ[K] _).prod ((0 : _ →ₗ[K] _).prod
                  ((p2Map K ⟨0⟩ (shiftCast Z (by omega : i = j + 1))).comp
                    ((LinearMap.fst _ _ _).comp ((LinearMap.snd _ _ _).comp (unG1 K Z i))))))) else 0
              zero := fun _ _ hij => dif_neg hij
              comm := fun i => by
                refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
                rw [dNext_eq _ (upRel_succ i), prevD_eq _ (upRel_pred i)]
                dsimp only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
                  ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_id,
                  LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply]
                erw [dif_pos (rfl : i + 1 = i + 1), dif_pos (by omega : (i - 1) + 1 = i)]
                change V1 K (G_obj K Z) ⟨1⟩ i at m
                apply_fun (unG1 K Z i) using fun u v huv => by
                  rw [← mkG1_unG1 K Z i u, ← mkG1_unG1 K Z i v, huv]
                erw [map_add, map_add]
                change unG1 K Z i m =
                  unG1 K Z i (mkG1 K Z i (0, 0, p2Map K ⟨0⟩ (shiftCast Z rfl)
                      (unG1 K Z (i + 1) (p1Map K ⟨1⟩ ((G_obj K Z).d i (i + 1)) m)).2.1)) +
                    unG1 K Z i (p1Map K ⟨1⟩ ((G_obj K Z).d (i - 1) i) (mkG1 K Z (i - 1)
                      (0, 0, p2Map K ⟨0⟩ (shiftCast Z (by omega : i = (i - 1) + 1))
                        (unG1 K Z i m).2.1))) +
                    unG1 K Z i (mkG1 K Z i ((unG1 K Z i m).1, 0, 0))
                rw [unG1_mkG1, unG1_p1Map_G_objD K Z rfl, unG1_p1Map_G_objD K Z (by omega : (i - 1) + 1 = i),
                  unG1_mkG1, unG1_mkG1]
                dsimp only [Prod.fst, Prod.snd]
                refine Prod.ext (by simp) (Prod.ext ?_ ?_)
                · simp [p2Map_comp_apply, shiftCast_comp, shiftCast_rfl, p2Map_id]
                · have hd : p2Map K ⟨0⟩ (Z.d i (i + 1)) (unG1 K Z i m).2.1 =
                      p2Map K ⟨0⟩ (shiftCast Z (by omega : i = (i - 1) + 1) ≫ Z.d (i - 1 + 1) (i + 1))
                        (unG1 K Z i m).2.1 := by
                    rw [← shiftCast_d Z (by omega : i = (i - 1) + 1) rfl, shiftCast_rfl, Category.comp_id]
                  simp only [Prod.snd_add, map_zero, zero_add, shiftCast_rfl, p2Map_id,
                    LinearMap.id_apply, p2Map_comp_apply, shiftCast_comp]
                  rw [hd]
                  abel }
          homotopyInvHomId := Homotopy.ofEq (HomologicalComplex.hom_ext _ _ fun _ => rfl) }
      exact heq.quasiIso_hom
    have hcomm : ((piece1 K ⟨1⟩).mapHomologicalComplex _).map (G_map K g) ≫ projG1 Y₂ =
        projG1 Y₁ ≫ ((piece2 K ⟨1⟩).mapHomologicalComplex _).map g := by
      refine HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
      change V1 K (G_obj K Y₁) ⟨1⟩ n at m
      change (unG1 K Y₂ n (p1Map K ⟨1⟩ ((G_map K g).f n) m)).1 =
        p2Map K ⟨1⟩ (g.f n) (unG1 K Y₁ n m).1
      rw [unG1_p1Map_G_map]
    have h1 : QuasiIso (projG1 Y₁) := hqi Y₁
    have h2 : QuasiIso (projG1 Y₂) := hqi Y₂
    have hcomp : QuasiIso (projG1 Y₁ ≫ ((piece2 K ⟨1⟩).mapHomologicalComplex _).map g) := by
      rw [← HomologicalComplex.mem_quasiIso_iff]
      exact (HomologicalComplex.quasiIso _ _).comp_mem _ _ h1 hq1
    have hcomp' : QuasiIso (((piece1 K ⟨1⟩).mapHomologicalComplex _).map (G_map K g) ≫ projG1 Y₂) := by
      rw [hcomm]; exact hcomp
    exact @_root_.quasiIso_of_comp_right _ _ _ _ _ _ _ _
      (((piece1 K ⟨1⟩).mapHomologicalComplex _).map (G_map K g)) (projG1 Y₂) _ _ _ h2 hcomp'
  · let P01 (Z : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) :=
      prodComplex K ((piece2 K ⟨0⟩).mapHomologicalComplex _ |>.obj Z)
        ((piece2 K ⟨1⟩).mapHomologicalComplex _ |>.obj Z)
    let Sh2 (Z : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) :=
      ((piece2 K ⟨2⟩).mapHomologicalComplex _ |>.obj Z)⟦(1 : ℤ)⟧
    let i01 (Z : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) :
        P01 Z ⟶ ((piece1 K ⟨2⟩).mapHomologicalComplex _).obj (G_obj K Z) :=
      { f n := ModuleCat.ofHom ((mkG2 K Z n).comp
          ((0 : _ →ₗ[K] _).prod LinearMap.id))
        comm' i j h := by
          change i + 1 = j at h
          refine ModuleCat.hom_ext (LinearMap.ext fun ⟨z₀, z₁⟩ => ?_)
          change V2 K Z ⟨0⟩ i at z₀
          change V2 K Z ⟨1⟩ i at z₁
          apply_fun (unG2 K Z j) using fun u v huv => by
            rw [← mkG2_unG2 K Z j u, ← mkG2_unG2 K Z j v, huv]
          change unG2 K Z j (p1Map K ⟨2⟩ ((G_obj K Z).d i j)
              (mkG2 K Z i (0, z₀, z₁))) =
            (0, p2Map K ⟨0⟩ (Z.d i j) z₀, p2Map K ⟨1⟩ (Z.d i j) z₁)
          rw [unG2_p1Map_G_objD K Z h, unG2_mkG2]
          simp }
    let p2 (Z : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) :
        ((piece1 K ⟨2⟩).mapHomologicalComplex _).obj (G_obj K Z) ⟶ Sh2 Z :=
      { f n := ModuleCat.ofHom ((LinearMap.fst _ _ _).comp (unG2 K Z n))
        comm' i j h := by
          change i + 1 = j at h
          refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
          change V1 K (G_obj K Z) ⟨2⟩ i at m
          change (1 : ℤ).negOnePow • p2Map K ⟨2⟩ (Z.d (i + 1) (j + 1)) (unG2 K Z i m).1 =
            (unG2 K Z j (p1Map K ⟨2⟩ ((G_obj K Z).d i j) m)).1
          rw [unG2_p1Map_G_objD K Z h, show (1 : ℤ).negOnePow = -1 from rfl,
            Units.neg_smul, one_smul] }
    let mkS (Z : CochainComplex (ModuleCat.{0} (A2 K)) ℤ) :
        ShortComplex (CochainComplex (ModuleCat.{0} K) ℤ) :=
      ShortComplex.mk (i01 Z) (p2 Z) (HomologicalComplex.hom_ext _ _ fun n =>
        ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
    have hS : ∀ Z, (mkS Z).ShortExact := fun Z =>
      shortExact_of_degreewise_moduleCat (mkS Z)
        (fun n ⟨z₀, z₁⟩ hz => by
          change V2 K Z ⟨0⟩ n at z₀
          change V2 K Z ⟨1⟩ n at z₁
          have h := congrArg (fun t => (unG2 K Z n t).2) hz
          change (unG2 K Z n (mkG2 K Z n (0, z₀, z₁))).2 =
            (unG2 K Z n 0).2 at h
          rw [unG2_mkG2, map_zero] at h
          exact h)
        (fun n y₂ => ⟨mkG2 K Z n (y₂, 0, 0), rfl⟩)
        (fun n m hm => by
          change V1 K (G_obj K Z) ⟨2⟩ n at m
          refine ⟨(unG2 K Z n m).2, ?_⟩
          apply_fun (unG2 K Z n) using fun u v huv => by
            rw [← mkG2_unG2 K Z n u, ← mkG2_unG2 K Z n v, huv]
          change unG2 K Z n (mkG2 K Z n (0, (unG2 K Z n m).2)) = unG2 K Z n m
          rw [unG2_mkG2]
          exact Prod.ext hm.symm rfl)
    let φ : mkS Y₁ ⟶ mkS Y₂ :=
      { τ₁ := prodComplexMap K (((piece2 K ⟨0⟩).mapHomologicalComplex _).map g)
          (((piece2 K ⟨1⟩).mapHomologicalComplex _).map g)
        τ₂ := ((piece1 K ⟨2⟩).mapHomologicalComplex _).map (G_map K g)
        τ₃ := (((piece2 K ⟨2⟩).mapHomologicalComplex _).map g)⟦(1 : ℤ)⟧'
        comm₁₂ := HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun ⟨z₀, z₁⟩ => by
          change V2 K Y₁ ⟨0⟩ n at z₀
          change V2 K Y₁ ⟨1⟩ n at z₁
          apply_fun (unG2 K Y₂ n) using fun u v huv => by
            rw [← mkG2_unG2 K Y₂ n u, ← mkG2_unG2 K Y₂ n v, huv]
          change unG2 K Y₂ n (mkG2 K Y₂ n (0, p2Map K ⟨0⟩ (g.f n) z₀,
              p2Map K ⟨1⟩ (g.f n) z₁)) =
            unG2 K Y₂ n (p1Map K ⟨2⟩ ((G_map K g).f n)
              (mkG2 K Y₁ n (0, z₀, z₁)))
          rw [unG2_mkG2, unG2_p1Map_G_map, unG2_mkG2]
          exact Prod.ext (map_zero _).symm rfl)
        comm₂₃ := HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext fun m => by
          change V1 K (G_obj K Y₁) ⟨2⟩ n at m
          change (unG2 K Y₂ n (p1Map K ⟨2⟩ ((G_map K g).f n) m)).1 =
            p2Map K ⟨2⟩ (g.f (n + 1)) (unG2 K Y₁ n m).1
          rw [unG2_p1Map_G_map]) }
    have hq0 : QuasiIso (((piece2 K ⟨0⟩).mapHomologicalComplex _).map g) := piece2_preserves_quasiIso K ⟨0⟩ g
    have hq1 : QuasiIso (((piece2 K ⟨1⟩).mapHomologicalComplex _).map g) := piece2_preserves_quasiIso K ⟨1⟩ g
    have hq2 : QuasiIso (((piece2 K ⟨2⟩).mapHomologicalComplex _).map g) := piece2_preserves_quasiIso K ⟨2⟩ g
    have hτ₁ : QuasiIso φ.τ₁ := quasiIso_prodComplexMap K
      (((piece2 K ⟨0⟩).mapHomologicalComplex _).map g)
      (((piece2 K ⟨1⟩).mapHomologicalComplex _).map g) hq0 hq1
    have hτ₃ : QuasiIso φ.τ₃ := quasiIso_shift (((piece2 K ⟨2⟩).mapHomologicalComplex _).map g) hq2 1
    exact quasiIso_of_shortExact_hom (hS Y₁) (hS Y₂) φ hτ₁ hτ₃

end TriangulatedAndQuasiIso

section DerivedEquivalence

variable (K : Type) [Field K]

private noncomputable instance instHasDerivedCategoryA1 :
    HasDerivedCategory (ModuleCat.{0} (A1 K)) :=
  HasDerivedCategory.standard _

private noncomputable instance instHasDerivedCategoryA2 :
    HasDerivedCategory (ModuleCat.{0} (A2 K)) :=
  HasDerivedCategory.standard _

private lemma F_h_inverts_quasiIso :
    (HomotopyCategory.quasiIso (ModuleCat.{0} (A1 K)) (ComplexShape.up ℤ)).IsInvertedBy
      (F_h K ⋙ DerivedCategory.Qh) := by
  rintro ⟨X⟩ ⟨Y⟩ φ hφ
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective φ
  have : QuasiIso f := (HomotopyCategory.quotient_map_mem_quasiIso_iff f).mp hφ
  have : QuasiIso ((F_ch K).map f) := F_ch_preserves_quasiIso K f
  have e : HomotopyCategory.quotient (ModuleCat.{0} (A1 K)) (ComplexShape.up ℤ) ⋙
      (F_h K ⋙ DerivedCategory.Qh) ≅ F_ch K ⋙ DerivedCategory.Q :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (F_h_factors K) DerivedCategory.Qh ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (F_ch K) (DerivedCategory.quotientCompQhIso (ModuleCat.{0} (A2 K)))
  have hiso : IsIso (DerivedCategory.Q.map ((F_ch K).map f)) := inferInstance
  exact (NatIso.isIso_map_iff e f).2 hiso

private noncomputable def F_D :
    DerivedCategory (ModuleCat.{0} (A1 K)) ⥤ DerivedCategory (ModuleCat.{0} (A2 K)) :=
  Localization.lift (F_h K ⋙ DerivedCategory.Qh) (F_h_inverts_quasiIso K) DerivedCategory.Qh

private noncomputable def F_D_factorsh :
    DerivedCategory.Qh ⋙ F_D K ≅ F_h K ⋙ DerivedCategory.Qh :=
  Localization.fac (F_h K ⋙ DerivedCategory.Qh) (F_h_inverts_quasiIso K) DerivedCategory.Qh

private noncomputable instance F_D_liftingh :
    Localization.Lifting DerivedCategory.Qh
      (HomotopyCategory.quasiIso (ModuleCat.{0} (A1 K)) (ComplexShape.up ℤ))
      (F_h K ⋙ DerivedCategory.Qh) (F_D K) :=
  ⟨F_D_factorsh K⟩

private noncomputable instance F_D_commShift : (F_D K).CommShift ℤ :=
  Functor.commShiftOfLocalization DerivedCategory.Qh
    (HomotopyCategory.quasiIso (ModuleCat.{0} (A1 K)) (ComplexShape.up ℤ)) ℤ
    (F_h K ⋙ DerivedCategory.Qh) (F_D K)

private instance F_D_factorsh_commShift : NatTrans.CommShift (F_D_factorsh K).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift (Localization.Lifting.iso
      DerivedCategory.Qh
      (HomotopyCategory.quasiIso (ModuleCat.{0} (A1 K)) (ComplexShape.up ℤ))
      (F_h K ⋙ DerivedCategory.Qh) (F_D K)).hom ℤ)

private instance F_D_isTriangulated : (F_D K).IsTriangulated :=
  Functor.isTriangulated_of_precomp_iso (F_D_factorsh K)

private noncomputable def F_D_factorsQ :
    DerivedCategory.Q ⋙ F_D K ≅ F_ch K ⋙ DerivedCategory.Q :=
  Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso (ModuleCat.{0} (A1 K))).symm (F_D K) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (F_D_factorsh K) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (F_h_factors K) DerivedCategory.Qh ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (F_ch K) (DerivedCategory.quotientCompQhIso (ModuleCat.{0} (A2 K)))

private noncomputable instance F_D_liftingQ :
    Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{0} (A1 K)) (ComplexShape.up ℤ))
      (F_ch K ⋙ DerivedCategory.Q) (F_D K) :=
  ⟨F_D_factorsQ K⟩

private lemma G_ch_inverts_quasiIso :
    (HomologicalComplex.quasiIso (ModuleCat.{0} (A2 K)) (ComplexShape.up ℤ)).IsInvertedBy
      (G_ch K ⋙ DerivedCategory.Q) := by
  intro Y₁ Y₂ g hg
  have : QuasiIso g := hg
  have : QuasiIso ((G_ch K).map g) := G_ch_preserves_quasiIso K g
  exact inferInstanceAs (IsIso (DerivedCategory.Q.map ((G_ch K).map g)))

private noncomputable def G_D :
    DerivedCategory (ModuleCat.{0} (A2 K)) ⥤ DerivedCategory (ModuleCat.{0} (A1 K)) :=
  Localization.lift (G_ch K ⋙ DerivedCategory.Q) (G_ch_inverts_quasiIso K) DerivedCategory.Q

private noncomputable def G_D_factorsQ :
    DerivedCategory.Q ⋙ G_D K ≅ G_ch K ⋙ DerivedCategory.Q :=
  Localization.fac (G_ch K ⋙ DerivedCategory.Q) (G_ch_inverts_quasiIso K) DerivedCategory.Q

private noncomputable instance G_D_liftingQ :
    Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{0} (A2 K)) (ComplexShape.up ℤ))
      (G_ch K ⋙ DerivedCategory.Q) (G_D K) :=
  ⟨G_D_factorsQ K⟩

private noncomputable def FG_D_factorsQ :
    DerivedCategory.Q ⋙ (F_D K ⋙ G_D K) ≅ (F_ch K ⋙ G_ch K) ⋙ DerivedCategory.Q :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (F_D_factorsQ K) (G_D K) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (F_ch K) (G_D_factorsQ K) ≪≫
    (Functor.associator _ _ _).symm

private noncomputable instance FG_D_liftingQ :
    Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{0} (A1 K)) (ComplexShape.up ℤ))
      ((F_ch K ⋙ G_ch K) ⋙ DerivedCategory.Q) (F_D K ⋙ G_D K) :=
  ⟨FG_D_factorsQ K⟩

private noncomputable def GF_D_factorsQ :
    DerivedCategory.Q ⋙ (G_D K ⋙ F_D K) ≅ (G_ch K ⋙ F_ch K) ⋙ DerivedCategory.Q :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (G_D_factorsQ K) (F_D K) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (G_ch K) (F_D_factorsQ K) ≪≫
    (Functor.associator _ _ _).symm

private noncomputable instance GF_D_liftingQ :
    Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{0} (A2 K)) (ComplexShape.up ℤ))
      ((G_ch K ⋙ F_ch K) ⋙ DerivedCategory.Q) (G_D K ⋙ F_D K) :=
  ⟨GF_D_factorsQ K⟩

private noncomputable def pNatIsoQ :
    (F_ch K ⋙ G_ch K) ⋙ DerivedCategory.Q ≅ DerivedCategory.Q :=
  NatIso.ofComponents
    (fun X =>
      haveI := pNat_quasiIso K X
      asIso (DerivedCategory.Q.map ((pNat K).app X)))
    (fun f => by
      dsimp only [Functor.comp_obj, Functor.comp_map, asIso_hom]
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg DerivedCategory.Q.map ((pNat K).naturality f))

private noncomputable def unitIso :
    𝟭 (DerivedCategory (ModuleCat.{0} (A1 K))) ≅ F_D K ⋙ G_D K :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{0} (A1 K)) (ComplexShape.up ℤ))
    DerivedCategory.Q ((F_ch K ⋙ G_ch K) ⋙ DerivedCategory.Q)
    (𝟭 _) (F_D K ⋙ G_D K) (pNatIsoQ K).symm

private noncomputable def piNatIsoQ :
    (G_ch K ⋙ F_ch K) ⋙ DerivedCategory.Q ≅ Z_ch K ⋙ DerivedCategory.Q :=
  NatIso.ofComponents
    (fun Y =>
      haveI := piNat_quasiIso K Y
      asIso (DerivedCategory.Q.map ((piNat K).app Y)))
    (fun g => by
      dsimp only [Functor.comp_obj, Functor.comp_map, asIso_hom]
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg DerivedCategory.Q.map ((piNat K).naturality g))

private noncomputable def qBarIsoQ :
    DerivedCategory.Q ≅ Z_ch K ⋙ DerivedCategory.Q :=
  NatIso.ofComponents
    (fun Y =>
      haveI := qBar_quasiIso K Y
      asIso (DerivedCategory.Q.map ((qBar K).app Y)))
    (fun g => by
      dsimp only [Functor.comp_obj, Functor.comp_map, asIso_hom]
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg DerivedCategory.Q.map ((qBar K).naturality g))

private noncomputable def counitIso :
    G_D K ⋙ F_D K ≅ 𝟭 (DerivedCategory (ModuleCat.{0} (A2 K))) :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{0} (A2 K)) (ComplexShape.up ℤ))
    ((G_ch K ⋙ F_ch K) ⋙ DerivedCategory.Q) DerivedCategory.Q
    (G_D K ⋙ F_D K) (𝟭 _) (piNatIsoQ K ≪≫ (qBarIsoQ K).symm)

private noncomputable def derivedEquiv :
    DerivedCategory (ModuleCat.{0} (A1 K)) ≌ DerivedCategory (ModuleCat.{0} (A2 K)) :=
  CategoryTheory.Equivalence.mk (F_D K) (G_D K) (unitIso K) (counitIso K)

theorem solution_main : type_of% @OMA.S_mo_311643.main := by
  intro K _
  refine ⟨Q1V, inferInstance, inferInstance, inferInstance, I1 K,
    Q2V, inferInstance, inferInstance, inferInstance, I2 K,
    q1_isAcyclic, q2_not_isAcyclic, I1_isAdmissible K, I2_isAdmissible K, ?_⟩
  exact ⟨derivedEquiv K, F_D_commShift K, F_D_isTriangulated K⟩

end DerivedEquivalence

end OMA.P_mo_311643

theorem OMA.solution : type_of% @OMA.S_mo_311643.main := OMA.P_mo_311643.solution_main
