import Mathlib

/-!
# All maximal tori of a special orthogonal group

Source: https://mathoverflow.net/questions/489842

Let $K$ be a field of characteristic different from $2$, and let $q$ be a non-degenerate
diagonal quadratic form on $V = K^n$ for $n \ge 5$,
$$q(x_1, \dots, x_n) = a_1 x_1^2 + \dots + a_n x_n^2 \qquad (a_i \neq 0).$$
Question: How can one describe all maximal tori in the special orthogonal group
$G = \mathrm{SO}(V, q) \subset \mathrm{SL}(V)$?

Formalized here is the classical algebraic classification of maximal tori of
$\mathrm{SO}(V, q)$ via commutative étale $K$-algebras with involution $(L, \sigma)$
(where $\sigma$ is a $K$-involution with invertible skew element $\theta$, so
$L = F[\theta]$ with $F = L^{\sigma}$ of dimension $\lfloor n / 2 \rfloor$) and
weighted trace forms $(x, y) \mapsto \mathrm{Tr}_{L/K}(\lambda \sigma(x) y)$:

1. **Even dimension ($n = 2m$):** For any finite-dimensional commutative $K$-algebra
   $L$ with involution $\sigma$, invertible skew element $\theta \in L^\times$,
   $\sigma$-fixed unit $\lambda \in L^\times$, non-degenerate trace form, and isometry
   $e : L \xrightarrow{\sim} V$ with respect to `traceBilin`, the norm-one group
   $T = \{u \in L : u \sigma(u) = 1\}$ embeds as a commutative subgroup of
   $\mathrm{SO}(V, q)$ which is equal to its own centralizer in $\mathrm{O}(V, q)$
   (hence maximal abelian and maximal torus), and its Lie algebra is the
   self-centralizing skew-adjoint subspace $L^{-\sigma}$ of dimension $n / 2$.
2. **Odd dimension ($n = 2m + 1$):** For $(L, \sigma, \theta, \lambda)$ together with
   $c \in K^\times$ and an isometry $e : L \times K \xrightarrow{\sim} V$, the norm-one
   group $T$ acting trivially on the orthogonal line $K$ embeds into $\mathrm{SO}(V, q)$
   and equals its own centralizer in $\mathrm{SO}(V, q)$, its Lie algebra is $L^{-\sigma}$
   of dimension $n / 2$, and every $\mathrm{O}(V, q)$-conjugate of this torus is already
   an $\mathrm{SO}(V, q)$-conjugate (via multiplying by $\mathrm{id}_L \oplus (-1)$ when
   $\det h = -1$).
3. **Converse:** Every commutative $K$-subalgebra $A \subseteq M_n(K)$ that is closed
   under the $q$-adjoint `adjMat a`, has non-degenerate trace form, and admits a cyclic
   vector $v_0 \in V$ uniquely determines a $\sigma$-fixed unit $\lambda \in A$ making
   $X \mapsto X v_0$ an isometry with respect to the weighted trace form, and its
   centralizer in $\mathrm{O}(V, q)$ is precisely the norm-one group
   $\{u \in A : u \cdot \mathrm{adj}_a(u) = 1\}$.
4. **Universal existence:** For every field $K$ with $\operatorname{char} K \neq 2$,
   every $n \ge 5$, and every non-degenerate diagonal form $q = \sum_i a_i x_i^2$, such
   étale involution data $(L, \sigma, \theta, \lambda, e)$ (and $c$ when $n$ is odd)
   explicitly exists.
-/

namespace OMA.S_mo_489842

/-- The symmetric bilinear form associated to the diagonal quadratic form `∑ i, a i * x i ^ 2`. -/
def diagBilin {K : Type*} [CommRing K] {n : ℕ} (a : Fin n → K) (x y : Fin n → K) : K :=
  ∑ i, a i * x i * y i

/-- The diagonal quadratic form `q(x) = ∑ i, a i * x i ^ 2`. -/
def diagQuad {K : Type*} [CommRing K] {n : ℕ} (a : Fin n → K) (x : Fin n → K) : K :=
  ∑ i, a i * x i ^ 2

/-- Membership in the orthogonal group `O(V, q)`. -/
def IsO {K : Type*} [CommRing K] {n : ℕ} (a : Fin n → K) (g : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ x y, diagBilin a (g.mulVec x) (g.mulVec y) = diagBilin a x y

/-- Membership in the special orthogonal group `SO(V, q)`. -/
def IsSO {K : Type*} [CommRing K] {n : ℕ} (a : Fin n → K) (g : Matrix (Fin n) (Fin n) K) : Prop :=
  g.det = 1 ∧ IsO a g

/-- Skew-adjointness with respect to `diagBilin a` (the Lie algebra `so(V, q)`). -/
def IsSkewAdj {K : Type*} [CommRing K] {n : ℕ} (a : Fin n → K)
    (X : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ x y, diagBilin a (X.mulVec x) y + diagBilin a x (X.mulVec y) = 0

/-- The adjoint of a matrix with respect to the non-degenerate diagonal form `a`. -/
def adjMat {K : Type*} [Field K] {n : ℕ} (a : Fin n → K)
    (X : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal (fun i => (a i)⁻¹) * X.transpose * Matrix.diagonal a

/-- The weighted involution trace form `(x, y) ↦ Tr_{L/K}(lam * σ(x) * y)`. -/
noncomputable def traceBilin (K L : Type*) [Field K] [CommRing L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (lam : L) (x y : L) : K :=
  Algebra.trace K L (lam * σ x * y)

/-- The norm-one torus `{u ∈ L | u * σ(u) = 1}`. -/
def NormOne {K L : Type*} [CommRing K] [CommRing L] [Algebra K L] (σ : L ≃ₐ[K] L) : Set L :=
  {u | u * σ u = 1}

/-- The embedding of `L` into `M_n(K)` via left multiplication transported along `e : L ≃ₗ[K] V`. -/
noncomputable def evenEmbed {K L : Type*} [Field K] [CommRing L] [Algebra K L] {n : ℕ}
    (e : L ≃ₗ[K] (Fin n → K)) (x : L) : Matrix (Fin n) (Fin n) K :=
  LinearMap.toMatrix' ((e.toLinearMap.comp (Algebra.lmul K L x)).comp e.symm.toLinearMap)

/-- The embedding of `L × K` into `M_n(K)` acting by left multiplication on `L` and scaling on `K`. -/
noncomputable def oddEmbed {K L : Type*} [Field K] [CommRing L] [Algebra K L] {n : ℕ}
    (e : (L × K) ≃ₗ[K] (Fin n → K)) (x : L) (c : K) : Matrix (Fin n) (Fin n) K :=
  LinearMap.toMatrix'
    ((e.toLinearMap.comp (LinearMap.prodMap (Algebra.lmul K L x) (c • LinearMap.id))).comp
      e.symm.toLinearMap)

/-- The `σ`-fixed subalgebra/submodule `L^σ = ker(σ - id)`. -/
def FixedSub (K L : Type*) [Field K] [CommRing L] [Algebra K L] (σ : L ≃ₐ[K] L) : Submodule K L :=
  LinearMap.ker (σ.toLinearMap - LinearMap.id)

/-- The `σ`-skew submodule `L^{-σ} = ker(σ + id)`. -/
def SkewSub (K L : Type*) [Field K] [CommRing L] [Algebra K L] (σ : L ≃ₐ[K] L) : Submodule K L :=
  LinearMap.ker (σ.toLinearMap + LinearMap.id)

/-- Classification of maximal tori of `SO(V, q)` for every non-degenerate diagonal quadratic form
`q(x) = ∑ a_i x_i^2` over a field `K` of characteristic `≠ 2` with `n ≥ 5`. -/
theorem main :
    ∀ (K : Type) [Field K] (_ : (2 : K) ≠ 0) (n : ℕ) (_ : 5 ≤ n)
      (a : Fin n → K) (_ : ∀ i, a i ≠ 0),
    -- (1) Even dimension: norm-1 torus embedding, det = 1, self-centralizing maximality, Lie algebra
    (∀ (L : Type) [CommRing L] [Algebra K L] [Module.Finite K L]
        (σ : L ≃ₐ[K] L) (_ : ∀ x, σ (σ x) = x)
        (θ : Lˣ) (_ : σ θ.1 = -θ.1)
        (lam : Lˣ) (_ : σ lam.1 = lam.1)
        (_ : ∀ x : L, (∀ y : L, Algebra.trace K L (x * y) = 0) → x = 0)
        (e : L ≃ₗ[K] (Fin n → K))
        (_ : ∀ x y, diagBilin a (e x) (e y) = traceBilin K L σ lam.1 x y),
      (∀ u ∈ NormOne σ, IsSO a (evenEmbed e u)) ∧
      (∀ u v, evenEmbed e u * evenEmbed e v = evenEmbed e (u * v)) ∧
      (∀ g : Matrix (Fin n) (Fin n) K, IsO a g →
        (∀ x : L, g * evenEmbed e x = evenEmbed e x * g) →
        ∃! u, u ∈ NormOne σ ∧ g = evenEmbed e u) ∧
      Module.finrank K (SkewSub K L σ) = n / 2 ∧
      (∀ x ∈ SkewSub K L σ, IsSkewAdj a (evenEmbed e x)) ∧
      (∀ X : Matrix (Fin n) (Fin n) K, IsSkewAdj a X →
        (∀ x : L, X * evenEmbed e x = evenEmbed e x * X) →
        ∃! x, x ∈ SkewSub K L σ ∧ X = evenEmbed e x)) ∧
    -- (2) Odd dimension: norm-1 torus embedding, self-centralizing in SO, Lie algebra, O/SO conjugacy
    (∀ (L : Type) [CommRing L] [Algebra K L] [Module.Finite K L]
        (σ : L ≃ₐ[K] L) (_ : ∀ x, σ (σ x) = x)
        (θ : Lˣ) (_ : σ θ.1 = -θ.1)
        (lam : Lˣ) (_ : σ lam.1 = lam.1)
        (_ : ∀ x : L, (∀ y : L, Algebra.trace K L (x * y) = 0) → x = 0)
        (c : K) (_ : c ≠ 0)
        (e : (L × K) ≃ₗ[K] (Fin n → K))
        (_ : ∀ x y r s, diagBilin a (e (x, r)) (e (y, s)) = traceBilin K L σ lam.1 x y + c * r * s),
      (∀ u ∈ NormOne σ, IsSO a (oddEmbed e u 1)) ∧
      (∀ g : Matrix (Fin n) (Fin n) K, IsSO a g →
        (∀ x : L, g * oddEmbed e x 0 = oddEmbed e x 0 * g) →
        ∃! u, u ∈ NormOne σ ∧ g = oddEmbed e u 1) ∧
      Module.finrank K (SkewSub K L σ) = n / 2 ∧
      (∀ x ∈ SkewSub K L σ, IsSkewAdj a (oddEmbed e x 0)) ∧
      (∀ X : Matrix (Fin n) (Fin n) K, IsSkewAdj a X →
        (∀ x : L, X * oddEmbed e x 0 = oddEmbed e x 0 * X) →
        ∃! x, x ∈ SkewSub K L σ ∧ X = oddEmbed e x 0) ∧
      (∀ h : Matrix (Fin n) (Fin n) K, IsO a h →
        ∃ h' : Matrix (Fin n) (Fin n) K, IsSO a h' ∧
          ∀ x : L, ∀ r : K,
            h' * oddEmbed e x r * h'⁻¹ = h * oddEmbed e x r * h⁻¹)) ∧
    -- (3) Converse: recovering (λ, weighted trace form, norm-1 torus) from any cyclic adjoint-stable étale subalgebra
    (∀ (A : Subalgebra K (Matrix (Fin n) (Fin n) K))
        (_ : ∀ X ∈ A, ∀ Y ∈ A, X * Y = Y * X)
        (hadj : ∀ X ∈ A, adjMat a X ∈ A)
        (_ : ∀ X : A, (∀ Y : A, LinearMap.trace K A (Algebra.lmul K A (X * Y)) = 0) → X = 0)
        (v₀ : Fin n → K)
        (_ : Function.Bijective (fun X : A => X.1.mulVec v₀)),
      (∃! lam : A, adjMat a lam.1 = lam.1 ∧ IsUnit lam ∧
        ∀ X Y : A, diagBilin a (X.1.mulVec v₀) (Y.1.mulVec v₀) =
          LinearMap.trace K A (Algebra.lmul K A (lam * ⟨adjMat a X.1, hadj X.1 X.2⟩ * Y))) ∧
      (∀ g : Matrix (Fin n) (Fin n) K,
        (IsO a g ∧ ∀ X ∈ A, g * X = X * g) ↔
        ∃ u : A, u.1 * adjMat a u.1 = 1 ∧ g = u.1)) ∧
    -- (4) Universal existence for every non-degenerate diagonal form (even and odd n)
    (Even n →
      ∃ (L : Type) (_ : CommRing L) (_ : Algebra K L) (_ : Module.Finite K L)
        (σ : L ≃ₐ[K] L) (θ : Lˣ) (lam : Lˣ) (e : L ≃ₗ[K] (Fin n → K)),
        (∀ x, σ (σ x) = x) ∧ σ θ.1 = -θ.1 ∧ σ lam.1 = lam.1 ∧
        (∀ x : L, (∀ y : L, Algebra.trace K L (x * y) = 0) → x = 0) ∧
        (∀ x y, diagBilin a (e x) (e y) = traceBilin K L σ lam.1 x y)) ∧
    (Odd n →
      ∃ (L : Type) (_ : CommRing L) (_ : Algebra K L) (_ : Module.Finite K L)
        (σ : L ≃ₐ[K] L) (θ : Lˣ) (lam : Lˣ) (c : K) (e : (L × K) ≃ₗ[K] (Fin n → K)),
        (∀ x, σ (σ x) = x) ∧ σ θ.1 = -θ.1 ∧ σ lam.1 = lam.1 ∧
        (∀ x : L, (∀ y : L, Algebra.trace K L (x * y) = 0) → x = 0) ∧
        c ≠ 0 ∧
        (∀ x y r s, diagBilin a (e (x, r)) (e (y, s)) = traceBilin K L σ lam.1 x y + c * r * s)) := by
  sorry

end OMA.S_mo_489842
