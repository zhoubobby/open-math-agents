import Mathlib

/-!
# Transitive actions of the homeomorphism group of the 2-sphere

Source: https://mathoverflow.net/questions/500215
Credit: @zhoubobby

Question (William of Baskerville): Let `G` be the identity component of the group of all homeomorphisms of the
2-sphere `𝕊²`, equipped with the compact-open topology. Can `G` act continuously and transitively on a compact
manifold `X` of dimension higher than `2`? (Follow-up: if so, can we ask, in addition, that `H₁(X)` be infinite?)

Formalized: the first question, as stated. The follow-up only asks for more of the same witness `X`, so it is
answered "no" as soon as the first question is; it is not part of `main`.

Conventions.
* `𝕊²` is the unit sphere of `ℝ³` (`EuclideanSpace ℝ (Fin 3)`).
* `Homeo(𝕊²)` (Mathlib's group `𝕊² ≃ₜ 𝕊²`, with multiplication = composition) carries the compact-open
  topology: the topology induced by the inclusion into `C(𝕊², 𝕊²)` with Mathlib's compact-open topology.
* `G` is the connected component of the identity in that topology, with the subspace topology.
* A compact manifold of dimension `n` is a nonempty compact Hausdorff space locally homeomorphic to `ℝⁿ`
  (a Mathlib `ChartedSpace (EuclideanSpace ℝ (Fin n)) X`; no boundary). Compact Hausdorff and locally Euclidean
  already gives second countability.
* A continuous action of `G` on `X` is a map `a : G → X → X` with `(g, x) ↦ a g x` jointly continuous on `G × X`,
  `a 1 x = x` and `a (g * h) x = a g (a h x)`; it is transitive if every `x` can be moved to every `y`.
-/

namespace OMA.S_mo_500215

/-- The 2-sphere `𝕊²`, the unit sphere of `ℝ³`. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The compact-open topology on `Homeo(𝕊²)`: induced from `C(𝕊², 𝕊²)` with its compact-open topology. -/
instance homeoCompactOpen : TopologicalSpace (S2 ≃ₜ S2) :=
  TopologicalSpace.induced (fun h : S2 ≃ₜ S2 => (h : C(S2, S2))) ContinuousMap.compactOpen

/-- `G = Homeo₀(𝕊²)`, the identity component of `Homeo(𝕊²)` in the compact-open topology. -/
def G : Set (S2 ≃ₜ S2) := connectedComponent 1

/-- `a` is a continuous transitive action of `G` (with the subspace topology) on `X`. -/
def IsContTransAction (X : Type) [TopologicalSpace X] (a : G → X → X) : Prop :=
  Continuous (fun p : G × X => a p.1 p.2) ∧
    (∀ (h1 : (1 : S2 ≃ₜ S2) ∈ G) (x : X), a ⟨1, h1⟩ x = x) ∧
    (∀ (g h : S2 ≃ₜ S2) (hg : g ∈ G) (hh : h ∈ G) (hgh : g * h ∈ G) (x : X),
      a ⟨g * h, hgh⟩ x = a ⟨g, hg⟩ (a ⟨h, hh⟩ x)) ∧
    (∀ x y : X, ∃ g : G, a g x = y)

/-- `G = Homeo₀(𝕊²)` acts continuously and transitively on some compact manifold of dimension greater
than `2`. -/
theorem main :
    ∃ n : ℕ, 2 < n ∧
      ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) X),
        Nonempty X ∧ ∃ a : G → X → X, IsContTransAction X a := by
  sorry

end OMA.S_mo_500215
