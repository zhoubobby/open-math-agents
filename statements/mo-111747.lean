import Mathlib

/-!
# Reciprocity (Ehrhart-style) for real polytopes?

https://mathoverflow.net/questions/111747/reciprocity-ehrhart-style-for-real-polytopes

The question asks for a piecewise smooth real function on the whole real line
for each convex polytope with real vertices. At positive integers it must give
the lattice-point count in the closed dilate. At the corresponding negative
integers it must give the lattice-point count in the interior of the positive
dilate. The third condition is stated explicitly in the question.

> The Fourier transform of L is supported at a countable set of points.

We use the positive interior count in the numbered conditions of the question.
Fourier support is understood in the sense of tempered distributions.
-/

namespace OMA.S_mo_111747

open scoped Pointwise ContDiff FourierTransform SchwartzMap
open MeasureTheory

noncomputable def latticeCount {d : ℕ} (P : Set (Fin d → ℝ)) : ℕ :=
  {z : Fin d → ℤ | (fun i => (z i : ℝ)) ∈ P}.ncard

def PiecewiseSmooth (L : ℝ → ℝ) : Prop :=
  ∃ cuts : Set ℝ, IsClosed cuts ∧ (∀ x, (cuts ∩ Metric.closedBall x 1).Finite) ∧
    ContDiffOn ℝ ∞ L cutsᶜ

def HasCountableFourierSupport (L : ℝ → ℝ) : Prop :=
  ∃ F : 𝓢'(ℝ, ℂ),
    (∀ g : 𝓢(ℝ, ℂ), HasCompactSupport (g : ℝ → ℂ) →
      F g = ∫ x : ℝ, (L x : ℂ) * g x) ∧
    ∃ S : Set ℝ, IsClosed S ∧ S.Countable ∧
      ∀ g : 𝓢(ℝ, ℂ), Disjoint (tsupport (g : ℝ → ℂ)) S → (𝓕 F) g = 0

theorem main : ∀ (d : ℕ) (vertices : Finset (Fin d → ℝ)), vertices.Nonempty →
    let P := convexHull ℝ (vertices : Set (Fin d → ℝ))
    ∃ L : ℝ → ℝ, PiecewiseSmooth L ∧ HasCountableFourierSupport L ∧
      ∀ n : ℕ, 0 < n →
        L n = latticeCount ((n : ℝ) • P) ∧ L (-(n : ℝ)) = latticeCount (interior ((n : ℝ) • P)) := by
  sorry

end OMA.S_mo_111747