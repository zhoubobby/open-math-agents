import Mathlib

/-!
# Lipschitz orthonormal frames on Euclidean submanifolds

Source: https://mathoverflow.net/questions/32857

Can one obtain an explicit upper bound $L$ such that there must exist a frame of
orthonormal vector fields that is $L-$Lipschitz …

The input is a smooth embedded $d$-dimensional submanifold of $\mathbb R^n$ of
volume $V$, with trivial normal bundle and pairwise disjoint open normal disks
of radius $r$. The author specifies in a follow-up that the frame is normal.
The Lipschitz estimate uses ambient Euclidean distance and the Euclidean norm
of the tuple of frame vectors. The existential bound may depend on $d,n,V,r$.
The submanifold can have multiple components and can be nonclosed.
-/

open Set Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace ENNReal MeasureTheory

namespace OMA.S_mo_32857

noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev I (n : ℕ) := 𝓘(ℝ, E n)

def normal {d n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    (f : M → E n) (p : M) : Submodule ℝ (E n) :=
  (LinearMap.range (mfderiv (I d) (I n) f p).toLinearMap)ᗮ

def Frame {d n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    (f : M → E n) (B : M → Fin (n - d) → E n) : Prop :=
  ∀ p, Orthonormal ℝ (B p) ∧ Submodule.span ℝ (Set.range (B p)) = normal (d := d) f p

def Tubular {d n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E d) M]
    (f : M → E n) (r : ℝ) : Prop :=
  Set.InjOn (fun pair : M × E n => f pair.1 + pair.2)
    {pair | pair.2 ∈ normal (d := d) f pair.1 ∧ ‖pair.2‖ < r}

/-- Normalize Hausdorff measure so the Euclidean unit cube has volume one. -/
def euclideanVolume {n : ℕ} (d : ℕ) (s : Set (E n)) : ℝ :=
  (μH[d] s).toReal /
    (μH[d] (WithLp.toLp 2 '' Set.pi Set.univ (fun _ : Fin d => Set.Ioo (0 : ℝ) 1))).toReal

theorem main :
  ∀ (d n : ℕ) (V r : ℝ), 0 < r → ∃ L : ℝ, 0 ≤ L ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (E d) M] [IsManifold (I d) ∞ M]
      (f : M → E n),
      IsEmbedding f → ContMDiff (I d) (I n) ∞ f →
      (∀ p, Function.Injective (mfderiv (I d) (I n) f p)) →
      μH[d] (Set.range f) ≠ (⊤ : ℝ≥0∞) → euclideanVolume d (Set.range f) = V →
      Tubular (d := d) f r → (∃ B, Continuous B ∧ Frame (d := d) f B) →
      ∃ B, Frame (d := d) f B ∧ ∀ p q, (∑ i, ‖B p i - B q i‖ ^ 2) ≤ L ^ 2 * ‖f p - f q‖ ^ 2 := by
  sorry

end

end OMA.S_mo_32857
