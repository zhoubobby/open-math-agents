import OMAStatements.S_mo_257283
import Mathlib

open OMA.S_mo_257283 in
theorem OMA.solution : type_of% @OMA.S_mo_257283.main := by
  intro m n A b hb
  have hcont : Continuous (outputNorm A) := by
    unfold outputNorm
    refine continuous_finset_sum _ (fun i _ => ?_)
    refine continuous_norm.comp ?_
    have h1 : Continuous fun x : EuclideanSpace ℂ (Fin n) => A.mulVec (WithLp.ofLp x) :=
      Continuous.matrix_mulVec continuous_const (PiLp.continuous_ofLp 2 _)
    exact (continuous_apply i).comp h1
  set K := {x : EuclideanSpace ℂ (Fin n) | ‖x‖ ≤ b}
  have hK : K = Metric.closedBall 0 b := by
    ext x
    simp [K]
  have hKc : IsCompact K := hK ▸ isCompact_closedBall 0 b
  have hKne : K.Nonempty := ⟨0, by simp [K, hb]⟩
  obtain ⟨x₀, hx₀, hmax⟩ := hKc.exists_isMaxOn hKne hcont.continuousOn
  have h0 : outputNorm A 0 = 0 := by simp [outputNorm]
  have hnn : ∀ x, 0 ≤ outputNorm A x := fun x => Finset.sum_nonneg (fun i _ => norm_nonneg _)
  refine ⟨x₀, hx₀, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hnn x, hmax hx⟩
  · have hconn : IsPreconnected (outputNorm A '' K) :=
      (hK ▸ (convex_closedBall (0 : EuclideanSpace ℂ (Fin n)) b).isPreconnected).image _
        hcont.continuousOn
    exact hconn.Icc_subset ⟨0, by simp [K, hb], h0⟩ ⟨x₀, hx₀, rfl⟩
