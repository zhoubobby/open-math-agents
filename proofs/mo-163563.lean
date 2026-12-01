import OMAStatements.S_mo_163563
import Mathlib

open Filter Topology

/-- In a complete ultrametric field a family that tends to zero along the cofinite filter is summable; the listed
properties are the usual rules for sums, and an invariant family is constant, so it vanishes at infinity only on a
finite group. -/
theorem OMA.solution : type_of% @OMA.S_mo_163563.main := by
  intro G K instG instK instC instU instD
  have hsum : ∀ f : G → K, OMA.S_mo_163563.Vanishes f → Summable f := fun f hf =>
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hf
  refine ⟨fun f hf => (hsum f hf).hasSum, fun f h hf hh => ?_, fun a f hf => ?_, fun g f hf => ?_, fun g => ?_,
    fun f r hf hr => ?_, ?_⟩
  · exact (hsum f hf).tsum_add (hsum h hh)
  · exact tsum_mul_left
  · exact (Equiv.mulLeft g).tsum_eq f
  · simp [OMA.S_mo_163563.counting]
  · have h0 : 0 ≤ r := (norm_nonneg (f 1)).trans (hr 1)
    exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg h0 hr
  · constructor
    · intro hfin
      refine ⟨fun _ => 1, ?_, ⟨1, one_ne_zero⟩, fun _ _ => rfl⟩
      unfold OMA.S_mo_163563.Vanishes
      rw [Filter.cofinite_eq_bot]
      exact tendsto_bot
    · rintro ⟨w, hw, ⟨x0, hx0⟩, hinv⟩
      have hconst : ∀ y, w y = w 1 := fun y => by simpa using hinv y 1
      have hc : w 1 ≠ 0 := by
        rw [← hconst x0]
        exact hx0
      have hev : ∀ᶠ x in cofinite, w x ∈ Metric.ball (0 : K) ‖w 1‖ :=
        hw (Metric.ball_mem_nhds 0 (norm_pos_iff.mpr hc))
      have hset : {x | ¬ w x ∈ Metric.ball (0 : K) ‖w 1‖} = Set.univ := by
        ext x
        rw [Set.mem_setOf_eq, hconst x]
        simp
      have hfinite : (Set.univ : Set G).Finite := by
        rw [← hset]
        exact Filter.eventually_cofinite.mp hev
      exact Set.finite_univ_iff.mp hfinite
