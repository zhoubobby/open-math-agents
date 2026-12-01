import OMAStatements.S_mo_471673
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_471673.main := by
  intro a b r f _ hf hr
  classical
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun x => !₂[x, f x]
  have hg : ContinuousOn g (Set.Icc a b) := by
    have h1 : Continuous fun v : Fin 2 → ℝ => (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 2)) :=
      PiLp.continuous_toLp 2 _
    refine h1.comp_continuousOn ?_
    refine continuousOn_pi.mpr fun i => ?_
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; exact continuous_id'.continuousOn
    · simpa using hf
  have hK : IsCompact (g '' Set.Icc a b) := isCompact_Icc.image_of_continuousOn hg
  obtain ⟨t, -, htfin, hcov⟩ := finite_cover_balls_of_compact hK hr
  refine ⟨htfin.toFinset, fun x hx => ?_⟩
  have := hcov ⟨x, hx, rfl⟩
  rw [Set.mem_iUnion₂] at this
  obtain ⟨c, hc, hxc⟩ := this
  exact ⟨c, htfin.mem_toFinset.mpr hc, (Metric.mem_ball.mp hxc).le⟩
