import OMAStatements.S_mo_153813
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_153813.main := by
  intro n f hf hprob c q hc0 hctop hq A hA hqA
  set ν := volume.withDensity f with hν
  set S := {x | c ≤ f x} with hS
  have hSm : MeasurableSet S := measurableSet_le measurable_const hf
  have hfin : ∀ s, ν s ≠ ⊤ := fun s => measure_ne_top ν s
  -- ν (S \ A) ≤ ν (A \ S)
  have h1 : ν (S ∩ A) + ν (S \ A) ≤ ν (S ∩ A) + ν (A \ S) := by
    rw [measure_inter_add_diff S hA, Set.inter_comm, measure_inter_add_diff A hSm, hq]
    exact hqA
  have h2 : ν (S \ A) ≤ ν (A \ S) := (ENNReal.add_le_add_iff_left (hfin _)).mp h1
  have hlow : c * volume (S \ A) ≤ ν (S \ A) := by
    rw [hν, withDensity_apply _ (hSm.diff hA), ← setLIntegral_const]
    exact setLIntegral_mono' (hSm.diff hA) (fun x hx => hx.1)
  have hup : ν (A \ S) ≤ c * volume (A \ S) := by
    rw [hν, withDensity_apply _ (hA.diff hSm), ← setLIntegral_const]
    refine setLIntegral_mono measurable_const (fun x hx => ?_)
    have : ¬ c ≤ f x := hx.2
    exact (not_le.mp this).le
  have h3 : c * volume (S \ A) ≤ c * volume (A \ S) := hlow.trans (h2.trans hup)
  have h4 : volume (S \ A) ≤ volume (A \ S) :=
    (ENNReal.mul_le_mul_iff_right hc0.ne' hctop).mp h3
  calc volume S = volume (S ∩ A) + volume (S \ A) := (measure_inter_add_diff S hA).symm
    _ ≤ volume (S ∩ A) + volume (A \ S) := by gcongr
    _ = volume A := by rw [Set.inter_comm, measure_inter_add_diff A hSm]
