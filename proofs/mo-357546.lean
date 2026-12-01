import OMAStatements.S_mo_357546
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_357546.main := by
  intro Ω _ P _ X Y hY s hs _
  have h12 : MeasurableSpace.comap (Y s) inferInstance ≤
      ⨆ τ ∈ Set.Icc (0 : ℝ) s, MeasurableSpace.comap (Y τ) inferInstance :=
    le_iSup₂_of_le (f := fun τ (_ : τ ∈ Set.Icc (0 : ℝ) s) =>
      MeasurableSpace.comap (Y τ) inferInstance) s ⟨hs.le, le_rfl⟩ le_rfl
  have h2 : (⨆ τ ∈ Set.Icc (0 : ℝ) s, MeasurableSpace.comap (Y τ) inferInstance) ≤
      (inferInstance : MeasurableSpace Ω) :=
    iSup₂_le fun τ _ => (hY τ).comap_le
  haveI : SigmaFinite (P.trim h2) := inferInstance
  exact (condExp_condExp_of_le h12 h2).symm
