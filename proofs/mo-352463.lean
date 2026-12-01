import OMAStatements.S_mo_352463
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_352463.main := by
  intro Z _ X Y _ _ _
  have hX : Y.map (QuotientGroup.mk' X) = (X ⊔ Y).map (QuotientGroup.mk' X) := by
    rw [Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq]
  have hY : X.map (QuotientGroup.mk' Y) = (X ⊔ Y).map (QuotientGroup.mk' Y) := by
    rw [Subgroup.map_sup, QuotientGroup.map_mk'_self, sup_bot_eq]
  exact ⟨((QuotientGroup.quotientMulEquivOfEq hX).trans
    (QuotientGroup.quotientQuotientEquivQuotient X (X ⊔ Y) le_sup_left)).trans
    ((QuotientGroup.quotientMulEquivOfEq hY).trans
    (QuotientGroup.quotientQuotientEquivQuotient Y (X ⊔ Y) le_sup_right)).symm⟩
