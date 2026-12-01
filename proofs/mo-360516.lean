import OMAStatements.S_mo_360516
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_360516.main := by
  intro F _ _ n A B
  set M := A * B with hM
  set E := Module.End.eigenspace (Matrix.toLin' M) 1 with hE
  have hmem : ∀ v : Fin n → F, v ∈ E ↔ M *ᵥ v = v := by
    intro v
    rw [hE, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, one_smul]
  let e : {C : Matrix (Fin n) (Fin n) F // M * C = C} ≃ (Fin n → E) :=
    { toFun := fun C j => ⟨fun i => C.1 i j, by
        rw [hmem]
        funext i
        have := congrFun (congrFun C.2 i) j
        rw [Matrix.mul_apply] at this
        simpa [Matrix.mulVec, dotProduct] using this⟩
      invFun := fun v => ⟨Matrix.of fun i j => (v j : Fin n → F) i, by
        ext i j
        have := congrFun ((hmem _).mp (v j).2) i
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this⟩
      left_inv := fun C => by ext i j; rfl
      right_inv := fun v => by funext j; rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin,
    Module.natCard_eq_pow_finrank (K := F) (V := E), ← pow_mul, mul_comm]
