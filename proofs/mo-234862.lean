import OMAStatements.S_mo_234862
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_234862.main := by
  intro V
  refine ⟨{ toFun := fun G i j => G.val.Adj (.inl i) (.inr j),
            invFun := fun R => ⟨SimpleGraph.fromRel
              (fun x y => ∃ i j, x = Sum.inl i ∧ y = Sum.inr j ∧ R i j),
              fun i j => by simp, fun i j => by simp⟩,
            left_inv := ?_, right_inv := ?_ }, fun G i j => Iff.rfl⟩
  · rintro ⟨G, h1, h2⟩
    apply Subtype.ext
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · simp [h1]
    · simp
    · simp [G.adj_comm (Sum.inr i)]
    · simp [h2]
  · intro R
    funext i j
    simp
