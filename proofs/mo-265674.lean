import OMAStatements.S_mo_265674
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_265674.main := by
  intro n m p q A B b C D γ
  have key0 : ∀ {a c k : ℕ} (f : Fin a → Fin k → ℝ) (g : Fin c → Fin k → ℝ) (x : Fin k → ℝ),
      (fun i => (Fin.append f g i) ⬝ᵥ x) = Fin.append (fun i => f i ⬝ᵥ x) (fun i => g i ⬝ᵥ x) := by
    intro a c k f g x
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  have key2 : ∀ {a c : ℕ} (u u' : Fin a → ℝ) (v v' : Fin c → ℝ),
      Fin.append u v + Fin.append u' v' = Fin.append (u + u') (v + v') := by
    intro a c u u' v v'
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  have app_le : ∀ (u u' : Fin p → ℝ) (v v' w w' : Fin q → ℝ),
      Fin.append (Fin.append u v) w ≤ Fin.append (Fin.append u' v') w' ↔
        u ≤ u' ∧ v ≤ v' ∧ w ≤ w' := by
    intro u u' v v' w w'
    constructor
    · intro h
      refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
      · have := h (Fin.castAdd q (Fin.castAdd q i)); simpa using this
      · have := h (Fin.castAdd q (Fin.natAdd p i)); simpa using this
      · have := h (Fin.natAdd (p + q) i); simpa using this
    · rintro ⟨h1, h2, h3⟩ i
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · refine Fin.addCases (fun l => ?_) (fun l => ?_) k
        · simpa using h1 l
        · simpa using h2 l
      · simpa using h3 k
  have hA : ∀ x : Fin n → ℝ,
      (Matrix.of (Fin.append (Fin.append (fun i => A i) (fun i => C i)) (fun i => (-C) i))).mulVec x =
        Fin.append (Fin.append (A.mulVec x) (C.mulVec x)) (-(C.mulVec x)) := by
    intro x
    rw [← Matrix.neg_mulVec]
    show (fun i => (Fin.append (Fin.append (fun i => A i) (fun i => C i)) (fun i => (-C) i) i) ⬝ᵥ x) = _
    rw [key0, key0]
    rfl
  have hB : ∀ y : Fin m → ℝ,
      (Matrix.of (Fin.append (Fin.append (fun i => B i) (fun i => D i)) (fun i => (-D) i))).mulVec y =
        Fin.append (Fin.append (B.mulVec y) (D.mulVec y)) (-(D.mulVec y)) := by
    intro y
    rw [← Matrix.neg_mulVec]
    show (fun i => (Fin.append (Fin.append (fun i => B i) (fun i => D i)) (fun i => (-D) i) i) ⬝ᵥ y) = _
    rw [key0, key0]
    rfl
  refine ⟨Matrix.of (Fin.append (Fin.append (fun i => A i) (fun i => C i)) (fun i => (-C) i)),
    Matrix.of (Fin.append (Fin.append (fun i => B i) (fun i => D i)) (fun i => (-D) i)),
    Fin.append (Fin.append b γ) (-γ), ?_⟩
  ext ⟨x, y⟩
  simp only [OMA.S_mo_265674.feas, Set.mem_setOf_eq]
  rw [hA, hB, key2, key2, app_le]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, h2.le, fun i => ?_⟩
    have := congrFun h2 i
    simp only [Pi.add_apply] at this ⊢
    simp only [Pi.neg_apply, Pi.add_apply]
    linarith
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, funext fun i => le_antisymm (h2 i) ?_⟩
    have := h3 i
    simp only [Pi.neg_apply, Pi.add_apply] at this ⊢
    linarith
