import OMAStatements.S_mo_451450
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_451450.main := by
  intro n
  have hT : (Set.pi Set.univ (fun _ : Fin n => Set.pi Set.univ
      (fun _ : Fin n => ({-1, 0, 1} : Set ℤ)))).Finite :=
    Set.Finite.pi (fun _ => Set.Finite.pi (fun _ => by simp [Set.finite_insert]))
  apply hT.subset
  intro A ⟨hA, _⟩
  simp only [Set.mem_pi, Set.mem_univ, true_implies]
  intro i k
  have hii := congrFun (congrFun hA i) i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hii
  have hle : A i k * A i k ≤ 1 := by
    rw [← hii]
    exact Finset.single_le_sum (f := fun j => A i j * A i j)
      (fun j _ => mul_self_nonneg (A i j)) (Finset.mem_univ k)
  have h1 : A i k ≤ 1 := by nlinarith
  have h2 : -1 ≤ A i k := by nlinarith
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega
