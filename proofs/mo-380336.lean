import OMAStatements.S_mo_380336
import Mathlib

open OMA.S_mo_380336 in
theorem OMA.solution : type_of% @OMA.S_mo_380336.main := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨SimpleGraph.Coloring.mk (fun v => Sum.elim (fun _ => (0 : Fin 2)) (fun _ => 1) v) ?_⟩
    rintro (a | a) (b | b) h <;> simp_all [completeBipartiteGraph]
  · rintro (i | i) <;> fin_cases i <;> decide
  · rintro ⟨c, hc, hadj⟩
    have hA : ∀ i j : Fin 3, (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl i) (Sum.inr j) := by
      intro i j; simp [completeBipartiteGraph]
    have a00 := hadj _ _ (hA 0 0)
    have a01 := hadj _ _ (hA 0 1)
    have a02 := hadj _ _ (hA 0 2)
    have a10 := hadj _ _ (hA 1 0)
    have a11 := hadj _ _ (hA 1 1)
    have a12 := hadj _ _ (hA 1 2)
    have a20 := hadj _ _ (hA 2 0)
    have a21 := hadj _ _ (hA 2 1)
    have a22 := hadj _ _ (hA 2 2)
    have l0 := hc (Sum.inl 0)
    have l1 := hc (Sum.inl 1)
    have l2 := hc (Sum.inl 2)
    have r0 := hc (Sum.inr 0)
    have r1 := hc (Sum.inr 1)
    have r2 := hc (Sum.inr 2)
    simp [L] at l0 l1 l2 r0 r1 r2
    omega
