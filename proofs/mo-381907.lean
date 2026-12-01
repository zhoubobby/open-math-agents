import OMAStatements.S_mo_381907
import Mathlib

open OMA.S_mo_381907

theorem OMA.solution : type_of% @OMA.S_mo_381907.main := by
  rintro n hn ⟨c, hprop, hbal⟩
  have hhub : (Finset.univ.filter fun v => c v = c 0) = {0} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      by_contra hv
      exact hprop 0 v ⟨fun e => hv e.symm, Or.inl rfl⟩ h.symm
    · rintro rfl; rfl
  have hle : ∀ j : Fin 4, (Finset.univ.filter fun v => c v = j).card ≤
      if j = c 0 then 1 else 2 := by
    intro j
    split_ifs with hj
    · rw [hj, hhub]; simp
    · have := hbal j (c 0)
      rw [hhub, Finset.card_singleton] at this
      exact this
  have hsum : ∑ j : Fin 4, (Finset.univ.filter fun v => c v = j).card = n + 1 := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (c x))]
    simp
  have h7 : ∑ j : Fin 4, (if j = c 0 then 1 else 2) = 7 := by
    generalize c 0 = a
    fin_cases a <;> decide
  have := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hle j)
  omega
