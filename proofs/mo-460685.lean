import OMAStatements.S_mo_460685
import Mathlib

open OMA.S_mo_460685 in
theorem OMA.solution : type_of% @OMA.S_mo_460685.main := by
  intro c hc p a ⟨hp, hnone, hopt⟩
  have p0 := hp 0
  have p1 := hp 1
  have v0u : val c 0 Finset.univ = 6 := by unfold val; rw [if_pos rfl, if_pos rfl]
  have v0e : val c 0 ∅ = 0 := by unfold val; rw [if_pos rfl, if_neg (by decide)]
  have v00 : val c 0 {0} = 0 := by unfold val; rw [if_pos rfl, if_neg (by decide)]
  have v01 : val c 0 {1} = 0 := by unfold val; rw [if_pos rfl, if_neg (by decide)]
  have v1u : val c 1 Finset.univ = c := by
    unfold val; rw [if_neg (by decide), if_neg (by decide), if_pos rfl]
  have v1e : val c 1 ∅ = 0 := by unfold val; rw [if_neg (by decide), if_pos rfl]
  have v10 : val c 1 {0} = 4 := by
    unfold val; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  have v11 : val c 1 {1} = 4 := by
    unfold val; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  have s0u : ∑ w ∈ (Finset.univ : Finset (Fin 2)), p w = p 0 + p 1 := Fin.sum_univ_two p
  have h0u := hopt 0 Finset.univ
  have h0e := hopt 0 ∅
  have h1e := hopt 1 ∅
  have h10 := hopt 1 {0}
  have h11 := hopt 1 {1}
  rw [v0u, s0u] at h0u
  rw [v0e, Finset.sum_empty] at h0e
  rw [v1e, Finset.sum_empty] at h1e
  rw [v10, Finset.sum_singleton] at h10
  rw [v11, Finset.sum_singleton] at h11
  rcases ha0 : a 0 with _ | i <;> rcases ha1 : a 1 with _ | j
  all_goals first | (obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp) | skip
  all_goals first | (obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp) | skip
  all_goals
    have hn0 : a 0 = none → p 0 = 0 := hnone 0
    have hn1 : a 1 = none → p 1 = 0 := hnone 1
    simp only [ha0, ha1, forall_const] at hn0 hn1
    simp only [hired] at h0u h0e h1e h10 h11
    have hf : ∀ f : Fin 2, Finset.univ.filter (fun w => a w = some f) =
        (if a 0 = some f then {0} else ∅) ∪ (if a 1 = some f then {1} else ∅) := by
      intro f; ext w; fin_cases w <;> by_cases h0 : a 0 = some f <;> by_cases h1 : a 1 = some f <;>
        simp [h0, h1]
    simp only [hf] at h0u h0e h1e h10 h11
    simp only [ha0, ha1, reduceCtorEq, if_false, if_true, Option.some.injEq,
      Finset.empty_union, Finset.union_empty] at h0u h0e h1e h10 h11
    try simp only [Fin.isValue, show ((0 : Fin 2) = 1) = False by decide,
      show ((1 : Fin 2) = 0) = False by decide, if_false, if_true, Finset.empty_union,
      Finset.union_empty] at h0u h0e h1e h10 h11
    try simp only [show ({0} : Finset (Fin 2)) ∪ {1} = Finset.univ by decide,
      v0u, v0e, v00, v01, v1u, v1e, v10, v11, s0u, Finset.sum_empty, Finset.sum_singleton]
      at h0u h0e h1e h10 h11
    linarith
