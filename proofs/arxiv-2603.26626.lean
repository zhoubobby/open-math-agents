import OMAStatements.S_arxiv_2603_26626
import Mathlib

open OMA.S_arxiv_2603_26626 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2603_26626.main := by
  intro G _ n a b c _
  have part1 : ∀ x y : G, gcomm (x * y) c = gconj x (gcomm y c) * gcomm x c := by
    intro x y
    simp only [gcomm, gconj]
    group
  have hconj : ∀ (x : G) (L : List G), gconj x L.prod = (L.map (gconj x)).prod := by
    intro x L
    induction L with
    | nil => simp [gconj]
    | cons h t ih =>
      rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]
      simp only [gconj]
      group
  refine ⟨part1 a b, ?_⟩
  clear * - part1 hconj
  induction n with
  | zero => simp [gcomm, gconj]
  | succ n ih =>
    rw [pow_succ', part1, ih, hconj, List.range_succ_eq_map, List.reverse_cons, List.map_append,
      List.prod_append]
    simp only [← List.map_reverse, List.map_map]
    congr 1
    · congr 2
      funext i
      simp only [Function.comp, gconj, pow_succ']
      group
    · simp [gconj]
