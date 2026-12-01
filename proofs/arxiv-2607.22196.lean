import OMAStatements.S_arxiv_2607_22196
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_22196.main := by
  intro X F
  haveI : Infinite X := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    haveI := h
    haveI : Infinite (Finset X) := Infinite.of_injective F F.injective
    exact not_finite (Finset X)
  refine ⟨fun n => {Infinite.natEmbedding X n}, fun n => Finset.singleton_nonempty _, ?_⟩
  intro i j hij
  show Disjoint ({Infinite.natEmbedding X i} : Finset X) {Infinite.natEmbedding X j}
  rw [Finset.disjoint_singleton]
  exact fun h => hij ((Infinite.natEmbedding X).injective h)
