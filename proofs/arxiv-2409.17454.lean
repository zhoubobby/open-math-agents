import OMAStatements.S_arxiv_2409_17454
import Mathlib

open OMA.S_arxiv_2409_17454

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_17454.main := by
  intro G _ p i hp hG hS
  refine ⟨fun H => ⟨hG.to_subgroup H, fun a b => ?_⟩, fun a b => ?_⟩
  · have := hS (a : G) (b : G)
    constructor
    · intro h
      apply Subtype.ext
      have h' : ((a * b) ^ (p ^ i) : H) = 1 := h
      have : ((a : G) * b) ^ (p ^ i) = 1 := by
        have := congrArg Subtype.val h'; simpa using this
      have := (hS (a : G) (b : G)).mp this
      simpa using this
    · intro h
      apply Subtype.ext
      have : (a : G) ^ (p ^ i) * (b : G) ^ (p ^ i) = 1 := by
        have := congrArg Subtype.val h; simpa using this
      have := (hS (a : G) (b : G)).mpr this
      simpa using this
  · have hc : (b⁻¹ * a * b) ^ (p ^ i) = b⁻¹ * a ^ (p ^ i) * b := by
      have := conj_pow (a := b⁻¹) (b := a) (i := p ^ i)
      simpa using this
    unfold OMA.S_arxiv_2409_17454.comm
    rw [hS, inv_pow, hc]
