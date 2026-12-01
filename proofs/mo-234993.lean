import OMAStatements.S_mo_234993
import Mathlib

open OMA.S_mo_234993 in
theorem OMA.solution : type_of% @OMA.S_mo_234993.main := by
  intro M _
  have part1 : ∀ (N : Type) [MonoidWithZero N] [IsCancelMulZero N] [Nontrivial N] (f : M →*₀ N),
      PrimeIdeal {x | f x = 0} := by
    intro N _ _ _ f
    refine ⟨map_zero f, ?_, fun x y => ?_⟩
    · simp only [Set.mem_setOf_eq, map_one]; exact one_ne_zero
    · simp only [Set.mem_setOf_eq, map_mul]
      exact mul_eq_zero
  refine ⟨part1, fun P => ⟨fun hP => ?_, fun ⟨χ, hχ⟩ => ?_⟩, ?_⟩
  · classical
    obtain ⟨h0, h1, hmul⟩ := hP
    let χ : M →*₀ ZMod 2 :=
      { toFun := fun x => if x ∈ P then 0 else 1
        map_zero' := by simp [h0]
        map_one' := by simp [h1]
        map_mul' := fun x y => by
          by_cases hx : x ∈ P
          · have : x * y ∈ P := (hmul x y).mpr (Or.inl hx)
            simp [hx, this]
          · by_cases hy : y ∈ P
            · have : x * y ∈ P := (hmul x y).mpr (Or.inr hy)
              simp [hy, this]
            · have : x * y ∉ P := fun h => by
                rcases (hmul x y).mp h with h | h
                · exact hx h
                · exact hy h
              simp [hx, hy, this] }
    refine ⟨χ, fun x => ?_⟩
    by_cases hx : x ∈ P <;> simp [χ, hx]
  · have := part1 (ZMod 2) χ
    have hset : {x | χ x = 0} = P := by ext x; exact hχ x
    rwa [hset] at this
  · refine ⟨{p | p.1 = 0}, ?_, (1, 0), (1, 0), (1, 1), ?_⟩
    · refine ⟨rfl, by decide, fun x y => ?_⟩
      simp only [Set.mem_setOf_eq, Prod.fst_mul]
      exact mul_eq_zero
    · decide
