import OMAStatements.S_mo_235835
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_235835.main := by
  intro G _ n f x
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (MonoidAlgebra ℚ G ⧸ OMA.S_mo_235835.augIdeal G ^ 0) := by
      exact Ideal.Quotient.subsingleton_iff.mpr (by simp)
    constructor <;> intro _ <;> simp [Subsingleton.elim _ (0 : MonoidAlgebra ℚ G ⧸ OMA.S_mo_235835.augIdeal G ^ 0)]
  · have hprime : (OMA.S_mo_235835.augIdeal G).IsPrime := RingHom.ker_isPrime _
    have key : ∀ y : MonoidAlgebra ℚ G ⧸ OMA.S_mo_235835.augIdeal G ^ n,
        y ∈ (OMA.S_mo_235835.augIdeal G).map (Ideal.Quotient.mk (OMA.S_mo_235835.augIdeal G ^ n)) ↔ IsNilpotent y := by
      intro y
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
      constructor
      · intro hz
        rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hz
        obtain ⟨w, hw, hwz⟩ := hz
        refine ⟨n, ?_⟩
        rw [← hwz, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.pow_mem_pow hw n
      · rintro ⟨k, hk⟩
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hk
        have : z ^ k ∈ OMA.S_mo_235835.augIdeal G := Ideal.pow_le_self (Nat.pos_iff_ne_zero.mp hn) hk
        exact Ideal.mem_map_of_mem _ (hprime.mem_of_pow_mem k this)
    rw [key, key]
    constructor
    · intro h
      have := h.map f.symm.toRingHom
      simpa using this
    · intro h
      exact h.map f.toRingHom
