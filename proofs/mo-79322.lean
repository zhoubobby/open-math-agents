import OMAStatements.S_mo_79322
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_79322.main := by
  intro n m hn
  have hmem : ∀ d, d ∈ OMA.S_mo_79322.pairedDivisors n ↔ d ∣ n := by
    intro d
    simp only [OMA.S_mo_79322.pairedDivisors, Finset.mem_union, Finset.mem_filter,
      Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro (⟨-, h⟩ | ⟨e, ⟨-, he⟩, rfl⟩)
      · exact h
      · exact Nat.div_dvd_of_dvd he
    · intro hd
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hn
      by_cases hs : d ≤ n.sqrt
      · exact Or.inl ⟨⟨hd0, hs⟩, hd⟩
      · right
        push Not at hs
        obtain ⟨e, rfl⟩ := hd
        have he0 : 0 < e := Nat.pos_of_mul_pos_left hn
        refine ⟨e, ⟨⟨he0, ?_⟩, Dvd.intro_left d rfl⟩, Nat.mul_div_cancel _ he0⟩
        rw [Nat.le_sqrt]
        by_contra hc
        push Not at hc
        rw [Nat.sqrt_lt'] at hs
        have h1 : e < d := Nat.lt_of_mul_lt_mul_left (by rw [sq] at hs; exact hs)
        have h2 : d < e := Nat.lt_of_mul_lt_mul_right hc
        omega
  refine ⟨hmem, fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · have := Finset.max'_mem _ h
    rw [Finset.mem_filter, hmem] at this
    exact this
  · rintro d ⟨hd, hdm⟩
    exact Finset.le_max' _ _ (by rw [Finset.mem_filter, hmem]; exact ⟨hd, hdm⟩)
  · have := Finset.min'_mem _ h
    rw [Finset.mem_filter, hmem] at this
    exact this
  · rintro d ⟨hd, hdm⟩
    exact Finset.min'_le _ _ (by rw [Finset.mem_filter, hmem]; exact ⟨hd, hdm⟩)
