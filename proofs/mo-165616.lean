import OMAStatements.S_mo_165616
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_165616.main := by
  intro m n cop hm hn
  have h := frobeniusNumber_pair cop hm hn
  constructor
  · rintro ⟨x, y, hxy⟩
    exact h.1 ((AddSubmonoid.mem_closure_pair _ _ _).mpr ⟨x, y, by simpa [smul_eq_mul] using hxy⟩)
  · intro k hk
    by_contra hcon
    have h2 : k ∉ AddSubmonoid.closure ({m, n} : Set ℕ) := by
      intro hmem
      obtain ⟨x, y, hxy⟩ := (AddSubmonoid.mem_closure_pair _ _ _).mp hmem
      exact hcon ⟨x, y, by simpa [smul_eq_mul] using hxy⟩
    have h3 := h.2 h2
    omega
