import OMAStatements.S_mo_388887
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_388887.main := by
  have h4 : ∀ (B : Type) [AddCommGroup B] (i : OMA.S_mo_388887.F →+ B) (q : B →+ OMA.S_mo_388887.F),
      q.ker = i.range → ∀ b : B, 4 • b = 0 := by
    intro B _ i q hker b
    have h2 : ∀ x : OMA.S_mo_388887.F, 2 • x = 0 := by decide
    have hq : q (2 • b) = 0 := by rw [map_nsmul]; exact h2 _
    have hm : 2 • b ∈ i.range := by rw [← hker]; exact hq
    obtain ⟨c, hc⟩ := hm
    have : (4 : ℕ) • b = 2 • (2 • b) := by rw [smul_smul]; rfl
    rw [this, ← hc, ← map_nsmul, h2, map_zero]
  constructor
  · intro f hf
    obtain ⟨B, inst, i, q, hi, hq, hker, h⟩ := hf
    ext x
    obtain ⟨b, rfl⟩ := hq x
    have := h b
    rw [h4 B i q hker b] at this
    have h0 : i (f (q b)) = i 0 := by rw [this, map_zero]
    simpa using hi h0
  · intro hf
    obtain ⟨B, inst, i, q, hi, hq, hker, h⟩ := hf
    obtain ⟨b, hb⟩ := hq 1
    have := h b
    rw [h4 B i q hker b] at this
    simp only [AddMonoidHom.id_apply] at this
    rw [hb] at this
    have h0 : i 1 = i 0 := by rw [this, map_zero]
    have := hi h0
    exact absurd this (by decide)
