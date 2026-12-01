import OMAStatements.S_mo_86597
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_86597.main := by
  intro s f hf
  by_contra h
  push_neg at h
  have h3 : (3 : ℕ∞) ≤ {x | x ∈ s ∧ f x = 0}.encard := by
    have := Order.add_one_le_of_lt h
    exact (show (3 : ℕ∞) = 2 + 1 by rfl) ▸ this
  obtain ⟨t, hts, ht3⟩ := Set.exists_subset_encard_eq h3
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.encard_eq_three.mp ht3
  have hx : x ∈ s ∧ f x = 0 := hts (by simp)
  have hy : y ∈ s ∧ f y = 0 := hts (by simp)
  have hz : z ∈ s ∧ f z = 0 := hts (by simp)
  have three : ∀ a b c : ℝ, (a ∈ s ∧ f a = 0) → (b ∈ s ∧ f b = 0) → (c ∈ s ∧ f c = 0) →
      a < b → b < c → False := by
    intro a b c ha hb hc hab hbc
    have hca : 0 < c - a := by linarith
    have hl : 0 < (c - b) / (c - a) := div_pos (by linarith) hca
    have hm : 0 < (b - a) / (c - a) := div_pos (by linarith) hca
    have hsum : (c - b) / (c - a) + (b - a) / (c - a) = 1 := by
      field_simp; ring
    have key := hf.2 ha.1 hc.1 (ne_of_lt (lt_trans hab hbc)) hl hm hsum
    have hpt : ((c - b) / (c - a)) • a + ((b - a) / (c - a)) • c = b := by
      rw [smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
        div_eq_iff hca.ne']
      ring
    rw [hpt, hb.2, ha.2, hc.2] at key
    simp at key
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hyz with h3 | h3 <;>
    first
    | exact three x y z hx hy hz h1 h3
    | exact three x z y hx hz hy h2 h3
    | exact three y x z hy hx hz h1 h2
    | exact three y z x hy hz hx h3 h2
    | exact three z x y hz hx hy h2 h1
    | exact three z y x hz hy hx h3 h1
    | (exfalso; linarith)
