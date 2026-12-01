import OMAStatements.S_arxiv_2302_05791
import Mathlib

open OMA.S_arxiv_2302_05791 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_05791.main := by
  intro m1 m2 m3 m4 m5 h1 h2 h3 h4 h5 hs1 hs2 hs3
  have h45 : m5 < m4 := by linarith
  have hc : m5 - m4 ≠ 0 := by linarith
  -- reduced form of the system
  have red : ∀ θ1 θ2 θ3 θ4 θ5 : ℝ, LinSys m1 m2 m3 m4 m5 θ1 θ2 θ3 θ4 θ5 ↔
      (θ2 = θ1 + m1 * ((m4 * θ1 - θ4) / (m5 - m4)) ∧
       θ3 = θ4 - m3 * ((m4 * θ1 - θ4) / (m5 - m4)) ∧
       θ5 = -(m5 * ((m4 * θ1 - θ4) / (m5 - m4)))) := by
    intro θ1 θ2 θ3 θ4 θ5
    unfold LinSys
    constructor
    · rintro ⟨e1, e2, e3⟩
      have hu1 : θ2 - θ1 = m1 * ((θ4 - θ3) / m3) := by
        field_simp at e1 ⊢; linarith
      have hu2 : θ5 = -(m5 * ((θ4 - θ3) / m3)) := by
        field_simp at e2 ⊢; linarith
      have hu3 : m4 * (θ3 - θ2) = m2 * (θ5 - θ4) := by
        field_simp at e3; linarith
      set u := (θ4 - θ3) / m3 with hu
      have hθ3 : θ3 = θ4 - m3 * u := by rw [hu]; field_simp; ring
      have hθ2 : θ2 = θ1 + m1 * u := by linarith
      have hu_val : u = (m4 * θ1 - θ4) / (m5 - m4) := by
        rw [eq_div_iff hc]
        rw [hθ3, hθ2, hu2] at hu3
        have hm2 : m2 = 1 - m4 := by linarith
        have hm13 : m1 + m3 = 1 - m5 := by linarith
        rw [hm2] at hu3
        linear_combination hu3 + m4 * u * hm13
      rw [← hu_val]
      exact ⟨hθ2, hθ3, hu2⟩
    · rintro ⟨e1, e2, e3⟩
      set u := (m4 * θ1 - θ4) / (m5 - m4) with hu
      have hu' : u * (m5 - m4) = m4 * θ1 - θ4 := by rw [hu]; field_simp
      have hm2 : m2 = 1 - m4 := by linarith
      have hm13 : m1 + m3 = 1 - m5 := by linarith
      refine ⟨?_, ?_, ?_⟩
      · rw [e1, e2]; field_simp; ring
      · rw [e2, e3]; field_simp; ring
      · have key : m4 * (θ3 - θ2) = m2 * (θ5 - θ4) := by
          rw [e1, e2, e3]
          linear_combination hu' + (-m4 * u) * hm13 + (m5 * u + θ4) * hm2
        field_simp
        linarith [key]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ1 θ4
    set u := (m4 * θ1 - θ4) / (m5 - m4)
    refine ⟨(θ1 + m1 * u, θ4 - m3 * u, -(m5 * u)), (red _ _ _ _ _).mpr ⟨rfl, rfl, rfl⟩, ?_⟩
    rintro ⟨a, b, c⟩ hsol
    obtain ⟨ea, eb, ec⟩ := (red _ _ _ _ _).mp hsol
    simp only [Prod.mk.injEq]
    exact ⟨ea, eb, ec⟩
  · set L := m4 - ((1 / m5) * m4 - 1) / (m1 * (1 / m5)) with hL
    have hLlt : L < m4 := by
      rw [hL]
      have : 0 < ((1 / m5) * m4 - 1) / (m1 * (1 / m5)) := by
        apply div_pos
        · rw [one_div, inv_mul_eq_div, sub_pos, one_lt_div h5]; exact h45
        · positivity
      linarith
    set r := (max L 0 + m4) / 2 with hr
    have hr1 : max L 0 < r := by
      have := max_lt hLlt h4; rw [hr]; linarith
    have hr2 : r < m4 := by
      have := max_lt hLlt h4; rw [hr]; linarith
    have hr0 : 0 < r := lt_of_le_of_lt (le_max_right _ _) hr1
    refine ⟨(-1, -r), by norm_num, by linarith, ?_, ?_⟩
    · show L < -r / -1
      rw [neg_div_neg_eq, div_one]; exact lt_of_le_of_lt (le_max_left _ _) hr1
    · show -r / -1 < m4
      rw [neg_div_neg_eq, div_one]; exact hr2
  · set L := m4 - ((1 / m5) * m4 - 1) / (m1 * (1 / m5)) with hL
    have e : ThetaL m1 m4 m5 = {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0 ∧ m4 * p.1 < p.2 ∧ p.2 < L * p.1} := by
      ext ⟨a, b⟩
      simp only [ThetaL, Set.mem_ofPred_eq, ← hL]
      constructor
      · rintro ⟨ha, hb, hl, hu⟩
        refine ⟨ha, hb, ?_, ?_⟩
        · rwa [div_lt_iff_of_neg ha] at hu
        · rwa [lt_div_iff_of_neg ha] at hl
      · rintro ⟨ha, hb, hl, hu⟩
        refine ⟨ha, hb, ?_, ?_⟩
        · rwa [lt_div_iff_of_neg ha]
        · rwa [div_lt_iff_of_neg ha]
    rw [e]
    refine IsOpen.inter (isOpen_lt continuous_fst continuous_const) ?_
    refine IsOpen.inter (isOpen_lt continuous_snd continuous_const) ?_
    exact IsOpen.inter (isOpen_lt (continuous_const.mul continuous_fst) continuous_snd)
      (isOpen_lt continuous_snd (continuous_const.mul continuous_fst))
  · intro θ1 θ4 θ2 θ3 θ5 hθ hsys
    obtain ⟨ha, hb, hl, hu⟩ := hθ
    obtain ⟨e2, e3, e5⟩ := (red _ _ _ _ _).mp hsys
    simp only at ha hb hl hu
    -- u > 0
    have hu4 : θ4 > m4 * θ1 := by rwa [div_lt_iff_of_neg ha] at hu
    have hupos : 0 < (m4 * θ1 - θ4) / (m5 - m4) := div_pos_of_neg_of_neg (by linarith) (by linarith)
    refine ⟨?_, ?_, ?_⟩
    · rw [e2]
      have hL4 : θ4 < (m4 - ((1 / m5) * m4 - 1) / (m1 * (1 / m5))) * θ1 := by
        rwa [lt_div_iff_of_neg ha] at hl
      have hsimp : ((1 / m5) * m4 - 1) / (m1 * (1 / m5)) = (m4 - m5) / m1 := by
        field_simp
      rw [hsimp] at hL4
      have : m1 * ((m4 * θ1 - θ4) / (m5 - m4)) < -θ1 := by
        rw [mul_div_assoc', div_lt_iff_of_neg (by linarith)]
        have : (m4 - (m4 - m5) / m1) * θ1 * m1 = m4 * θ1 * m1 - (m4 - m5) * θ1 := by
          field_simp
        nlinarith
      linarith
    · rw [e3]; nlinarith
    · rw [e5]; nlinarith
