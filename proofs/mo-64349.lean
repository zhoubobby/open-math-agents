import OMAStatements.S_mo_64349
import Mathlib

open OMA.S_mo_64349 in
theorem OMA.solution : type_of% @OMA.S_mo_64349.main := by
  intro X _ P Q hP hQ
  have massNil : ∀ x, mass ([] : Particles X) x = 0 := fun x => by simp [mass]
  have massCons : ∀ (p : X × ℝ) (L : Particles X) x,
      mass (p :: L) x = (if p.1 = x then p.2 else 0) + mass L x := fun p L x => by simp [mass]
  have massApp : ∀ (L1 L2 : Particles X) x, mass (L1 ++ L2) x = mass L1 x + mass L2 x :=
    fun L1 L2 x => by simp [mass, List.map_append, List.sum_append]
  have totNil : total ([] : Particles X) = 0 := by simp [total]
  have totCons : ∀ (p : X × ℝ) (L : Particles X), total (p :: L) = p.2 + total L :=
    fun p L => by simp [total]
  have hg : ∀ (Q' : Particles X) (p : X × ℝ) x,
      mass ((Q'.filter fun q => decide (q.1 = p.1)).map fun q => (p.1, p.2 * q.2)) x =
        (if p.1 = x then p.2 else 0) * mass Q' x := by
    intro Q' p x
    induction Q' with
    | nil => simp [massNil]
    | cons q Q' ih =>
      rw [List.filter_cons]
      by_cases hq : q.1 = p.1
      · rw [if_pos (by simpa using hq), List.map_cons, massCons, ih, massCons]
        by_cases hpx : p.1 = x
        · have hqx : q.1 = x := hq.trans hpx
          simp only [hpx, hqx, if_true]; ring
        · simp only [hpx, if_false]; ring
      · rw [if_neg (by simpa using hq), ih, massCons]
        by_cases hpx : p.1 = x
        · have hqx : q.1 ≠ x := fun h => hq (h.trans hpx.symm)
          simp only [hpx, hqx, if_true, if_false]; ring
        · simp only [hpx, if_false]; ring
  have hR : ∀ (P' : Particles X) x, mass (matchParticles P' Q) x = mass P' x * mass Q x := by
    intro P' x
    induction P' with
    | nil => simp [matchParticles, massNil]
    | cons p P' ih =>
      simp only [matchParticles, List.flatMap_cons] at ih ⊢
      rw [massApp, hg, ih, massCons]; ring
  have totNN : ∀ L : Particles X, (∀ p ∈ L, 0 ≤ p.2) → 0 ≤ total L := by
    intro L
    induction L with
    | nil => intro _; simp [totNil]
    | cons p L ih =>
      intro hL
      rw [totCons]
      have := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
      linarith [hL p List.mem_cons_self]
  have massNN : ∀ (L : Particles X) x, (∀ p ∈ L, 0 ≤ p.2) → 0 ≤ mass L x := by
    intro L x
    induction L with
    | nil => intro _; simp [massNil]
    | cons p L ih =>
      intro hL
      rw [massCons]
      have := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
      have hp := hL p List.mem_cons_self
      split_ifs <;> linarith
  have totPos : ∀ L : Particles X, (∀ p ∈ L, 0 ≤ p.2) → (0 < total L ↔ ∃ p ∈ L, 0 < p.2) := by
    intro L
    induction L with
    | nil => intro _; simp [totNil]
    | cons p L ih =>
      intro hL
      have hL' : ∀ q ∈ L, 0 ≤ q.2 := fun q hq => hL q (List.mem_cons_of_mem _ hq)
      have hp := hL p List.mem_cons_self
      have hnn := totNN L hL'
      rw [totCons]
      constructor
      · intro h
        by_cases h0 : 0 < p.2
        · exact ⟨p, List.mem_cons_self, h0⟩
        · obtain ⟨q, hq, hq0⟩ := (ih hL').mp (by linarith)
          exact ⟨q, List.mem_cons_of_mem _ hq, hq0⟩
      · rintro ⟨q, hq, hq0⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · linarith
        · have := (ih hL').mpr ⟨q, hq, hq0⟩; linarith
  have massPos : ∀ (L : Particles X) x, (∀ p ∈ L, 0 ≤ p.2) →
      (0 < mass L x ↔ ∃ p ∈ L, p.1 = x ∧ 0 < p.2) := by
    intro L x
    induction L with
    | nil => intro _; simp [massNil]
    | cons p L ih =>
      intro hL
      have hL' : ∀ q ∈ L, 0 ≤ q.2 := fun q hq => hL q (List.mem_cons_of_mem _ hq)
      have hp := hL p List.mem_cons_self
      have hnn := massNN L x hL'
      rw [massCons]
      constructor
      · intro h
        by_cases h0 : p.1 = x ∧ 0 < p.2
        · exact ⟨p, List.mem_cons_self, h0⟩
        · have : 0 < mass L x := by
            by_cases hpx : p.1 = x
            · rw [if_pos hpx] at h
              have : ¬ 0 < p.2 := fun h' => h0 ⟨hpx, h'⟩
              linarith
            · rw [if_neg hpx] at h; linarith
          obtain ⟨q, hq, hq0⟩ := (ih hL').mp this
          exact ⟨q, List.mem_cons_of_mem _ hq, hq0⟩
      · rintro ⟨q, hq, hqx, hq0⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · rw [if_pos hqx]; linarith
        · have := (ih hL').mpr ⟨q, hq, hqx, hq0⟩
          split_ifs <;> linarith
  have memR : ∀ r ∈ matchParticles P Q, ∃ p ∈ P, ∃ q ∈ Q, q.1 = p.1 ∧ r = (p.1, p.2 * q.2) := by
    intro r hr
    simp only [matchParticles, List.mem_flatMap, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at hr
    obtain ⟨p, hp, q, ⟨hq, hqp⟩, rfl⟩ := hr
    exact ⟨p, hp, q, hq, hqp, rfl⟩
  have hRnn : ∀ r ∈ matchParticles P Q, 0 ≤ r.2 := by
    intro r hr
    obtain ⟨p, hp, q, hq, _, rfl⟩ := memR r hr
    exact mul_nonneg (hP p hp) (hQ q hq)
  have mapTot : ∀ (L : Particles X) (c : ℝ),
      total (L.map fun p => (p.1, p.2 / c)) = total L / c := by
    intro L c
    induction L with
    | nil => simp [totNil]
    | cons p L ih => rw [List.map_cons, totCons, ih, totCons, add_div]
  have mapMass : ∀ (L : Particles X) (c : ℝ) x,
      mass (L.map fun p => (p.1, p.2 / c)) x = mass L x / c := by
    intro L c x
    induction L with
    | nil => simp [massNil]
    | cons p L ih =>
      rw [List.map_cons, massCons, ih, massCons]
      dsimp only
      split_ifs <;> ring
  intro R
  refine ⟨fun x => hR P x, ?_, ?_⟩
  · rw [totPos R hRnn]
    constructor
    · rintro ⟨r, hr, hr0⟩
      obtain ⟨p, hp, q, hq, hqp, rfl⟩ := memR r hr
      have hp0 : 0 < p.2 := lt_of_le_of_ne (hP p hp) (fun h => by
        rw [← h, zero_mul] at hr0; exact lt_irrefl _ hr0)
      have hq0 : 0 < q.2 := lt_of_le_of_ne (hQ q hq) (fun h => by
        rw [← h, mul_zero] at hr0; exact lt_irrefl _ hr0)
      exact ⟨p.1, (massPos P p.1 hP).mpr ⟨p, hp, rfl, hp0⟩,
        (massPos Q p.1 hQ).mpr ⟨q, hq, hqp, hq0⟩⟩
    · rintro ⟨x, hPx, hQx⟩
      have hm : 0 < mass R x := by
        show 0 < mass (matchParticles P Q) x
        rw [hR P x]; exact mul_pos hPx hQx
      obtain ⟨r, hr, _, hr0⟩ := (massPos R x hRnn).mp hm
      exact ⟨r, hr, hr0⟩
  · intro hpos
    constructor
    · unfold OMA.S_mo_64349.normalize
      rw [mapTot, div_self hpos.ne']
    · intro x
      unfold OMA.S_mo_64349.normalize
      rw [mapMass]
      show mass (matchParticles P Q) x / total R = _
      rw [hR P x]
