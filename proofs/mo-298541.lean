import OMAStatements.S_mo_298541
import Mathlib

open OMA.S_mo_298541 in
theorem OMA.solution : type_of% @OMA.S_mo_298541.main := by
  classical
  intro n reverse
  set t := twist n reverse with htdef
  have ht : t * t = 1 := by
    rw [htdef]
    cases reverse
    · simp [twist]
    · ext i
      simp [twist, Fin.rev_rev]
  have htinv : t⁻¹ = t := by
    rw [inv_eq_iff_mul_eq_one, ht]
  -- involution graph
  let M : (z : Equiv.Perm (Fin n)) → z * z = 1 → SimpleGraph (Fin n) := fun z hz =>
    { Adj := fun i j => i ≠ j ∧ z i = j
      symm := ⟨fun i j h => ⟨h.1.symm, by
        rw [← h.2, ← Equiv.Perm.mul_apply, hz, Equiv.Perm.one_apply]⟩⟩
      loopless := ⟨fun i h => h.1 rfl⟩ }
  have hyy : ∀ y : Twisted n reverse, y.val * t * (y.val * t) = 1 := by
    intro y
    have hy := y.2
    calc y.val * t * (y.val * t) = y.val * (t * y.val * t) := by simp only [mul_assoc]
      _ = 1 := by rw [← hy, mul_inv_cancel]
  let fG : Matching n → Fin n → Fin n := fun G i =>
    if h : ∃ j, G.val.Adj i j then h.choose else i
  have hf1 : ∀ (G : Matching n) i j, G.val.Adj i j → fG G i = j := by
    intro G i j h
    simp only [fG]
    rw [dif_pos ⟨j, h⟩]
    exact G.2 (Exists.choose_spec ⟨j, h⟩ : G.val.Adj i _) h
  have hf2 : ∀ (G : Matching n) i, (¬ ∃ j, G.val.Adj i j) → fG G i = i := by
    intro G i h
    simp only [fG]
    rw [dif_neg h]
  have hfinv : ∀ G : Matching n, Function.Involutive (fG G) := by
    intro G i
    by_cases h : ∃ j, G.val.Adj i j
    · obtain ⟨j, hj⟩ := h
      rw [hf1 G i j hj, hf1 G j i hj.symm]
    · rw [hf2 G i h, hf2 G i h]
  have hadj : ∀ (G : Matching n) i j, (i ≠ j ∧ fG G i = j) ↔ G.val.Adj i j := by
    intro G i j
    constructor
    · rintro ⟨hij, hf⟩
      by_cases h : ∃ j', G.val.Adj i j'
      · obtain ⟨j', hj'⟩ := h
        rw [hf1 G i j' hj'] at hf
        rw [← hf]
        exact hj'
      · rw [hf2 G i h] at hf
        exact absurd hf hij
    · intro h
      exact ⟨G.val.ne_of_adj h, hf1 G i j h⟩
  have hFF : ∀ G : Matching n, (hfinv G).toPerm * (hfinv G).toPerm = 1 := by
    intro G
    ext i
    simp [hfinv G i]
  refine ⟨{ toFun := fun y => ⟨M (y.val * t) (hyy y), fun i j k h1 h2 => h1.2.symm.trans h2.2⟩,
            invFun := fun G => ⟨(hfinv G).toPerm * t, ?_⟩,
            left_inv := ?_, right_inv := ?_ }, fun y i j => Iff.rfl⟩
  · have hF := hFF G
    have hFinv : ((hfinv G).toPerm)⁻¹ = (hfinv G).toPerm := by
      rw [inv_eq_iff_mul_eq_one, hF]
    rw [mul_inv_rev, htinv, hFinv]
    calc t * (hfinv G).toPerm = t * (hfinv G).toPerm * (t * t) := by rw [ht, mul_one]
      _ = t * ((hfinv G).toPerm * t) * t := by simp only [mul_assoc]
  · intro y
    apply Subtype.ext
    have hz : ∀ i, fG ⟨M (y.val * t) (hyy y), fun i j k h1 h2 => h1.2.symm.trans h2.2⟩ i =
        (y.val * t) i := by
      intro i
      by_cases h : (y.val * t) i = i
      · refine (hf2 _ i ?_).trans h.symm
        rintro ⟨j, hj⟩
        exact hj.1 (h.symm.trans hj.2)
      · exact hf1 _ i _ ⟨fun e => h e.symm, rfl⟩
    show (Function.Involutive.toPerm _ _) * t = y.val
    have : Function.Involutive.toPerm _ (hfinv ⟨M (y.val * t) (hyy y),
        fun i j k h1 h2 => h1.2.symm.trans h2.2⟩) = y.val * t := by
      ext i
      simp only [Function.Involutive.coe_toPerm]
      rw [hz i]
    rw [this, mul_assoc, ht, mul_one]
  · intro G
    apply Subtype.ext
    ext i j
    show i ≠ j ∧ ((hfinv G).toPerm * t * t) i = j ↔ G.val.Adj i j
    rw [mul_assoc, ht, mul_one]
    simp only [Function.Involutive.coe_toPerm]
    exact hadj G i j
