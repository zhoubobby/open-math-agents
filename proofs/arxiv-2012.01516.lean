import OMAStatements.S_arxiv_2012_01516
import Mathlib

open OMA.S_arxiv_2012_01516 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2012_01516.main := by
  have hle_of_sub : ∀ {m : ℕ} (f g : (Fin m → Bool) → Bool), truthSet f ⊆ truthSet g →
      ∀ x, f x ≤ g x := by
    intro m f g h x
    cases hfx : f x
    · exact Bool.false_le _
    · have := h (show x ∈ truthSet f from hfx)
      rw [show g x = true from this]
  have p1 : ∀ (n : ℕ) (i : Fin (n + 1)) (f : (Fin (n + 1) → Bool) → Bool), Monotone f →
      col i (truthSet f ∩ floor i) ⊆ col i (truthSet f ∩ ceiling i) := by
    intro n i f hf
    rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
    refine ⟨Function.update y i true, ⟨?_, ?_⟩, ?_⟩
    · have hle : y ≤ Function.update y i true := by
        intro j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      have := hf hle
      show f (Function.update y i true) = true
      have hy : f y = true := hy1
      rw [hy] at this
      exact top_unique this
    · show Function.update y i true i = true
      simp
    · exact Fin.removeNth_update i true y
  refine ⟨p1, ?_, ?_, ?_, ?_⟩
  · intro n i f g _ _ hfg
    constructor
    · exact Set.image_mono (Set.inter_subset_inter_left _ hfg)
    · exact Set.image_mono (Set.inter_subset_inter_left _ hfg)
  · intro n i f g _ hg hfg
    exact (Set.image_mono (Set.inter_subset_inter_left _ hfg)).trans (p1 n i g hg)
  · intro n f g hf hg hfg y z hyz
    have hinit : Fin.init y ≤ Fin.init z := fun j => hyz _
    have hlast := hyz (Fin.last n)
    simp only [eta]
    by_cases hz : z (Fin.last n) = true
    · by_cases hy : y (Fin.last n) = true
      · rw [if_pos hy, if_pos hz]; exact hg hinit
      · rw [if_neg hy, if_pos hz]; exact (hf hinit).trans (hle_of_sub f g hfg _)
    · have hy : ¬ y (Fin.last n) = true := by
        intro hy; rw [hy] at hlast; exact hz (top_unique hlast)
      rw [if_neg hy, if_neg hz]; exact hf hinit
  · intro n h hh
    have hsnoc : ∀ b : Bool, Monotone (fun x : Fin n → Bool => h (Fin.snoc x b)) := by
      intro b x x' hx
      apply hh
      intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp
      · simp only [Fin.snoc_castSucc]; exact hx j
    refine ⟨(fun x => h (Fin.snoc x false), fun x => h (Fin.snoc x true)),
      ⟨hsnoc false, hsnoc true, ?_, ?_⟩, ?_⟩
    · intro x hx
      have hle : (Fin.snoc x false : Fin (n + 1) → Bool) ≤ Fin.snoc x true := by
        intro j
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp
        · simp
      have := hh hle
      show h (Fin.snoc x true) = true
      have hx' : h (Fin.snoc x false) = true := hx
      rw [hx'] at this
      exact top_unique this
    · funext y
      simp only [eta]
      by_cases hy : y (Fin.last n) = true
      · rw [if_pos hy]
        conv_rhs => rw [← Fin.snoc_init_self y]
        rw [hy]
      · rw [if_neg hy]
        conv_rhs => rw [← Fin.snoc_init_self y]
        rw [Bool.eq_false_iff.mpr hy]
    · rintro ⟨q1, q2⟩ ⟨-, -, -, hq⟩
      subst hq
      ext x
      · simp [eta, Fin.init_snoc, Fin.snoc_last]
      · simp [eta, Fin.init_snoc, Fin.snoc_last]
