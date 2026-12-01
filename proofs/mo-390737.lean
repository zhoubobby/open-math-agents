import OMAStatements.S_mo_390737
import Mathlib

open OMA.S_mo_390737 in
theorem OMA.solution : type_of% @OMA.S_mo_390737.main := by
  have build : ∀ (G : Type) [Group G] (M : Set G), (1 : G) ∈ M →
      (∀ a ∈ M, ∀ b ∈ M, a * b ∈ M) →
      ∃ (T : Type) (_ : TopologicalSpace T) (_ : MulAction G T),
        Admissible G T ∧ ∃ S : Set T, mapsInto (G := G) S = M := by
    intro G _ M h1 hmul
    let tG : TopologicalSpace G := ⊥
    have : DiscreteTopology G := ⟨rfl⟩
    let act : MulAction G (G × ℝ) :=
      { smul := fun g p => (g * p.1, p.2)
        one_smul := fun p => by show ((1 : G) * p.1, p.2) = p; simp
        mul_smul := fun g h p => by
          show ((g * h) * p.1, p.2) = (g * (h * p.1), p.2)
          rw [mul_assoc] }
    refine ⟨G × ℝ, inferInstance, act, ⟨fun g => ?_, ?_⟩, M ×ˢ Set.univ, ?_⟩
    · show Continuous fun p : G × ℝ => (g * p.1, p.2)
      exact (continuous_of_discreteTopology.comp continuous_fst).prodMk continuous_snd
    · refine ⟨Set.univ ×ˢ Set.Ioi 0, isOpen_univ.prod isOpen_Ioi, ?_⟩
      rw [closure_prod_eq, closure_univ, closure_Ioi]
      intro hopen
      rcases (isOpen_prod_iff'.mp hopen) with ⟨-, h2⟩ | h | h
      · have hc : IsClopen (Set.Ici (0 : ℝ)) := ⟨isClosed_Ici, h2⟩
        rcases isClopen_iff.mp hc with h | h
        · have : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_refl (0 : ℝ)
          rw [h] at this; exact this
        · have : (-1 : ℝ) ∈ Set.Ici (0 : ℝ) := h ▸ Set.mem_univ _
          norm_num at this
      · exact Set.univ_nonempty.ne_empty h
      · exact Set.nonempty_Ici.ne_empty h
    · ext g
      constructor
      · intro hg
        have := hg (1, 0) ⟨h1, Set.mem_univ _⟩
        change (g * 1, (0 : ℝ)) ∈ M ×ˢ Set.univ at this
        simpa using this.1
      · intro hg p hp
        exact ⟨hmul g hg p.1 hp.1, Set.mem_univ _⟩
  refine ⟨fun G _ _ M => ⟨?_, fun ⟨h1, hm⟩ => build G M h1 hm⟩, ?_, ?_⟩
  · rintro ⟨T, _, _, -, S, rfl⟩
    refine ⟨fun x hx => by rwa [one_smul], fun a ha b hb x hx => ?_⟩
    rw [mul_smul]
    exact ha _ (hb x hx)
  · rw [Group.fg_iff]
    refine ⟨{Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1)}, ?_, by simp⟩
    rw [eq_top_iff]
    intro g _
    have hg : g = Multiplicative.ofAdd (1, 0) ^ (Multiplicative.toAdd g).1 *
        Multiplicative.ofAdd (0, 1) ^ (Multiplicative.toAdd g).2 := by
      apply Multiplicative.toAdd.injective
      simp only [toAdd_mul, toAdd_zpow, toAdd_ofAdd]
      ext <;> simp
    rw [hg]
    exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _)
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _)
  · let M : Set (Multiplicative (ℤ × ℤ)) := {g | 0 < (Multiplicative.toAdd g).2 ∨
      ((Multiplicative.toAdd g).2 = 0 ∧ 0 ≤ (Multiplicative.toAdd g).1)}
    have hM1 : (1 : Multiplicative (ℤ × ℤ)) ∈ M := Or.inr ⟨rfl, le_rfl⟩
    have hMm : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M := by
      intro a ha b hb
      simp only [M, Set.mem_ofPred_eq, toAdd_mul, Prod.fst_add, Prod.snd_add] at ha hb ⊢
      omega
    obtain ⟨T, tT, act, hadm, S, hS⟩ := build _ M hM1 hMm
    refine ⟨T, tT, act, hadm, S, ?_⟩
    rintro ⟨F, hF⟩
    rw [hS] at hF
    let C : ℤ := ∑ f ∈ F, |(Multiplicative.toAdd f).1|
    let N : Submonoid (Multiplicative (ℤ × ℤ)) :=
      { carrier := {g | 0 ≤ (Multiplicative.toAdd g).1 + C * (Multiplicative.toAdd g).2 ∧
          0 ≤ (Multiplicative.toAdd g).2}
        mul_mem' := by
          intro a b ha hb
          simp only [Set.mem_ofPred_eq, toAdd_mul, Prod.fst_add, Prod.snd_add] at ha hb ⊢
          constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]
        one_mem' := by simp }
    have hFN : (F : Set (Multiplicative (ℤ × ℤ))) ⊆ N := by
      intro f hf
      have hfM : f ∈ M := hF ▸ Submonoid.subset_closure hf
      have hC : |(Multiplicative.toAdd f).1| ≤ C :=
        Finset.single_le_sum (f := fun f => |(Multiplicative.toAdd f).1|)
          (fun _ _ => abs_nonneg _) hf
      have habs := neg_abs_le (Multiplicative.toAdd f).1
      simp only [M, Set.mem_ofPred_eq] at hfM
      show 0 ≤ (Multiplicative.toAdd f).1 + C * (Multiplicative.toAdd f).2 ∧
        0 ≤ (Multiplicative.toAdd f).2
      rcases hfM with h | ⟨h0, h1⟩
      · constructor
        · nlinarith [abs_nonneg (Multiplicative.toAdd f).1]
        · omega
      · rw [h0]; constructor <;> simp [h1]
    have hle := Submonoid.closure_le.mpr hFN
    have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hg0 : Multiplicative.ofAdd ((-(C + 1), 1) : ℤ × ℤ) ∈ M := Or.inl (by simp)
    rw [← hF] at hg0
    have := hle hg0
    change 0 ≤ (-(C + 1)) + C * 1 ∧ (0 : ℤ) ≤ 1 at this
    omega
