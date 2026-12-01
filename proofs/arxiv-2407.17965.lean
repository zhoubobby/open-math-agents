import OMAStatements.S_arxiv_2407_17965
import Mathlib

open OMA.S_arxiv_2407_17965 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_17965.main := by
  intro P _ _ S
  set C : Set P := {x | ∃ a ∈ S, ∃ b ∈ S, a ≤ x ∧ x ≤ b} with hC
  have hCconn : C.OrdConnected := by
    constructor
    rintro x ⟨a, ha, b, hb, hax, hxb⟩ y ⟨a', ha', b', hb', hay, hyb⟩ z ⟨hxz, hzy⟩
    exact ⟨a, ha, b', hb', le_trans hax hxz, le_trans hzy hyb⟩
  have hSC : S ⊆ C := fun x hx => ⟨x, hx, x, hx, le_rfl, le_rfl⟩
  have hhullC : hull S ⊆ C := Set.sInter_subset_of_mem ⟨hSC, hCconn⟩
  have hShull : S ⊆ hull S := Set.subset_sInter (fun T hT => hT.1)
  refine ⟨?_, ?_⟩
  · rintro ⟨m, hm, huniq⟩
    have hbelow : ∀ b ∈ S, b ≤ m := by
      intro b hb
      obtain ⟨b', hbb', hb'⟩ := Finite.exists_le_maximal (p := (· ∈ S)) hb
      rw [huniq b' hb'] at hbb'
      exact hbb'
    have hall : ∀ x ∈ hull S, x ≤ m := by
      intro x hx
      obtain ⟨a, ha, b, hb, hax, hxb⟩ := hhullC hx
      exact le_trans hxb (hbelow b hb)
    have hmax : Maximal (· ∈ hull S) m := ⟨hShull hm.1, fun y hy _ => hall y hy⟩
    refine ⟨m, hmax, fun m' hm' => ?_⟩
    exact le_antisymm (hall m' hm'.1) (hm'.2 (hShull hm.1) (hall m' hm'.1))
  · rintro ⟨m, hm, huniq⟩
    have habove : ∀ b ∈ S, m ≤ b := by
      intro b hb
      obtain ⟨b', hbb', hb'⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ S) b hb
      rw [huniq b' hb'] at hbb'
      exact hbb'
    have hall : ∀ x ∈ hull S, m ≤ x := by
      intro x hx
      obtain ⟨a, ha, b, hb, hax, hxb⟩ := hhullC hx
      exact le_trans (habove a ha) hax
    have hmin : Minimal (· ∈ hull S) m := ⟨hShull hm.1, fun y hy _ => hall y hy⟩
    refine ⟨m, hmin, fun m' hm' => ?_⟩
    exact le_antisymm (hm'.2 (hShull hm.1) (hall m' hm'.1)) (hall m' hm'.1)
