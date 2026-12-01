import OMAStatements.S_mo_122546
import Mathlib

open OMA.S_mo_122546 in
theorem OMA.solution : type_of% @OMA.S_mo_122546.main := by
  let A : NFA Unit Unit := { step := fun _ _ => Set.univ, start := Set.univ, accept := Set.univ }
  let B : NFA Unit Bool :=
    { step := fun q _ => if q = false then Set.univ else ∅
      start := Set.univ
      accept := {true} }
  refine ⟨Unit, Unit, Bool, inferInstance, inferInstance, inferInstance, A, B, ?_, ?_⟩
  · intro x _
    have key : ∀ (x : List Unit) (S : Set Bool), false ∈ S → true ∈ S →
        true ∈ B.evalFrom S x ∧ false ∈ B.evalFrom S x := by
      intro x
      induction x with
      | nil => intro S hf ht; rw [NFA.evalFrom_nil]; exact ⟨ht, hf⟩
      | cons a x ih =>
        intro S hf ht
        rw [NFA.evalFrom_cons]
        apply ih
        · rw [NFA.mem_stepSet]; exact ⟨false, hf, by simp [B]⟩
        · rw [NFA.mem_stepSet]; exact ⟨false, hf, by simp [B]⟩
    show x ∈ B.acceptsFrom B.start
    rw [NFA.mem_acceptsFrom]
    exact ⟨true, rfl, (key x Set.univ (Set.mem_univ _) (Set.mem_univ _)).1⟩
  · intro h
    have hA : BuchiAccepts A (fun _ => ()) :=
      ⟨fun _ => (), Set.mem_univ _, fun _ => Set.mem_univ _, fun N => ⟨N, le_rfl, Set.mem_univ _⟩⟩
    obtain ⟨r, -, hr, hacc⟩ := h _ hA
    have hfalse : ∀ n, r n = false := by
      intro n
      by_contra hne
      have := hr n
      simp only [B] at this
      rw [if_neg hne] at this
      exact this
    obtain ⟨n, -, hn⟩ := hacc 0
    simp only [B, Set.mem_singleton_iff] at hn
    rw [hfalse n] at hn
    exact Bool.false_ne_true hn
