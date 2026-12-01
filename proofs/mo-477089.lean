import OMAStatements.S_mo_477089
import Mathlib

open OMA.S_mo_477089 in
theorem OMA.solution : type_of% @OMA.S_mo_477089.main := by
  have gen : ∀ (n : ℕ) (f : ℤ × ℤ →+ ZMod n) (S : Finset (ℤ × ℤ)),
      (∀ r : ZMod n, ∃ c ∈ S, f c = r) → (∀ c ∈ S, ∀ c' ∈ S, f c = f c' → c = c') →
      ∀ z : ℤ × ℤ, ∃! q : (ℤ × ℤ) × (ℤ × ℤ), q.1 ∈ f.ker ∧ q.2 ∈ S ∧ q.1 + q.2 = z := by
    intro n f S hsurj hinj z
    obtain ⟨c, hcS, hcf⟩ := hsurj (f z)
    refine ⟨(z - c, c), ⟨?_, hcS, by simp⟩, ?_⟩
    · rw [AddMonoidHom.mem_ker, map_sub, hcf, sub_self]
    · rintro ⟨l, c'⟩ ⟨hl, hc', hsum⟩
      rw [AddMonoidHom.mem_ker] at hl
      have hfc : f c' = f c := by rw [hcf, ← hsum, map_add, hl, zero_add]
      have := hinj c' hc' c hcS hfc
      subst this
      simp only [Prod.mk.injEq, and_true]
      rw [← hsum]; abel
  let f5 : ℤ × ℤ →+ ZMod 5 :=
    AddMonoidHom.mk' (fun p => ((p.1 + 2 * p.2 : ℤ) : ZMod 5))
      (by intro a b; simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring)
  let f7 : ℤ × ℤ →+ ZMod 7 :=
    AddMonoidHom.mk' (fun p => ((p.1 + 2 * p.2 : ℤ) : ZMod 7))
      (by intro a b; simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring)
  refine ⟨⟨f5.ker, gen 5 f5 plus ?_ ?_⟩, ⟨f7.ker, gen 7 f7 rosette ?_ ?_⟩⟩
  · simp only [plus, f5, AddMonoidHom.mk'_apply]; decide
  · simp only [plus, f5, AddMonoidHom.mk'_apply]; decide
  · simp only [rosette, f7, AddMonoidHom.mk'_apply]; decide
  · simp only [rosette, f7, AddMonoidHom.mk'_apply]; decide
