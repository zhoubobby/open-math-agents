import OMAStatements.S_mo_117877
import Mathlib

open OMA.S_mo_117877

theorem OMA.solution : type_of% @OMA.S_mo_117877.main := by
  intro n hn
  classical
  -- boundedness and nonemptiness of the defining sets
  have bddMod : ∀ N : ℕ, NeZero N →
      BddAbove {k : ℕ | ∃ S : Finset (ZMod N), APFreeMod N S ∧ S.card = k} := by
    intro N _
    refine ⟨Fintype.card (ZMod N), ?_⟩
    rintro k ⟨S, -, rfl⟩
    exact Finset.card_le_univ S
  have bddNat : BddAbove {k : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ APFreeNat S ∧ S.card = k} := by
    refine ⟨n, ?_⟩
    rintro k ⟨S, hS, -, rfl⟩
    have := Finset.card_le_card hS
    simpa using this
  have neMod : ∀ N : ℕ,
      ({k : ℕ | ∃ S : Finset (ZMod N), APFreeMod N S ∧ S.card = k}).Nonempty :=
    fun N => ⟨0, ∅, by simp [APFreeMod], rfl⟩
  have : NeZero n := ⟨by omega⟩
  have : NeZero (2 * n) := ⟨by omega⟩
  constructor
  · apply csSup_le (neMod n)
    rintro k ⟨S, hS, rfl⟩
    apply le_csSup bddNat
    refine ⟨S.image (fun a => a.val + 1), ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_image] at hx
      obtain ⟨a, -, rfl⟩ := hx
      simp only [Finset.mem_Icc]
      exact ⟨by omega, by have := ZMod.val_lt a; omega⟩
    · intro x hx y hy z hz hxy hxz hyz hsum
      simp only [Finset.mem_image] at hx hy hz
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      obtain ⟨c, hc, rfl⟩ := hz
      have hab : a ≠ b := fun h => hxy (by rw [h])
      have hac : a ≠ c := fun h => hxz (by rw [h])
      have hbc : b ≠ c := fun h => hyz (by rw [h])
      apply hS a ha b hb c hc hab hac hbc
      have e : a.val + b.val = 2 * c.val := by omega
      have := congrArg (Nat.cast : ℕ → ZMod n) e
      push_cast at this
      rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
    · rw [Finset.card_image_of_injective]
      intro a b h
      exact ZMod.val_injective n (by simpa using h)
  · refine csSup_le ⟨0, ∅, by simp, by simp [APFreeNat], rfl⟩ ?_
    rintro k ⟨S, hS, hA, rfl⟩
    apply le_csSup (bddMod (2 * n) inferInstance)
    have hmem : ∀ a ∈ S, 1 ≤ a ∧ a ≤ n := fun a ha => by
      have := hS ha; simpa using this
    refine ⟨S.image (fun a : ℕ => (a : ZMod (2 * n))), ?_, ?_⟩
    · intro x hx y hy z hz hxy hxz hyz hsum
      simp only [Finset.mem_image] at hx hy hz
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      obtain ⟨c, hc, rfl⟩ := hz
      have hab : a ≠ b := fun h => hxy (by rw [h])
      have hac : a ≠ c := fun h => hxz (by rw [h])
      have hbc : b ≠ c := fun h => hyz (by rw [h])
      apply hA a ha b hb c hc hab hac hbc
      have h1 : (((a : ℤ) + b - 2 * c : ℤ) : ZMod (2 * n)) = 0 := by
        push_cast; rw [hsum]; ring
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
      have ha' := hmem a ha
      have hb' := hmem b hb
      have hc' := hmem c hc
      have h2 : |(a : ℤ) + b - 2 * c| < ((2 * n : ℕ) : ℤ) := by
        rw [abs_lt]; push_cast; constructor <;> omega
      have := Int.eq_zero_of_abs_lt_dvd h1 h2
      omega
    · rw [Finset.card_image_of_injOn]
      intro a ha b hb h
      simp only at h
      rw [ZMod.natCast_eq_natCast_iff'] at h
      have ha' := hmem a ha
      have hb' := hmem b hb
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
