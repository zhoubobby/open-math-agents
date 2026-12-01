import OMAStatements.S_mo_235694
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235694.main) := by
  intro h
  let up : Set (Multiplicative ℤ) → Prop := fun s => ∀ x y : Multiplicative ℤ,
    Multiplicative.toAdd x ≤ Multiplicative.toAdd y → x ∈ s → y ∈ s
  let t : TopologicalSpace (Multiplicative ℤ) :=
    { IsOpen := up
      isOpen_univ := fun _ _ _ _ => Set.mem_univ _
      isOpen_inter := fun s u hs hu x y hxy hx => ⟨hs x y hxy hx.1, hu x y hxy hx.2⟩
      isOpen_sUnion := fun S hS x y hxy hx => by
        obtain ⟨s, hsS, hxs⟩ := hx
        exact ⟨s, hsS, hS s hsS x y hxy hxs⟩ }
  letI := t
  have hL : ∀ g : Multiplicative ℤ, Continuous fun x => g * x := by
    intro g
    constructor
    intro s hs x y hxy hx
    have : Multiplicative.toAdd (g * x) ≤ Multiplicative.toAdd (g * y) := by
      simp only [toAdd_mul]; linarith
    exact hs _ _ this hx
  have hR : ∀ g : Multiplicative ℤ, Continuous fun x => x * g := by
    intro g
    constructor
    intro s hs x y hxy hx
    have : Multiplicative.toAdd (x * g) ≤ Multiplicative.toAdd (y * g) := by
      simp only [toAdd_mul]; linarith
    exact hs _ _ this hx
  have hinv := (h (Multiplicative ℤ)).1 hL hR
  have hopen : IsOpen {x : Multiplicative ℤ | 0 ≤ Multiplicative.toAdd x} := by
    intro x y hxy hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    linarith
  have hpre := hinv.isOpen_preimage _ hopen
  have h0 : (Multiplicative.ofAdd (0 : ℤ)) ∈
      (fun x : Multiplicative ℤ => x⁻¹) ⁻¹' {x | 0 ≤ Multiplicative.toAdd x} := by
    simp
  have h1 := hpre (Multiplicative.ofAdd (0 : ℤ)) (Multiplicative.ofAdd (1 : ℤ)) (by simp) h0
  simp at h1
