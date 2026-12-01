import OMAStatements.S_mo_257424
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_257424.main := by
  intro R _ _ _ a b c f g hfg
  have hN : IsNoetherianRing R := inferInstance
  have hfin : Module.length R R ≠ ⊤ := Module.length_ne_top
  have hpos : 0 < Module.length R R := Module.length_pos
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin
  have hk1 : 0 < k := by
    rw [← hk] at hpos; exact_mod_cast hpos
  have hlen : ∀ n : ℕ, Module.length R (Fin n → R) = (n * k : ℕ) := by
    intro n
    rw [Module.length_pi_of_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← hk, nsmul_eq_mul]
    push_cast; ring
  -- 0 → ker g → R^b → range g → 0
  have hex : Function.Exact (LinearMap.ker g).subtype g.rangeRestrict :=
    LinearMap.exact_iff.mpr (by rw [LinearMap.ker_rangeRestrict, Submodule.range_subtype])
  have hsplit := Module.length_eq_add_of_exact (LinearMap.ker g).subtype g.rangeRestrict
    (Submodule.injective_subtype _) g.surjective_rangeRestrict hex
  have hker : LinearMap.ker g = LinearMap.range f := (LinearMap.exact_iff.mp hfg)
  have h1 : Module.length R (LinearMap.ker g) ≤ Module.length R (Fin a → R) := by
    rw [hker]
    exact Module.length_le_of_surjective f.rangeRestrict f.surjective_rangeRestrict
  have h2 : Module.length R (LinearMap.range g) ≤ Module.length R (Fin c → R) :=
    Module.length_le_of_injective (LinearMap.range g).subtype (Submodule.injective_subtype _)
  rw [hlen b] at hsplit
  rw [hlen a] at h1
  rw [hlen c] at h2
  have : ((b * k : ℕ) : ℕ∞) ≤ ((a * k + c * k : ℕ) : ℕ∞) := by
    rw [hsplit]; push_cast; exact add_le_add h1 h2
  have h3 : b * k ≤ a * k + c * k := by exact_mod_cast this
  have h4 : b * k ≤ (a + c) * k := by rw [add_mul]; exact h3
  exact Nat.le_of_mul_le_mul_right h4 hk1
