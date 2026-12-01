import OMAStatements.S_mo_40994
import Mathlib

/-- On a finite poset an order-reversing bijection `a` has an order-reversing inverse (`a ∘ a` is a monotone
permutation, and a power of it is its inverse). So `a` maps lower sets to upper sets, `I ↦ (a '' I)ᶜ` is well defined,
reverses inclusion, and `J ↦ a ⁻¹' Jᶜ` is its inverse. -/
theorem OMA.solution : type_of% @OMA.S_mo_40994.main := by
  intro P _ _ a hbij hanti
  obtain ⟨m, hm⟩ : ∃ m : Equiv.Perm P, ∀ x, m x = a (a x) :=
    ⟨(Equiv.ofBijective a hbij) * (Equiv.ofBijective a hbij), fun x => rfl⟩
  have hmono : Monotone ⇑m := by
    intro x y h
    rw [hm, hm]
    exact hanti (hanti h)
  have hinv : ∀ x y, a x ≤ a y → y ≤ x := by
    intro x y hxy
    have h1 : m y ≤ m x := by
      rw [hm, hm]
      exact hanti hxy
    have hfin : IsOfFinOrder m := isOfFinOrder_of_finite m
    obtain ⟨k, hk⟩ : ∃ k, orderOf m = k + 1 := ⟨orderOf m - 1, by have := hfin.orderOf_pos; omega⟩
    have hmk : Monotone ⇑(m ^ k) := by
      rw [Equiv.Perm.coe_pow]
      exact hmono.iterate k
    have h2 := hmk h1
    have e : ∀ z, (m ^ k) (m z) = z := by
      intro z
      rw [← Equiv.Perm.mul_apply, ← pow_succ, ← hk, pow_orderOf_eq_one, Equiv.Perm.one_apply]
    rwa [e, e] at h2
  have hup : ∀ I : LowerSet P, IsLowerSet ((a '' (I : Set P))ᶜ) := by
    intro I x y hyx hx hy
    obtain ⟨w, hw, hwy⟩ := hy
    obtain ⟨z, rfl⟩ := hbij.surjective x
    rw [← hwy] at hyx
    exact hx ⟨z, I.lower (hinv w z hyx) hw, rfl⟩
  have hdown : ∀ J : LowerSet P, IsLowerSet (a ⁻¹' ((J : Set P)ᶜ)) := by
    intro J x y hyx hx hy
    exact hx (J.lower (hanti hyx) hy)
  refine ⟨fun I => ⟨(a '' (I : Set P))ᶜ, hup I⟩, fun I => rfl, ⟨?_, ?_⟩, ?_⟩
  · intro I J h
    have h1 : (a '' (I : Set P))ᶜ = (a '' (J : Set P))ᶜ := congrArg (fun K : LowerSet P => (K : Set P)) h
    have h2 : a '' (I : Set P) = a '' (J : Set P) := compl_injective h1
    exact SetLike.coe_injective (Set.image_injective.mpr hbij.injective h2)
  · intro J
    refine ⟨⟨a ⁻¹' ((J : Set P)ᶜ), hdown J⟩, SetLike.coe_injective ?_⟩
    show (a '' (a ⁻¹' ((J : Set P)ᶜ)))ᶜ = (J : Set P)
    rw [Set.image_preimage_eq _ hbij.surjective, compl_compl]
  · intro I J h
    show (a '' (J : Set P))ᶜ ⊆ (a '' (I : Set P))ᶜ
    exact Set.compl_subset_compl.mpr (Set.image_mono h)
