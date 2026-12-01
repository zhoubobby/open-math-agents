import OMAStatements.S_mo_168967
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168967.main) := by
  intro h
  let p : (ZMod 2 × ZMod 2) →* ZMod 2 :=
    { toFun := fun x => x.1 * x.2
      map_one' := by decide
      map_mul' := fun x y => by simp only [Prod.fst_mul, Prod.snd_mul]; ring }
  let s : ZMod 2 →* (ZMod 2 × ZMod 2) := (MonoidHom.id (ZMod 2)).prod (MonoidHom.id (ZMod 2))
  have hps : p.comp s = MonoidHom.id (ZMod 2) := by
    ext n
    show n * n = n
    revert n; decide
  obtain ⟨e⟩ := h (ZMod 2 × ZMod 2) (ZMod 2) p s hps
  have hsub : Subsingleton (MonoidHom.mker p) := by
    constructor
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    rw [MonoidHom.mem_mker] at hx hy
    have key : ∀ z : ZMod 2 × ZMod 2, z.1 * z.2 = 1 → z = (1, 1) := by decide
    exact Subtype.ext ((key x hx).trans (key y hy).symm)
  have h1 := Nat.card_congr e
  simp only [Nat.card_prod, Nat.card_zmod] at h1
  have h2 : Nat.card (MonoidHom.mker p) ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr hsub
  omega
