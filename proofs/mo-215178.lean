import OMAStatements.S_mo_215178
import Mathlib

open OMA.S_mo_215178 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_215178.main := by
  intro hT1
  let f : Simplex → Prop := fun x => x.1 = 0
  have hf : ∀ x y : Simplex, RelationOnSimplex x y → f x = f y := by
    intro x y h
    simp only [RelationOnSimplex] at h
    subst h
    simp only [f, half]
    apply propext
    constructor <;> intro h <;> linarith
  let F : Coequalizer → Prop := Quot.lift f hf
  let p : ℕ → Simplex := fun k => ⟨(1 / 2 : ℝ) ^ k, by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  let one : Simplex := ⟨1, by norm_num, le_rfl⟩
  let zero : Simplex := ⟨0, le_rfl, by norm_num⟩
  have hp : ∀ k, Quot.mk RelationOnSimplex (p k) = Quot.mk RelationOnSimplex one := by
    intro k
    induction k with
    | zero =>
      congr 1
    | succ k ih =>
      rw [← ih]
      symm
      apply Quot.sound
      show half (p k) = p (k + 1)
      apply Subtype.ext
      simp only [half, p]
      ring
  have hcl : IsClosed {x : Simplex | Quot.mk RelationOnSimplex x = Quot.mk RelationOnSimplex one} :=
    (isClosed_singleton (x := Quot.mk RelationOnSimplex one)).preimage continuous_quot_mk
  have hlim : Tendsto p atTop (𝓝 zero) := by
    rw [tendsto_subtype_rng]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hz := hcl.mem_of_tendsto hlim (Eventually.of_forall hp)
  have h1 : F (Quot.mk RelationOnSimplex zero) = F (Quot.mk RelationOnSimplex one) := by
    rw [show Quot.mk RelationOnSimplex zero = Quot.mk RelationOnSimplex one from hz]
  have h2 : F (Quot.mk RelationOnSimplex zero) := by
    show zero.1 = 0
    rfl
  rw [h1] at h2
  have : (1 : ℝ) = 0 := h2
  norm_num at this
