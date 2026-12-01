import OMAStatements.S_arxiv_2308_00226
import Mathlib

open OMA.S_arxiv_2308_00226 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2308_00226.main := by
  intro n T hT v hv π
  have T01 : ∀ a b c, T a b c = T b a c := by
    intro a b c
    have := hT (Equiv.swap 0 1) ![a, b, c]
    simpa [Equiv.swap_apply_of_ne_of_ne] using this.symm
  have T12 : ∀ a b c, T a b c = T a c b := by
    intro a b c
    have := hT (Equiv.swap 1 2) ![a, b, c]
    simpa [Equiv.swap_apply_of_ne_of_ne] using this.symm
  let G : (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) → ℝ :=
    fun f g h => ∑ i, ∑ k, ∑ j, T j i k * f j i * g j k * h i k
  have hE : ∀ f g h : Fin n → Fin n → ℝ, (∀ i k, h i k = h k i) →
      expect n (fun i k => act2 T f g i k * h i k) = (1 / (n : ℝ) ^ 2) * G f g h := by
    intro f g h hh
    unfold expect act2
    congr 1
    have e1 : ∀ i k, (1 / 2 * (∑ j, T j i k * f j i * g j k + ∑ j, T j k i * f j k * g j i)) * h i k =
        1 / 2 * (∑ j, T j i k * f j i * g j k * h i k) +
        1 / 2 * (∑ j, T j k i * f j k * g j i * h k i) := by
      intro i k
      simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · apply Finset.sum_congr rfl; intro j _; ring
      · apply Finset.sum_congr rfl; intro j _; rw [hh i k]; ring
    simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm (f := fun i k => ∑ j, T j k i * f j k * g j i * h k i)]
    simp only [G]
    ring
  have S1 : ∀ f g h : Fin n → Fin n → ℝ, (∀ i k, h i k = h k i) → G f g h = G g f h := by
    intro f g h hh
    simp only [G]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro j _
    rw [T12 j k i, hh k i]; ring
  have S2 : ∀ f g h : Fin n → Fin n → ℝ, (∀ i k, f i k = f k i) → G f g h = G f h g := by
    intro f g h hf
    simp only [G]
    have : ∀ F : Fin n → Fin n → Fin n → ℝ,
        ∑ i, ∑ k, ∑ j, F i k j = ∑ j, ∑ k, ∑ i, F i k j := by
      intro F
      calc ∑ i, ∑ k, ∑ j, F i k j = ∑ i, ∑ j, ∑ k, F i k j := by
            apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
        _ = ∑ j, ∑ i, ∑ k, F i k j := Finset.sum_comm
        _ = ∑ j, ∑ k, ∑ i, F i k j := by
            apply Finset.sum_congr rfl; intro j _; exact Finset.sum_comm
    conv_rhs => rw [this]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro j _
    first
      | (rw [T01 i j k, hf i j]; ring)
      | (rw [T01 j i k, hf j i]; ring)
  rw [hE _ _ _ (hv 2), hE _ _ _ (hv (π 2))]
  congr 1
  have h01 : π 0 ≠ π 1 := π.injective.ne (by decide)
  have h02 : π 0 ≠ π 2 := π.injective.ne (by decide)
  have h12 : π 1 ≠ π 2 := π.injective.ne (by decide)
  generalize π 0 = a at *
  generalize π 1 = b at *
  generalize π 2 = c at *
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at h01 h02 h12 ⊢
  · exact S2 _ _ _ (hv 0)
  · exact S1 _ _ _ (hv 2)
  · exact (S1 _ _ _ (hv 2)).trans (S2 _ _ _ (hv 1))
  · exact (S2 _ _ _ (hv 0)).trans (S1 _ _ _ (hv 1))
  · exact ((S2 _ _ _ (hv 0)).trans (S1 _ _ _ (hv 1))).trans (S2 _ _ _ (hv 2))
