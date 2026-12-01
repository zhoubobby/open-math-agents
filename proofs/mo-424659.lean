import OMAStatements.S_mo_424659
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_424659.main := by
  intro N hN S a γ p q hγ h1 h2 h3 h4 h5 r hr0 hr F D
  have hN' : (2:ℝ) < N := by exact_mod_cast hN
  have ha : a = N / (N - 2) := by
    show 2 * (N:ℝ) / ((N:ℝ) - 2) / 2 = _
    ring
  have hSa : S = 2 * a := by
    show S = 2 * (S / 2)
    ring
  have ha1 : 1 < a := by
    rw [ha, lt_div_iff₀ (by linarith)]
    linarith
  have hF : F * (a - 1) = a * (q - 2) := by
    show a * (q - 2) / (a - 1) * (a - 1) = _
    exact div_mul_cancel₀ _ (by linarith)
  have hD : D = S - F := rfl
  have hq : q < S := (lt_min_iff.mp h5).2
  clear_value D F a S
  subst hD
  have hq2 : 2 < q := by linarith
  have hFpos : 0 < F := by
    by_contra hc
    push_neg at hc
    nlinarith
  have hDpos : 0 < S - F := by
    by_contra hc
    push_neg at hc
    nlinarith
  have hrk : ∀ k, r k = F + a ^ k * (S - F) := by
    intro k
    induction k with
    | zero => rw [hr0]; ring
    | succ k ih =>
      rw [hr k, ih]
      linear_combination hF
  have hgeom : ∀ k : ℕ, (∑ i ∈ Finset.range k, a ^ (i + 1)) = a * (a ^ k - 1) / (a - 1) := by
    intro k
    rw [eq_div_iff (by linarith)]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  have ht : Tendsto (fun k : ℕ => (a⁻¹) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ ha1)
  refine ⟨hDpos, hgeom, ?_, ?_⟩
  · have hlim : Tendsto (fun k : ℕ => a / (a - 1) * (1 - (a⁻¹) ^ k) / (F * (a⁻¹) ^ k + (S - F)))
        atTop (𝓝 (a / (a - 1) * (1 - 0) / (F * 0 + (S - F)))) :=
      ((tendsto_const_nhds.sub ht).const_mul _).div ((ht.const_mul _).add tendsto_const_nhds)
        (by simp; exact hDpos.ne')
    have e : a / (a - 1) * (1 - 0) / (F * 0 + (S - F)) = a / ((a - 1) * (S - F)) := by
      rw [sub_zero, mul_one, mul_zero, zero_add, div_div]
    rw [e] at hlim
    refine hlim.congr (fun k => ?_)
    rw [hgeom k, hrk k, inv_pow]
    have hx : 0 < a ^ k := by positivity
    have ha0 : a - 1 ≠ 0 := by linarith
    have hden : F + a ^ k * (S - F) ≠ 0 := by positivity
    field_simp
  · have hlim : Tendsto (fun k : ℕ => S / (F * (a⁻¹) ^ k + (S - F)))
        atTop (𝓝 (S / (F * 0 + (S - F)))) :=
      tendsto_const_nhds.div ((ht.const_mul _).add tendsto_const_nhds)
        (by simp; exact hDpos.ne')
    rw [show S / (F * 0 + (S - F)) = S / (S - F) by ring] at hlim
    refine hlim.congr (fun k => ?_)
    rw [hrk k, hr0, inv_pow]
    have hx : 0 < a ^ k := by positivity
    have hden : F + a ^ k * (S - F) ≠ 0 := by positivity
    field_simp
