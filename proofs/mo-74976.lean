import OMAStatements.S_mo_74976
import Mathlib

open OMA.S_mo_74976 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_74976.main := by
  intro t ht
  let g : ℕ → ℝ → ℝ := fun n => (Set.Ici (n : ℝ)).indicator (fun _ => (1 : ℝ) / n)
  have hstep : Set.EqOn f (fun s => (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, g n s) - Real.log s) (Set.uIcc 0 t) := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    obtain ⟨hs0, hst⟩ := hs
    simp only [f, g]
    congr 1
    rw [Finset.sum_indicator_eq_sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext n
    simp only [Finset.mem_Icc, Finset.mem_filter, Set.mem_Ici]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : (n : ℝ) ≤ s := (Nat.le_floor_iff hs0).mp h2
      exact ⟨⟨h1, Nat.le_floor (h3.trans hst)⟩, h3⟩
    · rintro ⟨⟨h1, -⟩, h3⟩
      exact ⟨h1, Nat.le_floor h3⟩
  have hgint : ∀ n, IntervalIntegrable (g n) volume 0 t := by
    intro n
    apply Monotone.intervalIntegrable
    intro a b hab
    simp only [g, Set.indicator, Set.mem_Ici]
    split_ifs with h1 h2 <;> first | rfl | positivity | (exact absurd (h1.trans hab) h2)
  have hgval : ∀ n ∈ Finset.Icc 1 ⌊t⌋₊, ∫ s in (0 : ℝ)..t, g n s = (t - n) / n := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
    have hnt : (n : ℝ) ≤ t := (Nat.le_floor_iff ht).mp hn.2
    rw [intervalIntegral.integral_of_le ht]
    simp only [g]
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
    have hset : Set.Ici (n : ℝ) ∩ Set.Ioc 0 t = Set.Icc (n : ℝ) t := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
      constructor
      · rintro ⟨h1, -, h2⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by linarith, h2⟩
    rw [hset, setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul]
    ring
  have hsum : IntervalIntegrable (fun s => ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, g n s) volume 0 t := by
    have h := IntervalIntegrable.sum (Finset.Icc 1 ⌊t⌋₊) (fun n _ => hgint n)
    rwa [Finset.sum_fn] at h
  unfold F
  rw [intervalIntegral.integral_congr hstep, intervalIntegral.integral_sub hsum intervalIntegral.intervalIntegrable_log',
    intervalIntegral.integral_finset_sum (fun n _ => hgint n), Finset.sum_congr rfl hgval, integral_log]
  simp
  ring
