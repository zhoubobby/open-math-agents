import OMAReductions.R_oeis_a052281_R1
import Mathlib

open Finset PowerSeries OMA.S_oeis_a052281

namespace A52H2

abbrev Six := Fin 6 → ℕ
abbrev Mat := Fin 4 → Fin 4 → ℕ

@[simp] lemma vec6_0 (a b c d e f : ℕ) : (![a, b, c, d, e, f] : Six) 0 = a := rfl
@[simp] lemma vec6_1 (a b c d e f : ℕ) : (![a, b, c, d, e, f] : Six) 1 = b := rfl
@[simp] lemma vec6_2 (a b c d e f : ℕ) : (![a, b, c, d, e, f] : Six) 2 = c := rfl
@[simp] lemma vec6_3 (a b c d e f : ℕ) : (![a, b, c, d, e, f] : Six) 3 = d := rfl
@[simp] lemma vec6_4 (a b c d e f : ℕ) : (![a, b, c, d, e, f] : Six) 4 = e := rfl
@[simp] lemma vec6_5 (a b c d e f : ℕ) : (![a, b, c, d, e, f] : Six) 5 = f := rfl

abbrev mkMap {α β : Type*} (s : Finset α) (f : α → β) (hf : Function.Injective f) : Finset β :=
  s.map ⟨f, hf⟩

@[simp] lemma mem_mkMap {α β : Type*} (s : Finset α) (e : α ↪ β) (b : β) :
    b ∈ s.map e ↔ ∃ a ∈ s, e.toFun a = b := Finset.mem_map

@[simp] lemma card_mkMap {α β : Type*} (s : Finset α) (e : α ↪ β) :
    (s.map e).card = s.card := Finset.card_map e

lemma coeff_ofNat_mul (k : ℕ) [k.AtLeastTwo] (A : PowerSeries ℤ) (n : ℕ) :
    coeff n ((OfNat.ofNat k : PowerSeries ℤ) * A) = (OfNat.ofNat k : ℤ) * coeff n A := by
  have h : (OfNat.ofNat k : PowerSeries ℤ) = PowerSeries.C (OfNat.ofNat k : ℤ) := by
    simp
  rw [h, coeff_C_mul]

/-! ### Section 1: PowerSeries Cauchy-product toolkit -/

noncomputable abbrev Xz : PowerSeries ℤ := PowerSeries.X

noncomputable def mkStep (s : ℕ) (f : ℕ → ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if s ∣ n then f (n / s) else 0

noncomputable def G0 (s : ℕ) : PowerSeries ℤ := mkStep s (fun _ => 1)
noncomputable def G1 (s : ℕ) : PowerSeries ℤ := mkStep s (fun k => (k : ℤ) + 1)
noncomputable def G2 (s : ℕ) : PowerSeries ℤ := mkStep s (fun k => (((k + 1) * (k + 2) / 2 : ℕ) : ℤ))
noncomputable def Gk (s : ℕ) : PowerSeries ℤ := mkStep s (fun k => (k : ℤ))
noncomputable def Gk2 (s : ℕ) : PowerSeries ℤ := mkStep s (fun k => (k : ℤ) ^ 2)
noncomputable def Gfl2 (s : ℕ) : PowerSeries ℤ := mkStep s (fun k => ((k / 2 + 1 : ℕ) : ℤ))

lemma coeff_mkStep (s : ℕ) (f : ℕ → ℤ) (n : ℕ) :
    coeff n (mkStep s f) = if s ∣ n then f (n / s) else 0 := by
  simp [mkStep]

lemma hG0 {s : ℕ} (hs : 0 < s) : G0 s * (1 - Xz ^ s) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow']
  simp only [G0, coeff_mkStep, coeff_one]
  by_cases h0 : n = 0
  · subst h0; simp [hs.ne']
  · rw [if_neg h0]
    by_cases hd : s ∣ n
    · have hle : s ≤ n := Nat.le_of_dvd (by omega) hd
      have hd' : s ∣ n - s := by obtain ⟨q, rfl⟩ := hd; exact ⟨q - 1, by rw [Nat.mul_sub, mul_one]⟩
      simp [hd, hle, hd']
    · by_cases hle : s ≤ n
      · have hnd' : ¬ s ∣ n - s := by
          intro h; apply hd; obtain ⟨q, hq⟩ := h; exact ⟨q + 1, by rw [mul_add, mul_one]; omega⟩
        simp [hd, hle, hnd']
      · simp [hd, hle]

lemma coeff_mul_mkStep (A : PowerSeries ℤ) {s : ℕ} (hs : 0 < s) (f : ℕ → ℤ) (n : ℕ) :
    coeff n (A * mkStep s f) =
      ∑ u ∈ range (n + 1), if s * u ≤ n then coeff (n - s * u) A * f u else 0 := by
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => coeff x (mkStep s f) * coeff y A)]
  symm
  rw [← Finset.sum_filter]
  have hfilt : (∑ x ∈ range (n + 1), coeff x (mkStep s f) * coeff (n - x) A) =
      ∑ x ∈ (range (n + 1)).filter (fun k => s ∣ k), f (x / s) * coeff (n - x) A := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    rw [coeff_mkStep]
    split_ifs <;> first | (exfalso; omega) | ring
  rw [hfilt]
  refine Finset.sum_nbij' (fun u => s * u) (fun k => k / s) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    simp only [mem_filter, mem_range] at hu ⊢
    exact ⟨by omega, dvd_mul_right s u⟩
  · intro k hk
    simp only [mem_filter, mem_range] at hk ⊢
    have hle : k / s ≤ k := Nat.div_le_self k s
    have hmul : s * (k / s) = k := Nat.mul_div_cancel' hk.2
    exact ⟨by omega, by omega⟩
  · intro u _; exact Nat.mul_div_cancel_left u hs
  · intro k hk; simp only [mem_filter] at hk; exact Nat.mul_div_cancel' hk.2
  · intro u hu
    simp only [mem_filter, mem_range] at hu
    rw [Nat.mul_div_cancel_left u hs, mul_comm]

lemma coeff_S1 {s1 : ℕ} (hs1 : 0 < s1) (c : ℕ) (f1 : ℕ → ℤ) (n : ℕ) :
    coeff n (Xz ^ c * mkStep s1 f1) =
      ∑ u ∈ range (n + 1), if s1 * u + c = n then f1 u else 0 := by
  rw [coeff_mul_mkStep _ hs1]
  apply Finset.sum_congr rfl
  intro u _
  simp only [Xz, coeff_X_pow]
  split_ifs <;> first | (exfalso; omega) | ring

lemma coeff_S2 {s1 s2 : ℕ} (hs1 : 0 < s1) (hs2 : 0 < s2) (c : ℕ) (f1 f2 : ℕ → ℤ) (n : ℕ) :
    coeff n (Xz ^ c * mkStep s1 f1 * mkStep s2 f2) =
      ∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1),
        if s1 * u + s2 * v + c = n then f1 u * f2 v else 0 := by
  rw [coeff_mul_mkStep _ hs2]
  have h1 : ∀ v ∈ range (n + 1),
      (if s2 * v ≤ n then coeff (n - s2 * v) (Xz ^ c * mkStep s1 f1) * f2 v else 0) =
      ∑ u ∈ range (n + 1), if s1 * u + s2 * v + c = n then f1 u * f2 v else 0 := by
    intro v _
    by_cases hle : s2 * v ≤ n
    · rw [if_pos hle, coeff_S1 hs1, Finset.sum_mul]
      have hsub : range (n - s2 * v + 1) ⊆ range (n + 1) := by
        intro u hu; rw [mem_range] at hu ⊢; omega
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl
        intro u _
        split_ifs <;> first | (exfalso; omega) | ring
      · intro u _ hnu
        rw [mem_range] at hnu
        split_ifs with heq
        · exfalso; have : u ≤ s1 * u := Nat.le_mul_of_pos_left u hs1; omega
        · rfl
    · rw [if_neg hle]
      symm
      apply Finset.sum_eq_zero
      intro u _
      split_ifs with heq
      · omega
      · rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]

lemma coeff_S3 {s1 s2 s3 : ℕ} (hs1 : 0 < s1) (hs2 : 0 < s2) (hs3 : 0 < s3) (c : ℕ)
    (f1 f2 f3 : ℕ → ℤ) (n : ℕ) :
    coeff n (Xz ^ c * mkStep s1 f1 * mkStep s2 f2 * mkStep s3 f3) =
      ∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1), ∑ w ∈ range (n + 1),
        if s1 * u + s2 * v + s3 * w + c = n then f1 u * f2 v * f3 w else 0 := by
  rw [coeff_mul_mkStep _ hs3]
  have h1 : ∀ w ∈ range (n + 1),
      (if s3 * w ≤ n then coeff (n - s3 * w) (Xz ^ c * mkStep s1 f1 * mkStep s2 f2) * f3 w else 0) =
      ∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1),
        if s1 * u + s2 * v + s3 * w + c = n then f1 u * f2 v * f3 w else 0 := by
    intro w _
    by_cases hle : s3 * w ≤ n
    · rw [if_pos hle, coeff_S2 hs1 hs2, Finset.sum_mul]
      have hsub : range (n - s3 * w + 1) ⊆ range (n + 1) := by
        intro x hx; rw [mem_range] at hx ⊢; omega
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl
        intro u _
        rw [Finset.sum_mul, ← Finset.sum_subset hsub]
        · apply Finset.sum_congr rfl
          intro v _
          split_ifs <;> first | (exfalso; omega) | ring
        · intro v _ hnv
          rw [mem_range] at hnv
          split_ifs with heq
          · exfalso; have : v ≤ s2 * v := Nat.le_mul_of_pos_left v hs2; omega
          · rfl
      · intro u _ hnu
        rw [mem_range] at hnu
        apply Finset.sum_eq_zero
        intro v _
        split_ifs with heq
        · exfalso; have : u ≤ s1 * u := Nat.le_mul_of_pos_left u hs1; omega
        · rfl
    · rw [if_neg hle]
      symm
      apply Finset.sum_eq_zero; intro u _
      apply Finset.sum_eq_zero; intro v _
      split_ifs with heq
      · omega
      · rfl
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro u _
  rw [Finset.sum_comm]

lemma coeff_S4 {s1 s2 s3 s4 : ℕ} (hs1 : 0 < s1) (hs2 : 0 < s2) (hs3 : 0 < s3) (hs4 : 0 < s4)
    (c : ℕ) (f1 f2 f3 f4 : ℕ → ℤ) (n : ℕ) :
    coeff n (Xz ^ c * mkStep s1 f1 * mkStep s2 f2 * mkStep s3 f3 * mkStep s4 f4) =
      ∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1), ∑ w ∈ range (n + 1), ∑ z ∈ range (n + 1),
        if s1 * u + s2 * v + s3 * w + s4 * z + c = n then f1 u * f2 v * f3 w * f4 z else 0 := by
  rw [coeff_mul_mkStep _ hs4]
  have h1 : ∀ z ∈ range (n + 1),
      (if s4 * z ≤ n then coeff (n - s4 * z) (Xz ^ c * mkStep s1 f1 * mkStep s2 f2 * mkStep s3 f3) * f4 z else 0) =
      ∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1), ∑ w ∈ range (n + 1),
        if s1 * u + s2 * v + s3 * w + s4 * z + c = n then f1 u * f2 v * f3 w * f4 z else 0 := by
    intro z _
    by_cases hle : s4 * z ≤ n
    · rw [if_pos hle, coeff_S3 hs1 hs2 hs3, Finset.sum_mul]
      have hsub : range (n - s4 * z + 1) ⊆ range (n + 1) := by
        intro x hx; rw [mem_range] at hx ⊢; omega
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl; intro u _
        rw [Finset.sum_mul, ← Finset.sum_subset hsub]
        · apply Finset.sum_congr rfl; intro v _
          rw [Finset.sum_mul, ← Finset.sum_subset hsub]
          · apply Finset.sum_congr rfl; intro w _
            split_ifs <;> first | (exfalso; omega) | ring
          · intro w _ hnw
            rw [mem_range] at hnw
            split_ifs with heq
            · exfalso; have : w ≤ s3 * w := Nat.le_mul_of_pos_left w hs3; omega
            · rfl
        · intro v _ hnv
          rw [mem_range] at hnv
          apply Finset.sum_eq_zero; intro w _
          split_ifs with heq
          · exfalso; have : v ≤ s2 * v := Nat.le_mul_of_pos_left v hs2; omega
          · rfl
      · intro u _ hnu
        rw [mem_range] at hnu
        apply Finset.sum_eq_zero; intro v _
        apply Finset.sum_eq_zero; intro w _
        split_ifs with heq
        · exfalso; have : u ≤ s1 * u := Nat.le_mul_of_pos_left u hs1; omega
        · rfl
    · rw [if_neg hle]
      symm
      apply Finset.sum_eq_zero; intro u _
      apply Finset.sum_eq_zero; intro v _
      apply Finset.sum_eq_zero; intro w _
      split_ifs with heq
      · omega
      · rfl
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  rw [Finset.sum_comm]

lemma hG1_eq {s : ℕ} (hs : 0 < s) : G1 s = G0 s * G0 s := by
  ext n
  rw [G1, G0, coeff_mul_mkStep _ hs]
  simp only [coeff_mkStep, mul_one]
  by_cases hd : s ∣ n
  · rw [if_pos hd]
    obtain ⟨q, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left q hs]
    have hsum : (∑ u ∈ range (s * q + 1),
        if s * u ≤ s * q then (if s ∣ s * q - s * u then (1 : ℤ) else 0) else 0) =
        ∑ u ∈ range (q + 1), (1 : ℤ) := by
      have hsub : range (q + 1) ⊆ range (s * q + 1) := by
        intro u hu; rw [mem_range] at hu ⊢; nlinarith
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl
        intro u hu
        rw [mem_range] at hu
        have hle : s * u ≤ s * q := Nat.mul_le_mul_left s (by omega)
        have hd2 : s ∣ s * q - s * u := ⟨q - u, by rw [Nat.mul_sub]⟩
        simp [hle, hd2]
      · intro u hu hnu
        rw [mem_range] at hu hnu
        have hgt : ¬ s * u ≤ s * q := by nlinarith
        simp [hgt]
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast; ring
  · rw [if_neg hd]
    symm
    apply Finset.sum_eq_zero
    intro u _
    split_ifs with hle hd2
    · exfalso; apply hd
      obtain ⟨r, hr⟩ := hd2
      exact ⟨r + u, by rw [mul_add]; omega⟩
    · rfl
    · rfl

lemma hG1 {s : ℕ} (hs : 0 < s) : G1 s * (1 - Xz ^ s) ^ 2 = 1 := by
  calc G1 s * (1 - Xz ^ s) ^ 2
      = (G0 s * (1 - Xz ^ s)) * (G0 s * (1 - Xz ^ s)) := by rw [hG1_eq hs]; ring
    _ = 1 := by rw [hG0 hs]; ring

lemma hG2_eq {s : ℕ} (hs : 0 < s) : G2 s = G1 s * G0 s := by
  ext n
  rw [G2, G1, G0, coeff_mul_mkStep _ hs]
  simp only [coeff_mkStep, mul_one]
  by_cases hd : s ∣ n
  · rw [if_pos hd]
    obtain ⟨q, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left q hs]
    have hsum : (∑ u ∈ range (s * q + 1),
        if s * u ≤ s * q then (if s ∣ s * q - s * u then (((s * q - s * u) / s : ℕ) : ℤ) + 1 else 0) else 0) =
        ∑ u ∈ range (q + 1), (((q - u : ℕ) : ℤ) + 1) := by
      have hsub : range (q + 1) ⊆ range (s * q + 1) := by
        intro u hu; rw [mem_range] at hu ⊢; nlinarith
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl
        intro u hu
        rw [mem_range] at hu
        have hle : s * u ≤ s * q := Nat.mul_le_mul_left s (by omega)
        have hd2 : s ∣ s * q - s * u := ⟨q - u, by rw [Nat.mul_sub]⟩
        have hdiv : (s * q - s * u) / s = q - u := by
          rw [← Nat.mul_sub, Nat.mul_div_cancel_left _ hs]
        simp [hle, hd2, hdiv]
      · intro u hu hnu
        rw [mem_range] at hu hnu
        have hgt : ¬ s * u ≤ s * q := by nlinarith
        simp [hgt]
    rw [hsum]
    have htri : ∀ q : ℕ, (∑ u ∈ range (q + 1), (((q - u : ℕ) : ℤ) + 1)) =
        (((q + 1) * (q + 2) / 2 : ℕ) : ℤ) := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        have hsplit : (∑ u ∈ range (q + 2), (((q + 1 - u : ℕ) : ℤ) + 1)) =
            (∑ u ∈ range (q + 1), (((q - u : ℕ) : ℤ) + 1)) + ((q : ℤ) + 2) := by
          rw [Finset.sum_range_succ']
          simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, Nat.cast_add, Nat.cast_one]
          ring
        rw [hsplit, ih]
        have h2 : (q + 1) * (q + 2) / 2 + (q + 2) = (q + 2) * (q + 3) / 2 := by
          have ha : 2 ∣ (q + 1) * (q + 2) := (Nat.even_mul_succ_self (q + 1)).two_dvd
          have hb : 2 ∣ (q + 2) * (q + 3) := (Nat.even_mul_succ_self (q + 2)).two_dvd
          apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
          rw [mul_add, Nat.mul_div_cancel' ha, Nat.mul_div_cancel' hb]; ring
        have h2z : (((q + 1) * (q + 2) / 2 + (q + 2) : ℕ) : ℤ) = (((q + 2) * (q + 3) / 2 : ℕ) : ℤ) := by
          exact_mod_cast h2
        simp only [Nat.cast_add, Nat.cast_ofNat] at h2z
        linarith
    exact (htri q).symm
  · rw [if_neg hd]
    symm
    apply Finset.sum_eq_zero
    intro u _
    split_ifs with hle hd2
    · exfalso; apply hd; obtain ⟨r, hr⟩ := hd2; exact ⟨r + u, by rw [mul_add]; omega⟩
    · rfl
    · rfl

lemma hG2 {s : ℕ} (hs : 0 < s) : G2 s * (1 - Xz ^ s) ^ 3 = 1 := by
  calc G2 s * (1 - Xz ^ s) ^ 3
      = (G1 s * (1 - Xz ^ s) ^ 2) * (G0 s * (1 - Xz ^ s)) := by rw [hG2_eq hs]; ring
    _ = 1 := by rw [hG1 hs, hG0 hs]; ring

lemma hGk_eq {s : ℕ} (hs : 0 < s) : Gk s = Xz ^ s * G1 s := by
  ext n
  rw [mul_comm, coeff_mul_X_pow']
  simp only [Gk, G1, coeff_mkStep]
  by_cases hd : s ∣ n
  · by_cases hle : s ≤ n
    · have hd' : s ∣ n - s := by obtain ⟨q, rfl⟩ := hd; exact ⟨q - 1, by rw [Nat.mul_sub, mul_one]⟩
      simp only [hd, hle, hd', ↓reduceIte]
      have hq : n / s = (n - s) / s + 1 := by
        obtain ⟨q, rfl⟩ := hd
        have : 1 ≤ q := by nlinarith
        have : s * q - s = s * (q - 1) := by rw [Nat.mul_sub, mul_one]
        rw [this, Nat.mul_div_cancel_left _ hs, Nat.mul_div_cancel_left _ hs]
        omega
      omega
    · simp only [hd, hle, ↓reduceIte]
      obtain ⟨q, rfl⟩ := hd
      have : q = 0 := by nlinarith
      subst this; simp
  · by_cases hle : s ≤ n
    · have hnd' : ¬ s ∣ n - s := by
        intro h; apply hd; obtain ⟨q, hq⟩ := h; exact ⟨q + 1, by rw [mul_add, mul_one]; omega⟩
      simp [hd, hle, hnd']
    · simp [hd, hle]

lemma hGk {s : ℕ} (hs : 0 < s) : Gk s * (1 - Xz ^ s) ^ 2 = Xz ^ s := by
  calc Gk s * (1 - Xz ^ s) ^ 2
      = Xz ^ s * (G1 s * (1 - Xz ^ s) ^ 2) := by rw [hGk_eq hs]; ring
    _ = Xz ^ s := by rw [hG1 hs]; ring

lemma hGk2_eq {s : ℕ} (hs : 0 < s) : Gk2 s = Xz ^ s * (1 + Xz ^ s) * G2 s := by
  ext n
  have h1 : Xz ^ s * (1 + Xz ^ s) * G2 s = G2 s * Xz ^ s + G2 s * Xz ^ (2 * s) := by ring
  rw [h1, map_add, coeff_mul_X_pow', coeff_mul_X_pow']
  simp only [Gk2, G2, Xz, coeff_mkStep]
  by_cases hd : s ∣ n
  · rw [if_pos hd]
    obtain ⟨q, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left q hs]
    rcases q with _ | _ | q
    · simp [show ¬ s ≤ 0 by omega, show ¬ 2 * s ≤ 0 by omega]
    · have hgt2 : ¬ 2 * s ≤ s := by omega
      simp only [zero_add, mul_one, le_refl, hgt2, ↓reduceIte, Nat.sub_self, dvd_zero, Nat.zero_div]; norm_num
    · have hle1 : s ≤ s * (q + 2) := by nlinarith
      have hle2 : 2 * s ≤ s * (q + 2) := by nlinarith
      have he1 : s * (q + 2) - s = s * (q + 1) := by ring_nf; omega
      have he2 : s * (q + 2) - 2 * s = s * q := by ring_nf; omega
      simp only [hle1, hle2, he1, he2, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ hs]
      have ha : 2 ∣ (q + 2) * (q + 3) := (Nat.even_mul_succ_self (q + 2)).two_dvd
      have hb : 2 ∣ (q + 1) * (q + 2) := (Nat.even_mul_succ_self (q + 1)).two_dvd
      have hnat : (q + 2) * (q + 2) = (q + 2) * (q + 3) / 2 + (q + 1) * (q + 2) / 2 := by
        apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
        rw [mul_add 2, Nat.mul_div_cancel' ha, Nat.mul_div_cancel' hb]; ring
      have hz : ((q + 2 : ℕ) : ℤ) ^ 2 = (((q + 2) * (q + 3) / 2 : ℕ) : ℤ) + (((q + 1) * (q + 2) / 2 : ℕ) : ℤ) := by
        exact_mod_cast (by simpa [sq] using hnat)
      exact hz
  · rw [if_neg hd]
    have hnd1 : ∀ h : s ≤ n, ¬ s ∣ n - s := by
      intro h hd1; apply hd; obtain ⟨q, hq⟩ := hd1; exact ⟨q + 1, by rw [mul_add, mul_one]; omega⟩
    have hnd2 : ∀ h : 2 * s ≤ n, ¬ s ∣ n - 2 * s := by
      intro h hd2; apply hd; obtain ⟨q, hq⟩ := hd2; exact ⟨q + 2, by rw [mul_add]; omega⟩
    split_ifs with h1 h2 h3 h4 <;> simp_all

lemma hGk2 {s : ℕ} (hs : 0 < s) : Gk2 s * (1 - Xz ^ s) ^ 3 = Xz ^ s * (1 + Xz ^ s) := by
  calc Gk2 s * (1 - Xz ^ s) ^ 3
      = Xz ^ s * (1 + Xz ^ s) * (G2 s * (1 - Xz ^ s) ^ 3) := by rw [hGk2_eq hs]; ring
    _ = Xz ^ s * (1 + Xz ^ s) := by rw [hG2 hs]; ring

lemma hGfl2_eq {s : ℕ} (hs : 0 < s) : Gfl2 s = G0 s * G0 (2 * s) := by
  ext n
  have hs2 : 0 < 2 * s := by omega
  rw [Gfl2, G0, G0, coeff_mul_mkStep _ hs2]
  simp only [coeff_mkStep, mul_one]
  by_cases hd : s ∣ n
  · rw [if_pos hd]
    obtain ⟨q, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left q hs]
    have hsum : (∑ u ∈ range (s * q + 1),
        if 2 * s * u ≤ s * q then (if s ∣ s * q - 2 * s * u then (1 : ℤ) else 0) else 0) =
        ∑ u ∈ range (q / 2 + 1), (1 : ℤ) := by
      have hsub : range (q / 2 + 1) ⊆ range (s * q + 1) := by
        intro u hu; rw [mem_range] at hu ⊢; nlinarith [Nat.div_le_self q 2]
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl
        intro u hu
        rw [mem_range] at hu
        have hle : 2 * s * u ≤ s * q := by nlinarith [Nat.div_mul_le_self q 2]
        have hd2 : s ∣ s * q - 2 * s * u := ⟨q - 2 * u, by rw [Nat.mul_sub]; ring_nf⟩
        simp [hle, hd2]
      · intro u hu hnu
        rw [mem_range] at hu hnu
        have hgt : ¬ 2 * s * u ≤ s * q := by nlinarith [Nat.div_add_mod q 2, Nat.mod_lt q (by decide : 0 < 2)]
        simp [hgt]
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · rw [if_neg hd]
    symm
    apply Finset.sum_eq_zero
    intro u _
    split_ifs with hle hd2
    · exfalso; apply hd; obtain ⟨r, hr⟩ := hd2
      have hmul : s * (r + 2 * u) = s * r + 2 * s * u := by ring
      exact ⟨r + 2 * u, by omega⟩
    · rfl
    · rfl

lemma hGfl2 {s : ℕ} (hs : 0 < s) : Gfl2 s * (1 - Xz ^ s) * (1 - Xz ^ (2 * s)) = 1 := by
  calc Gfl2 s * (1 - Xz ^ s) * (1 - Xz ^ (2 * s))
      = (G0 s * (1 - Xz ^ s)) * (G0 (2 * s) * (1 - Xz ^ (2 * s))) := by rw [hGfl2_eq hs]; ring
    _ = 1 := by rw [hG0 hs, hG0 (by omega : 0 < 2 * s)]; ring

noncomputable def Qpoly : PowerSeries ℤ :=
  (1 - Xz) ^ 5 * (1 + Xz) ^ 4 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 4 * (1 + Xz ^ 3 + Xz ^ 6)

/-! ### Section 2: Matrix, Permutation, and Lex-Minimality Engine -/

def M (x : Six) : Mat :=
  ![![0, x 0, x 1, x 2],
    ![x 0, x 1 + x 2 - (x 3 + x 4), x 3, x 4],
    ![x 1, x 3, x 0 + x 2 - (x 3 + x 5), x 5],
    ![x 2, x 4, x 5, x 0 + x 1 - (x 4 + x 5)]]

@[simp] lemma vec4_0 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
@[simp] lemma vec4_1 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
@[simp] lemma vec4_2 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
@[simp] lemma vec4_3 {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

@[simp] lemma M_00 (x : Six) : M x 0 0 = 0 := rfl
@[simp] lemma M_01 (x : Six) : M x 0 1 = x 0 := rfl
@[simp] lemma M_02 (x : Six) : M x 0 2 = x 1 := rfl
@[simp] lemma M_03 (x : Six) : M x 0 3 = x 2 := rfl
@[simp] lemma M_10 (x : Six) : M x 1 0 = x 0 := rfl
@[simp] lemma M_11 (x : Six) : M x 1 1 = x 1 + x 2 - (x 3 + x 4) := rfl
@[simp] lemma M_12 (x : Six) : M x 1 2 = x 3 := rfl
@[simp] lemma M_13 (x : Six) : M x 1 3 = x 4 := rfl
@[simp] lemma M_20 (x : Six) : M x 2 0 = x 1 := rfl
@[simp] lemma M_21 (x : Six) : M x 2 1 = x 3 := rfl
@[simp] lemma M_22 (x : Six) : M x 2 2 = x 0 + x 2 - (x 3 + x 5) := rfl
@[simp] lemma M_23 (x : Six) : M x 2 3 = x 5 := rfl
@[simp] lemma M_30 (x : Six) : M x 3 0 = x 2 := rfl
@[simp] lemma M_31 (x : Six) : M x 3 1 = x 4 := rfl
@[simp] lemma M_32 (x : Six) : M x 3 2 = x 5 := rfl
@[simp] lemma M_33 (x : Six) : M x 3 3 = x 0 + x 1 - (x 4 + x 5) := rfl
@[simp] lemma M_mk_00 (x : Six) (h0 h1) : M x ⟨0, h0⟩ ⟨0, h1⟩ = 0 := rfl
@[simp] lemma M_mk_01 (x : Six) (h0 h1) : M x ⟨0, h0⟩ ⟨1, h1⟩ = x 0 := rfl
@[simp] lemma M_mk_02 (x : Six) (h0 h1) : M x ⟨0, h0⟩ ⟨2, h1⟩ = x 1 := rfl
@[simp] lemma M_mk_03 (x : Six) (h0 h1) : M x ⟨0, h0⟩ ⟨3, h1⟩ = x 2 := rfl
@[simp] lemma M_mk_10 (x : Six) (h0 h1) : M x ⟨1, h0⟩ ⟨0, h1⟩ = x 0 := rfl
@[simp] lemma M_mk_11 (x : Six) (h0 h1) : M x ⟨1, h0⟩ ⟨1, h1⟩ = x 1 + x 2 - (x 3 + x 4) := rfl
@[simp] lemma M_mk_12 (x : Six) (h0 h1) : M x ⟨1, h0⟩ ⟨2, h1⟩ = x 3 := rfl
@[simp] lemma M_mk_13 (x : Six) (h0 h1) : M x ⟨1, h0⟩ ⟨3, h1⟩ = x 4 := rfl
@[simp] lemma M_mk_20 (x : Six) (h0 h1) : M x ⟨2, h0⟩ ⟨0, h1⟩ = x 1 := rfl
@[simp] lemma M_mk_21 (x : Six) (h0 h1) : M x ⟨2, h0⟩ ⟨1, h1⟩ = x 3 := rfl
@[simp] lemma M_mk_22 (x : Six) (h0 h1) : M x ⟨2, h0⟩ ⟨2, h1⟩ = x 0 + x 2 - (x 3 + x 5) := rfl
@[simp] lemma M_mk_23 (x : Six) (h0 h1) : M x ⟨2, h0⟩ ⟨3, h1⟩ = x 5 := rfl
@[simp] lemma M_mk_30 (x : Six) (h0 h1) : M x ⟨3, h0⟩ ⟨0, h1⟩ = x 2 := rfl
@[simp] lemma M_mk_31 (x : Six) (h0 h1) : M x ⟨3, h0⟩ ⟨1, h1⟩ = x 4 := rfl
@[simp] lemma M_mk_32 (x : Six) (h0 h1) : M x ⟨3, h0⟩ ⟨2, h1⟩ = x 5 := rfl
@[simp] lemma M_mk_33 (x : Six) (h0 h1) : M x ⟨3, h0⟩ ⟨3, h1⟩ = x 0 + x 1 - (x 4 + x 5) := rfl

def Mv (x : Six) : ℕ → ℕ → ℕ
  | 0, 0 => 0
  | 0, 1 => x 0
  | 0, 2 => x 1
  | 0, _ => x 2
  | 1, 0 => x 0
  | 1, 1 => x 1 + x 2 - (x 3 + x 4)
  | 1, 2 => x 3
  | 1, _ => x 4
  | 2, 0 => x 1
  | 2, 1 => x 3
  | 2, 2 => x 0 + x 2 - (x 3 + x 5)
  | 2, _ => x 5
  | _, 0 => x 2
  | _, 1 => x 4
  | _, 2 => x 5
  | _, _ => x 0 + x 1 - (x 4 + x 5)

lemma M_eq_Mv (x : Six) (i j : Fin 4) : M x i j = Mv x i.val j.val := by
  fin_cases i <;> fin_cases j <;> rfl

def adm (x : Six) : Prop :=
  x 3 + x 4 ≤ x 1 + x 2 ∧ x 3 + x 5 ≤ x 0 + x 2 ∧ x 4 + x 5 ≤ x 0 + x 1 ∧
  ∀ s t : Equiv.Perm (Fin 4), ¬ flat (fun i j => M x (s i) (t j)) < flat (M x)

def reg (x : Six) : Prop :=
  0 < x 0 ∧ x 0 < x 1 ∧ x 1 < x 2 ∧
  0 < x 3 ∧ 0 < x 4 ∧ 0 < x 5 ∧
  x 3 + x 4 < x 1 + x 2 ∧ x 3 + x 5 < x 0 + x 2 ∧ x 4 + x 5 < x 0 + x 1

def Bset (n : ℕ) : Set Six :=
  {x : Six | adm x ∧ x 0 + x 1 + x 2 = n ∧ ¬ reg x}

def row (A : Mat) (i : Fin 4) : List ℕ := [A i 0, A i 1, A i 2, A i 3]

lemma flat_eq_rows (A : Mat) :
    flat A = row A 0 ++ (row A 1 ++ (row A 2 ++ row A 3)) := rfl

lemma list4_lt_iff (a0 a1 a2 a3 b0 b1 b2 b3 : ℕ) :
    ([a0, a1, a2, a3] < [b0, b1, b2, b3]) ↔
      a0 < b0 ∨ (a0 = b0 ∧ a1 < b1) ∨ (a0 = b0 ∧ a1 = b1 ∧ a2 < b2) ∨
      (a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 < b3) := by
  simp only [List.cons_lt_cons_iff, List.not_lt_nil, or_false]
  tauto

lemma list4_not_lt_iff (a0 a1 a2 a3 b0 b1 b2 b3 : ℕ) :
    ¬ ([a0, a1, a2, a3] < [b0, b1, b2, b3]) ↔
      b0 ≤ a0 ∧ (a0 ≠ b0 ∨ b1 ≤ a1) ∧ (a0 ≠ b0 ∨ a1 ≠ b1 ∨ b2 ≤ a2) ∧
      (a0 ≠ b0 ∨ a1 ≠ b1 ∨ a2 ≠ b2 ∨ b3 ≤ a3) := by
  rw [list4_lt_iff]
  constructor
  · intro h; refine ⟨?_, ?_, ?_, ?_⟩ <;> by_cases e0 : a0 = b0 <;> by_cases e1 : a1 = b1 <;> by_cases e2 : a2 = b2 <;>
      first | (left; assumption) | (right; left; assumption) | (right; right; left; assumption) | omega
  · rintro ⟨h0, h1, h2, h3⟩ (c0 | ⟨e0, c1⟩ | ⟨e0, e1, c2⟩ | ⟨e0, e1, e2, c3⟩) <;> omega

lemma list4_append_lt {a0 a1 a2 a3 b0 b1 b2 b3 : ℕ} {r1 r2 : List ℕ} :
    ([a0, a1, a2, a3] ++ r1 < [b0, b1, b2, b3] ++ r2) ↔
      ([a0, a1, a2, a3] < [b0, b1, b2, b3]) ∨ ([a0, a1, a2, a3] = [b0, b1, b2, b3] ∧ r1 < r2) := by
  simp only [List.cons_append, List.nil_append, List.cons_lt_cons_iff, List.cons.injEq, and_true,
    List.not_lt_nil, or_false]
  tauto

lemma not_flat_lt_of_rows {A B : Mat}
    (h0 : ¬ row B 0 < row A 0)
    (h1 : row B 0 = row A 0 → ¬ row B 1 < row A 1)
    (h2 : row B 0 = row A 0 → row B 1 = row A 1 → ¬ row B 2 < row A 2)
    (h3 : row B 0 = row A 0 → row B 1 = row A 1 → row B 2 = row A 2 → ¬ row B 3 < row A 3) :
    ¬ flat B < flat A := by
  rw [flat_eq_rows, flat_eq_rows]
  simp only [row, list4_append_lt]
  rintro (c0 | ⟨e0, c1 | ⟨e1, c2 | ⟨e2, c3⟩⟩⟩)
  · exact h0 c0
  · exact h1 e0 c1
  · exact h2 e0 e1 c2
  · exact h3 e0 e1 e2 c3

lemma flat_lt_of_row0 {A B : Mat} (h0 : row B 0 < row A 0) : flat B < flat A := by
  rw [flat_eq_rows, flat_eq_rows]
  simp only [row, list4_append_lt]
  exact Or.inl h0

lemma flat_lt_of_row1 {A B : Mat} (e0 : row B 0 = row A 0) (h1 : row B 1 < row A 1) :
    flat B < flat A := by
  rw [flat_eq_rows, flat_eq_rows]
  simp only [row, list4_append_lt]
  exact Or.inr ⟨e0, Or.inl h1⟩

lemma flat_lt_of_row2 {A B : Mat} (e0 : row B 0 = row A 0) (e1 : row B 1 = row A 1)
    (h2 : row B 2 < row A 2) : flat B < flat A := by
  rw [flat_eq_rows, flat_eq_rows]
  simp only [row, list4_append_lt]
  exact Or.inr ⟨e0, Or.inr ⟨e1, Or.inl h2⟩⟩

def mkP (f g : Fin 4 → Fin 4) (hfg : ∀ i, f (g i) = i := by decide)
    (hgf : ∀ i, g (f i) = i := by decide) : Equiv.Perm (Fin 4) :=
  ⟨f, g, hgf, hfg⟩

lemma perm4_sum (f : Fin 4 → ℕ) (t : Equiv.Perm (Fin 4)) :
    f (t 0) + f (t 1) + f (t 2) + f (t 3) = f 0 + f 1 + f 2 + f 3 := by
  have h := Equiv.sum_comp t f
  simpa only [Fin.sum_univ_four] using h

lemma row_M_sum {x : Six} (h1 : x 3 + x 4 ≤ x 1 + x 2) (h2 : x 3 + x 5 ≤ x 0 + x 2)
    (h3 : x 4 + x 5 ≤ x 0 + x 1) (i : Fin 4) :
    M x i 0 + M x i 1 + M x i 2 + M x i 3 = x 0 + x 1 + x 2 := by
  fin_cases i <;> simp <;> omega

lemma perm_row_ge {f : Fin 4 → ℕ} {x0 x1 x2 : ℕ}
    (hsum : f 0 + f 1 + f 2 + f 3 = x0 + x1 + x2)
    (hge1 : ∀ j : Fin 4, f j = 0 → ∀ k : Fin 4, k ≠ j → x0 ≤ f k)
    (hge2 : ∀ j k : Fin 4, j ≠ k → f j = 0 → f k = x0 → ∀ l : Fin 4, l ≠ j → l ≠ k → x1 ≤ f l)
    (t : Equiv.Perm (Fin 4)) :
    ¬ [f (t 0), f (t 1), f (t 2), f (t 3)] < [0, x0, x1, x2] := by
  rw [list4_lt_iff]
  have hs := perm4_sum f t
  have h01 : t 0 ≠ t 1 := t.injective.ne (by decide)
  have h02 : t 0 ≠ t 2 := t.injective.ne (by decide)
  have h12 : t 1 ≠ t 2 := t.injective.ne (by decide)
  rintro (h | ⟨e0, h1⟩ | ⟨e0, e1, h2⟩ | ⟨e0, e1, e2, h3⟩)
  · omega
  · have := hge1 (t 0) e0 (t 1) h01.symm; omega
  · have := hge2 (t 0) (t 1) h01 e0 e1 (t 2) h02.symm h12.symm; omega
  · omega

lemma perm4_row_ge_explicit {a0 a1 a2 a3 x0 x1 x2 : ℕ}
    (f : Fin 4 → ℕ) (hf0 : f 0 = a0) (hf1 : f 1 = a1) (hf2 : f 2 = a2) (hf3 : f 3 = a3)
    (t : Equiv.Perm (Fin 4))
    (hsum : a0 + a1 + a2 + a3 = x0 + x1 + x2)
    (h0 : a0 = 0 → x0 ≤ a1 ∧ x0 ≤ a2 ∧ x0 ≤ a3)
    (h1 : a1 = 0 → x0 ≤ a0 ∧ x0 ≤ a2 ∧ x0 ≤ a3)
    (h2 : a2 = 0 → x0 ≤ a0 ∧ x0 ≤ a1 ∧ x0 ≤ a3)
    (h3 : a3 = 0 → x0 ≤ a0 ∧ x0 ≤ a1 ∧ x0 ≤ a2)
    (h01 : (a0 = 0 ∧ a1 = x0) ∨ (a1 = 0 ∧ a0 = x0) → x1 ≤ a2 ∧ x1 ≤ a3)
    (h02 : (a0 = 0 ∧ a2 = x0) ∨ (a2 = 0 ∧ a0 = x0) → x1 ≤ a1 ∧ x1 ≤ a3)
    (h03 : (a0 = 0 ∧ a3 = x0) ∨ (a3 = 0 ∧ a0 = x0) → x1 ≤ a1 ∧ x1 ≤ a2)
    (h12 : (a1 = 0 ∧ a2 = x0) ∨ (a2 = 0 ∧ a1 = x0) → x1 ≤ a0 ∧ x1 ≤ a3)
    (h13 : (a1 = 0 ∧ a3 = x0) ∨ (a3 = 0 ∧ a1 = x0) → x1 ≤ a0 ∧ x1 ≤ a2)
    (h23 : (a2 = 0 ∧ a3 = x0) ∨ (a3 = 0 ∧ a2 = x0) → x1 ≤ a0 ∧ x1 ≤ a1) :
    ¬ [f (t 0), f (t 1), f (t 2), f (t 3)] < [0, x0, x1, x2] := by
  have hf0' : f ⟨0, by decide⟩ = a0 := hf0
  have hf1' : f ⟨1, by decide⟩ = a1 := hf1
  have hf2' : f ⟨2, by decide⟩ = a2 := hf2
  have hf3' : f ⟨3, by decide⟩ = a3 := hf3
  apply perm_row_ge (by omega : f 0 + f 1 + f 2 + f 3 = x0 + x1 + x2)
  · intro j hj k hkj
    fin_cases j <;> fin_cases k <;> (try exact absurd rfl hkj) <;>
      simp only [hf0', hf1', hf2', hf3'] at hj ⊢ <;>
      first
      | exact (h0 hj).1 | exact (h0 hj).2.1 | exact (h0 hj).2.2
      | exact (h1 hj).1 | exact (h1 hj).2.1 | exact (h1 hj).2.2
      | exact (h2 hj).1 | exact (h2 hj).2.1 | exact (h2 hj).2.2
      | exact (h3 hj).1 | exact (h3 hj).2.1 | exact (h3 hj).2.2
  · intro j k hjk hj hk l hlj hlk
    fin_cases j <;> fin_cases k <;> (try exact absurd rfl hjk) <;>
      fin_cases l <;> (try exact absurd rfl hlj) <;> (try exact absurd rfl hlk) <;>
      simp only [hf0', hf1', hf2', hf3'] at hj hk ⊢ <;>
      first
      | exact (h01 (Or.inl ⟨hj, hk⟩)).1 | exact (h01 (Or.inl ⟨hj, hk⟩)).2
      | exact (h01 (Or.inr ⟨hj, hk⟩)).1 | exact (h01 (Or.inr ⟨hj, hk⟩)).2
      | exact (h02 (Or.inl ⟨hj, hk⟩)).1 | exact (h02 (Or.inl ⟨hj, hk⟩)).2
      | exact (h02 (Or.inr ⟨hj, hk⟩)).1 | exact (h02 (Or.inr ⟨hj, hk⟩)).2
      | exact (h03 (Or.inl ⟨hj, hk⟩)).1 | exact (h03 (Or.inl ⟨hj, hk⟩)).2
      | exact (h03 (Or.inr ⟨hj, hk⟩)).1 | exact (h03 (Or.inr ⟨hj, hk⟩)).2
      | exact (h12 (Or.inl ⟨hj, hk⟩)).1 | exact (h12 (Or.inl ⟨hj, hk⟩)).2
      | exact (h12 (Or.inr ⟨hj, hk⟩)).1 | exact (h12 (Or.inr ⟨hj, hk⟩)).2
      | exact (h13 (Or.inl ⟨hj, hk⟩)).1 | exact (h13 (Or.inl ⟨hj, hk⟩)).2
      | exact (h13 (Or.inr ⟨hj, hk⟩)).1 | exact (h13 (Or.inr ⟨hj, hk⟩)).2
      | exact (h23 (Or.inl ⟨hj, hk⟩)).1 | exact (h23 (Or.inl ⟨hj, hk⟩)).2
      | exact (h23 (Or.inr ⟨hj, hk⟩)).1 | exact (h23 (Or.inr ⟨hj, hk⟩)).2

lemma perm_row_pos_ne {f : Fin 4 → ℕ} {x0 x1 x2 : ℕ}
    (hpos : ∀ j : Fin 4, 0 < f j) (t : Equiv.Perm (Fin 4)) :
    [f (t 0), f (t 1), f (t 2), f (t 3)] ≠ [0, x0, x1, x2] := by
  intro heq
  have h0 : f (t 0) = 0 := by simpa using congrArg List.head? heq
  have := hpos (t 0)
  omega

lemma adm_mono {x : Six} (h : adm x) : x 0 ≤ x 1 ∧ x 1 ≤ x 2 := by
  have hlex := h.2.2.2
  constructor
  · by_contra hlt
    have := hlex (Equiv.refl _) (mkP ![0, 2, 1, 3] ![0, 2, 1, 3])
    apply this
    apply flat_lt_of_row0
    simp only [row, mkP, Equiv.refl_apply, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33, M_mk_00, M_mk_01, M_mk_02, M_mk_03, M_mk_10, M_mk_11, M_mk_12, M_mk_13, M_mk_20, M_mk_21, M_mk_22, M_mk_23, M_mk_30, M_mk_31, M_mk_32, M_mk_33]
    by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
  · by_contra hlt
    have := hlex (Equiv.refl _) (mkP ![0, 1, 3, 2] ![0, 1, 3, 2])
    apply this
    apply flat_lt_of_row0
    simp only [row, mkP, Equiv.refl_apply, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33, M_mk_00, M_mk_01, M_mk_02, M_mk_03, M_mk_10, M_mk_11, M_mk_12, M_mk_13, M_mk_20, M_mk_21, M_mk_22, M_mk_23, M_mk_30, M_mk_31, M_mk_32, M_mk_33]
    by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega

lemma finite_Bset (n : ℕ) : (Bset n).Finite := by
  have hsub : Bset n ⊆ Set.range (fun v : Fin 6 → Fin (2 * n + 1) => fun i => (v i).val) := by
    intro x hx
    obtain ⟨⟨h1, h2, h3, _⟩, hn, _⟩ := hx
    refine ⟨fun i => ⟨x i, ?_⟩, rfl⟩
    fin_cases i
    · show x 0 < 2 * n + 1; omega
    · show x 1 < 2 * n + 1; omega
    · show x 2 < 2 * n + 1; omega
    · show x 3 < 2 * n + 1; omega
    · show x 4 < 2 * n + 1; omega
    · show x 5 < 2 * n + 1; omega
  exact (Set.finite_range _).subset hsub

/-! The 7 pairwise-disjoint Row-0 patterns partitioning `Bset n`. -/
def P6 (n : ℕ) : Set Six := {x ∈ Bset n | x 0 = 0 ∧ x 1 = 0}
def P5 (n : ℕ) : Set Six := {x ∈ Bset n | x 0 = 0 ∧ 0 < x 1 ∧ x 1 = x 2}
def P4 (n : ℕ) : Set Six := {x ∈ Bset n | x 0 = 0 ∧ 0 < x 1 ∧ x 1 < x 2}
def P3 (n : ℕ) : Set Six := {x ∈ Bset n | 0 < x 0 ∧ x 0 = x 1 ∧ x 1 = x 2}
def P1 (n : ℕ) : Set Six := {x ∈ Bset n | 0 < x 0 ∧ x 0 = x 1 ∧ x 1 < x 2}
def P2 (n : ℕ) : Set Six := {x ∈ Bset n | 0 < x 0 ∧ x 0 < x 1 ∧ x 1 = x 2}
def P0 (n : ℕ) : Set Six := {x ∈ Bset n | 0 < x 0 ∧ x 0 < x 1 ∧ x 1 < x 2}

lemma Bset_ncard_split (n : ℕ) :
    (Bset n).ncard = (P6 n).ncard + (P5 n).ncard + (P4 n).ncard +
      (P3 n).ncard + (P1 n).ncard + (P2 n).ncard + (P0 n).ncard := by
  have hfin := finite_Bset n
  have h6 : (P6 n).Finite := hfin.subset (fun _ h => h.1)
  have h5 : (P5 n).Finite := hfin.subset (fun _ h => h.1)
  have h4 : (P4 n).Finite := hfin.subset (fun _ h => h.1)
  have h3 : (P3 n).Finite := hfin.subset (fun _ h => h.1)
  have h1 : (P1 n).Finite := hfin.subset (fun _ h => h.1)
  have h2 : (P2 n).Finite := hfin.subset (fun _ h => h.1)
  have h0 : (P0 n).Finite := hfin.subset (fun _ h => h.1)
  have hun : Bset n = P6 n ∪ P5 n ∪ P4 n ∪ P3 n ∪ P1 n ∪ P2 n ∪ P0 n := by
    ext x
    simp only [Set.mem_union, P6, P5, P4, P3, P1, P2, P0, Set.mem_setOf_eq]
    constructor
    · intro hx
      have ⟨hm1, hm2⟩ := adm_mono hx.1
      by_cases h00 : x 0 = 0
      · by_cases h11 : x 1 = 0
        · left; left; left; left; left; left; exact ⟨hx, h00, h11⟩
        · by_cases h12 : x 1 = x 2
          · left; left; left; left; left; right; exact ⟨hx, h00, by omega, h12⟩
          · left; left; left; left; right; exact ⟨hx, h00, by omega, by omega⟩
      · by_cases h01 : x 0 = x 1
        · by_cases h12 : x 1 = x 2
          · left; left; left; right; exact ⟨hx, by omega, h01, h12⟩
          · left; left; right; exact ⟨hx, by omega, h01, by omega⟩
        · by_cases h12 : x 1 = x 2
          · left; right; exact ⟨hx, by omega, by omega, h12⟩
          · right; exact ⟨hx, by omega, by omega, by omega⟩
    · rintro ((((((h | h) | h) | h) | h) | h) | h) <;> exact h.1
  rw [hun]
  have d0 : Disjoint (P6 n ∪ P5 n ∪ P4 n ∪ P3 n ∪ P1 n ∪ P2 n) (P0 n) := by
    rw [Set.disjoint_left]; rintro x (((((h | h) | h) | h) | h) | h) h' <;>
      simp only [P6, P5, P4, P3, P1, P2, P0, Set.mem_setOf_eq] at h h' <;> omega
  have d2 : Disjoint (P6 n ∪ P5 n ∪ P4 n ∪ P3 n ∪ P1 n) (P2 n) := by
    rw [Set.disjoint_left]; rintro x ((((h | h) | h) | h) | h) h' <;>
      simp only [P6, P5, P4, P3, P1, P2, Set.mem_setOf_eq] at h h' <;> omega
  have d1 : Disjoint (P6 n ∪ P5 n ∪ P4 n ∪ P3 n) (P1 n) := by
    rw [Set.disjoint_left]; rintro x (((h | h) | h) | h) h' <;>
      simp only [P6, P5, P4, P3, P1, Set.mem_setOf_eq] at h h' <;> omega
  have d3 : Disjoint (P6 n ∪ P5 n ∪ P4 n) (P3 n) := by
    rw [Set.disjoint_left]; rintro x ((h | h) | h) h' <;>
      simp only [P6, P5, P4, P3, Set.mem_setOf_eq] at h h' <;> omega
  have d4 : Disjoint (P6 n ∪ P5 n) (P4 n) := by
    rw [Set.disjoint_left]; rintro x (h | h) h' <;>
      simp only [P6, P5, P4, Set.mem_setOf_eq] at h h' <;> omega
  have d5 : Disjoint (P6 n) (P5 n) := by
    rw [Set.disjoint_left]; rintro x h h'
    simp only [P6, P5, Set.mem_setOf_eq] at h h'; omega
  rw [Set.ncard_union_eq d0 (((((h6.union h5).union h4).union h3).union h1).union h2) h0,
      Set.ncard_union_eq d2 ((((h6.union h5).union h4).union h3).union h1) h2,
      Set.ncard_union_eq d1 (((h6.union h5).union h4).union h3) h1,
      Set.ncard_union_eq d3 ((h6.union h5).union h4) h3,
      Set.ncard_union_eq d4 (h6.union h5) h4,
      Set.ncard_union_eq d5 h6 h5]

/-! ### Section 3: Pattern P6 (`0 = x0 = x1 <= x2`) -/

lemma P6_eq (n : ℕ) : P6 n = {![0, 0, n, n, 0, 0]} := by
  ext x
  simp only [P6, Bset, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2, h3, hlex⟩, hn, _⟩, hx0, hx1⟩
    have hx2 : x 2 = n := by omega
    have hx4 : x 4 = 0 := by omega
    have hx5 : x 5 = 0 := by omega
    have hx3 : x 3 = n := by
      by_contra hne
      have hlt : x 3 < n := by omega
      apply hlex (mkP ![0, 3, 1, 2] ![0, 2, 3, 1]) (mkP ![1, 2, 0, 3] ![2, 0, 1, 3])
      apply flat_lt_of_row1
      · simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3,
          M_00, M_01, M_02, M_03, List.cons.injEq, and_true]
        exact ⟨hx0, by omega, by omega⟩
      · simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3,
          M_10, M_11, M_12, M_13, M_30, M_31, M_32, M_33]
        by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
    funext i; fin_cases i <;> simp [hx0, hx1, hx2, hx3, hx4, hx5]
  · rintro rfl
    refine ⟨⟨⟨by simp, by simp, by simp, ?_⟩, by simp, by simp [reg]⟩, by simp, by simp⟩
    intro s t
    have hM : ∀ i j : Fin 4, M ![0, 0, n, n, 0, 0] i j = if i.val + j.val = 3 then n else 0 := by
      intro i j; fin_cases i <;> fin_cases j <;> simp
    by_cases hn0 : n = 0
    · subst hn0
      have hzeq : (fun i j => M ![0, 0, 0, 0, 0, 0] (s i) (t j)) = M ![0, 0, 0, 0, 0, 0] := by
        funext i j; simp [hM]
      rw [hzeq]; exact lt_irrefl _
    have hsum_row : ∀ r : Fin 4,
        (if r.val + (t 0).val = 3 then n else 0) +
        (if r.val + (t 1).val = 3 then n else 0) +
        (if r.val + (t 2).val = 3 then n else 0) +
        (if r.val + (t 3).val = 3 then n else 0) = n := by
      intro r
      have := perm4_sum (fun j => M ![0, 0, n, n, 0, 0] r j) t
      simp only [hM] at this; rw [this]
      fin_cases r <;> simp
    apply not_flat_lt_of_rows
    · rw [row, row, list4_lt_iff]
      simp only [hM, show (0 : Fin 4).val = 0 from rfl, show (1 : Fin 4).val = 1 from rfl,
        show (2 : Fin 4).val = 2 from rfl, show (3 : Fin 4).val = 3 from rfl]
      simp only [Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]
      have hs0 := hsum_row (s 0)
      split_ifs at hs0 ⊢ <;> omega
    · intro e0
      rw [row, row] at e0 ⊢
      simp only [hM, show (0 : Fin 4).val = 0 from rfl, show (1 : Fin 4).val = 1 from rfl,
        show (2 : Fin 4).val = 2 from rfl, show (3 : Fin 4).val = 3 from rfl] at e0 ⊢
      simp only [Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte] at e0 ⊢
      have h03 : (s 0).val + (t 3).val = 3 := by
        have := congrArg (fun l => l[3]?) e0
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at this
        by_contra h; rw [if_neg h] at this; omega
      have h13 : (s 1).val + (t 3).val ≠ 3 := by
        have := s.injective.ne (by decide : (1 : Fin 4) ≠ 0); omega
      have hs1 := hsum_row (s 1)
      rw [list4_lt_iff]; simp only [if_neg h13, add_zero] at hs1 ⊢
      split_ifs at hs1 ⊢ <;> omega
    · intro e0 e1
      rw [row, row] at e0 e1 ⊢
      simp only [hM, show (0 : Fin 4).val = 0 from rfl, show (1 : Fin 4).val = 1 from rfl,
        show (2 : Fin 4).val = 2 from rfl, show (3 : Fin 4).val = 3 from rfl] at e0 e1 ⊢
      simp only [Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte] at e0 e1 ⊢
      have h03 : (s 0).val + (t 3).val = 3 := by
        have := congrArg (fun l => l[3]?) e0
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at this
        by_contra h; rw [if_neg h] at this; omega
      have h12 : (s 1).val + (t 2).val = 3 := by
        have := congrArg (fun l => l[2]?) e1
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at this
        by_contra h; rw [if_neg h] at this; omega
      have h23 : (s 2).val + (t 3).val ≠ 3 := by
        have := s.injective.ne (by decide : (2 : Fin 4) ≠ 0); omega
      have h22 : (s 2).val + (t 2).val ≠ 3 := by
        have := s.injective.ne (by decide : (2 : Fin 4) ≠ 1); omega
      have hs2 := hsum_row (s 2)
      rw [list4_lt_iff]; simp only [if_neg h22, if_neg h23, add_zero] at hs2 ⊢
      split_ifs at hs2 ⊢ <;> omega
    · intro e0 e1 e2
      rw [row, row] at e0 e1 e2 ⊢
      simp only [hM, show (0 : Fin 4).val = 0 from rfl, show (1 : Fin 4).val = 1 from rfl,
        show (2 : Fin 4).val = 2 from rfl, show (3 : Fin 4).val = 3 from rfl] at e0 e1 e2 ⊢
      simp only [Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte] at e0 e1 e2 ⊢
      have h03 : (s 0).val + (t 3).val = 3 := by
        have := congrArg (fun l => l[3]?) e0
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at this
        by_contra h; rw [if_neg h] at this; omega
      have h12 : (s 1).val + (t 2).val = 3 := by
        have := congrArg (fun l => l[2]?) e1
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at this
        by_contra h; rw [if_neg h] at this; omega
      have h21 : (s 2).val + (t 1).val = 3 := by
        have := congrArg (fun l => l[1]?) e2
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at this
        by_contra h; rw [if_neg h] at this; omega
      have h33 : (s 3).val + (t 3).val ≠ 3 := by
        have := s.injective.ne (by decide : (3 : Fin 4) ≠ 0); omega
      have h32 : (s 3).val + (t 2).val ≠ 3 := by
        have := s.injective.ne (by decide : (3 : Fin 4) ≠ 1); omega
      have h31 : (s 3).val + (t 1).val ≠ 3 := by
        have := s.injective.ne (by decide : (3 : Fin 4) ≠ 2); omega
      have hs3 := hsum_row (s 3)
      rw [list4_lt_iff]; simp only [if_neg h31, if_neg h32, if_neg h33, add_zero] at hs3 ⊢
      split_ifs at hs3 ⊢ <;> omega

noncomputable def GF6 : PowerSeries ℤ := PowerSeries.mk fun n => ((P6 n).ncard : ℤ)

lemma GF6_eq : GF6 = G0 1 := by
  ext n
  simp [GF6, G0, mkStep, P6_eq]

lemma GF6_mul_Q : GF6 * Qpoly =
    (1 - Xz) ^ 4 * (1 + Xz) ^ 4 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 4 * (1 + Xz ^ 3 + Xz ^ 6) := by
  rw [GF6_eq]
  have h1 := hG0 (by decide : 0 < 1)
  simp only [pow_one] at h1
  calc G0 1 * Qpoly
      = (G0 1 * (1 - Xz)) * ((1 - Xz) ^ 4 * (1 + Xz) ^ 4 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 4 * (1 + Xz ^ 3 + Xz ^ 6)) := by
          unfold Qpoly; ring
    _ = _ := by rw [h1]; ring

/-! Helper to unpack `row (M x ∘ (s, t)) 0 = row (M x) 0`. -/
lemma row0_eq_unpack {x : Six} {s t : Equiv.Perm (Fin 4)}
    (e0 : row (fun i j => M x (s i) (t j)) 0 = row (M x) 0) :
    M x (s 0) (t 0) = 0 ∧ M x (s 0) (t 1) = x 0 ∧ M x (s 0) (t 2) = x 1 ∧ M x (s 0) (t 3) = x 2 := by
  simp only [row, vec4_0, vec4_1, vec4_2, vec4_3] at e0
  simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33, List.cons.injEq, and_true] at e0
  exact e0

lemma not_row3_lt {x : Six} (h1 : x 3 + x 4 ≤ x 1 + x 2) (h2 : x 3 + x 5 ≤ x 0 + x 2)
    (h3 : x 4 + x 5 ≤ x 0 + x 1) (s t : Equiv.Perm (Fin 4))
    (e0 : row (fun i j => M x (s i) (t j)) 0 = row (M x) 0)
    (e1 : row (fun i j => M x (s i) (t j)) 1 = row (M x) 1)
    (e2 : row (fun i j => M x (s i) (t j)) 2 = row (M x) 2) :
    ¬ row (fun i j => M x (s i) (t j)) 3 < row (M x) 3 := by
  have hsum : ∀ j : Fin 4, M x (s 0) (t j) + M x (s 1) (t j) + M x (s 2) (t j) + M x (s 3) (t j) =
      M x 0 j + M x 1 j + M x 2 j + M x 3 j := by
    intro j
    have hcol : ∀ c : Fin 4, M x 0 c + M x 1 c + M x 2 c + M x 3 c = x 0 + x 1 + x 2 := by
      intro c; fin_cases c <;> simp <;> omega
    rw [perm4_sum (fun i => M x i (t j)) s, hcol (t j), hcol j]
  simp only [row, List.cons.injEq, and_true] at e0 e1 e2
  rw [row, row, list4_lt_iff]
  have h0 := hsum 0; have h1' := hsum 1; have h2' := hsum 2; have h3' := hsum 3
  omega

lemma card_filter_range_eq (a b : ℕ) :
    ((range (b + 1)).filter (fun t => a ≤ t)).card = if a ≤ b then b + 1 - a else 0 := by
  by_cases h : a ≤ b
  · rw [if_pos h]
    have heq : (range (b + 1)).filter (fun t => a ≤ t) = (range (b + 1 - a)).image (fun u => a + u) := by
      ext t; simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨ht1, ht2⟩; exact ⟨t - a, by omega, by omega⟩
      · rintro ⟨u, hu, rfl⟩; exact ⟨by omega, by omega⟩
    rw [heq, Finset.card_image_of_injective _ (fun u v huv => by omega), Finset.card_range]
  · rw [if_neg h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t ht; rw [mem_range] at ht; omega

/-! ### Section 4: Pattern P5 (`0 = x0 < x1 = x2 = m`) -/

def Elem5 (m x3 x4 x5 : ℕ) : Prop :=
  (x3 = 0 ∧ x4 = m ∧ x5 = 0) ∨
  (1 ≤ x3 ∧ x3 < x4 ∧ x4 ≤ m ∧ x5 ≤ m - x4) ∨
  (1 ≤ x3 ∧ x3 = x4 ∧ x3 ≤ m ∧ x5 ≤ m - x3 ∧ m - x3 ≤ 2 * x5)

set_option maxHeartbeats 600000 in
lemma mem_P5_iff (n : ℕ) (x : Six) :
    x ∈ P5 n ↔ ∃ m : ℕ, 0 < m ∧ 2 * m = n ∧ x 0 = 0 ∧ x 1 = m ∧ x 2 = m ∧ Elem5 m (x 3) (x 4) (x 5) := by
  constructor
  · rintro ⟨⟨⟨h1, h2, h3, hlex⟩, hn, _⟩, hx0, hx1pos, hx12⟩
    refine ⟨x 1, hx1pos, by omega, hx0, rfl, hx12.symm, ?_⟩
    set m := x 1
    have hx2 : x 2 = m := hx12.symm
    have h34 : x 3 ≤ x 4 := by
      by_contra hlt
      apply hlex (Equiv.refl _) (mkP ![0, 1, 3, 2] ![0, 1, 3, 2])
      apply flat_lt_of_row1
      · simp [row, mkP, hx0, hx2]; exact ⟨rfl, rfl⟩
      · simp only [row, mkP, Equiv.refl_apply, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33, M_mk_00, M_mk_01, M_mk_02, M_mk_03, M_mk_10, M_mk_11, M_mk_12, M_mk_13, M_mk_20, M_mk_21, M_mk_22, M_mk_23, M_mk_30, M_mk_31, M_mk_32, M_mk_33]
        by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
    by_cases hx3z : x 3 = 0
    · left
      have hx4m : x 4 = m := by
        by_contra hne
        have hlt : x 4 < m := by omega
        apply hlex (mkP ![1, 0, 2, 3] ![1, 0, 2, 3]) (mkP ![0, 2, 3, 1] ![0, 3, 1, 2])
        apply flat_lt_of_row0
        simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33, M_mk_00, M_mk_01, M_mk_02, M_mk_03, M_mk_10, M_mk_11, M_mk_12, M_mk_13, M_mk_20, M_mk_21, M_mk_22, M_mk_23, M_mk_30, M_mk_31, M_mk_32, M_mk_33]
        by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
      exact ⟨hx3z, hx4m, by omega⟩
    · by_cases hlt : x 3 < x 4
      · right; left; exact ⟨by omega, hlt, by omega, by omega⟩
      · right; right
        have heq : x 3 = x 4 := by omega
        have hd2 : m - x 3 ≤ 2 * x 5 := by
          by_contra hbad
          apply hlex (Equiv.refl _) (mkP ![0, 1, 3, 2] ![0, 1, 3, 2])
          apply flat_lt_of_row2
          · simp [row, mkP, hx0, hx2]; exact ⟨rfl, rfl⟩
          · simp [row, mkP, hx0, hx2, heq]
          · simp only [row, mkP, Equiv.refl_apply, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33]
            by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
        exact ⟨by omega, heq, by omega, by omega, hd2⟩
  · rintro ⟨m, hm, h2m, hx0, hx1, hx2, he⟩
    have h1 : x 3 + x 4 ≤ x 1 + x 2 := by rcases he with h | h | h <;> omega
    have h2 : x 3 + x 5 ≤ x 0 + x 2 := by rcases he with h | h | h <;> omega
    have h3 : x 4 + x 5 ≤ x 0 + x 1 := by rcases he with h | h | h <;> omega
    refine ⟨⟨⟨h1, h2, h3, ?_⟩, by omega, by simp [reg, hx0]⟩, hx0, by omega, by omega⟩
    unfold Elem5 at he
    intro s t
    apply not_flat_lt_of_rows
    · (obtain ⟨v_hs0, hs0⟩ : ∃ v : Fin 4, s 0 = v := ⟨s 0, rfl⟩; fin_cases v_hs0)
      · simp only [row, M_00, M_01, M_02, M_03]; rw [hs0]; exact perm4_row_ge_explicit (M x 0) (M_00 x) (M_01 x) (M_02 x) (M_03 x) t (by omega)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)
      · simp only [row, M_00, M_01, M_02, M_03]; rw [hs0]; exact perm4_row_ge_explicit (M x 1) (M_10 x) (M_11 x) (M_12 x) (M_13 x) t (by omega)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)
      · simp only [row, M_00, M_01, M_02, M_03]; rw [hs0]; exact perm4_row_ge_explicit (M x 2) (M_20 x) (M_21 x) (M_22 x) (M_23 x) t (by omega)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)
      · simp only [row, M_00, M_01, M_02, M_03]; rw [hs0]; exact perm4_row_ge_explicit (M x 3) (M_30 x) (M_31 x) (M_32 x) (M_33 x) t (by omega)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)
    · intro e0
      have ⟨e00, e01, e02, e03⟩ := row0_eq_unpack e0
      rw [row, row, list4_lt_iff]
      simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33]
      simp only [M_eq_Mv] at e00 e01 e02 e03 ⊢
      have hs01 : (s 0).val ≠ (s 1).val := Fin.val_ne_of_ne (s.injective.ne (by decide))
      have ht01 : (t 0).val ≠ (t 1).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht02 : (t 0).val ≠ (t 2).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht03 : (t 0).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht12 : (t 1).val ≠ (t 2).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht13 : (t 1).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht23 : (t 2).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have hr0lt : (s 0).val < 4 := (s 0).isLt
      have hr1lt : (s 1).val < 4 := (s 1).isLt
      have hc0lt : (t 0).val < 4 := (t 0).isLt
      have hc1lt : (t 1).val < 4 := (t 1).isLt
      have hc2lt : (t 2).val < 4 := (t 2).isLt
      have hc3lt : (t 3).val < 4 := (t 3).isLt
      rcases (⟨_, rfl⟩ : ∃ r0, (s 0).val = r0) with ⟨r0, hr0e⟩
      rcases (⟨_, rfl⟩ : ∃ r1, (s 1).val = r1) with ⟨r1, hr1e⟩
      rcases (⟨_, rfl⟩ : ∃ c0, (t 0).val = c0) with ⟨c0, hc0e⟩
      rcases (⟨_, rfl⟩ : ∃ c1, (t 1).val = c1) with ⟨c1, hc1e⟩
      rcases (⟨_, rfl⟩ : ∃ c2, (t 2).val = c2) with ⟨c2, hc2e⟩
      rcases (⟨_, rfl⟩ : ∃ c3, (t 3).val = c3) with ⟨c3, hc3e⟩
      rw [hr0e] at hr0lt hs01 e00 e01 e02 e03
      rw [hr1e] at hr1lt hs01 ⊢
      rw [hc0e] at hc0lt ht01 ht02 ht03 e00 ⊢
      rw [hc1e] at hc1lt ht01 ht12 ht13 e01 ⊢
      rw [hc2e] at hc2lt ht02 ht12 ht23 e02 ⊢
      rw [hc3e] at hc3lt ht03 ht13 ht23 e03 ⊢
      clear hr0e hr1e hc0e hc1e hc2e hc3e e0
      interval_cases r0 <;>
        (interval_cases c0 <;> simp only [Mv] at e00 <;> (try omega)) <;>
        (interval_cases c1 <;> (try exact absurd rfl ht01) <;> simp only [Mv] at e01 <;> (try omega)) <;>
        (interval_cases c2 <;> (try exact absurd rfl ht02) <;> (try exact absurd rfl ht12) <;> simp only [Mv] at e02 <;> (try omega)) <;>
        (interval_cases c3 <;> (try exact absurd rfl ht03) <;> (try exact absurd rfl ht13) <;> (try exact absurd rfl ht23) <;> simp only [Mv] at e03 <;> (try omega)) <;>
        (interval_cases r1 <;> (try exact absurd rfl hs01) <;> simp only [Mv] <;> omega)
    · intro e0 e1
      have ⟨e00, e01, e02, e03⟩ := row0_eq_unpack e0
      simp only [row, List.cons.injEq, and_true] at e1
      obtain ⟨e10, e11, e12, e13⟩ := e1
      rw [row, row, list4_lt_iff]
      simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33] at e10 e11 e12 e13 ⊢
      simp only [M_eq_Mv] at e00 e01 e02 e03 e10 e11 e12 e13 ⊢
      have hs01 : (s 0).val ≠ (s 1).val := Fin.val_ne_of_ne (s.injective.ne (by decide))
      have hs02 : (s 0).val ≠ (s 2).val := Fin.val_ne_of_ne (s.injective.ne (by decide))
      have hs12 : (s 1).val ≠ (s 2).val := Fin.val_ne_of_ne (s.injective.ne (by decide))
      have ht01 : (t 0).val ≠ (t 1).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht02 : (t 0).val ≠ (t 2).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht03 : (t 0).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht12 : (t 1).val ≠ (t 2).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht13 : (t 1).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht23 : (t 2).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have hr0lt : (s 0).val < 4 := (s 0).isLt
      have hr1lt : (s 1).val < 4 := (s 1).isLt
      have hr2lt : (s 2).val < 4 := (s 2).isLt
      have hc0lt : (t 0).val < 4 := (t 0).isLt
      have hc1lt : (t 1).val < 4 := (t 1).isLt
      have hc2lt : (t 2).val < 4 := (t 2).isLt
      have hc3lt : (t 3).val < 4 := (t 3).isLt
      rcases (⟨_, rfl⟩ : ∃ r0, (s 0).val = r0) with ⟨r0, hr0e⟩
      rcases (⟨_, rfl⟩ : ∃ r1, (s 1).val = r1) with ⟨r1, hr1e⟩
      rcases (⟨_, rfl⟩ : ∃ r2, (s 2).val = r2) with ⟨r2, hr2e⟩
      rcases (⟨_, rfl⟩ : ∃ c0, (t 0).val = c0) with ⟨c0, hc0e⟩
      rcases (⟨_, rfl⟩ : ∃ c1, (t 1).val = c1) with ⟨c1, hc1e⟩
      rcases (⟨_, rfl⟩ : ∃ c2, (t 2).val = c2) with ⟨c2, hc2e⟩
      rcases (⟨_, rfl⟩ : ∃ c3, (t 3).val = c3) with ⟨c3, hc3e⟩
      rw [hr0e] at hr0lt hs01 hs02 e00 e01 e02 e03
      rw [hr1e] at hr1lt hs01 hs12 e10 e11 e12 e13
      rw [hr2e] at hr2lt hs02 hs12 ⊢
      rw [hc0e] at hc0lt ht01 ht02 ht03 e00 e10 ⊢
      rw [hc1e] at hc1lt ht01 ht12 ht13 e01 e11 ⊢
      rw [hc2e] at hc2lt ht02 ht12 ht23 e02 e12 ⊢
      rw [hc3e] at hc3lt ht03 ht13 ht23 e03 e13 ⊢
      clear hr0e hr1e hr2e hc0e hc1e hc2e hc3e e0
      interval_cases r0 <;>
        (interval_cases c0 <;> simp only [Mv] at e00 <;> (try omega)) <;>
        (interval_cases c1 <;> (try exact absurd rfl ht01) <;> simp only [Mv] at e01 <;> (try omega)) <;>
        (interval_cases c2 <;> (try exact absurd rfl ht02) <;> (try exact absurd rfl ht12) <;> simp only [Mv] at e02 <;> (try omega)) <;>
        (interval_cases c3 <;> (try exact absurd rfl ht03) <;> (try exact absurd rfl ht13) <;> (try exact absurd rfl ht23) <;> simp only [Mv] at e03 <;> (try omega)) <;>
        (interval_cases r1 <;> (try exact absurd rfl hs01) <;> simp only [Mv] at e10 e11 e12 e13 <;> (try omega)) <;>
        (interval_cases r2 <;> (try exact absurd rfl hs02) <;> (try exact absurd rfl hs12) <;> simp only [Mv] <;> omega)
    · exact not_row3_lt h1 h2 h3 s t

noncomputable def GF5 : PowerSeries ℤ := PowerSeries.mk fun n => ((P5 n).ncard : ℤ)

lemma P5_ncard (n : ℕ) :
    ((P5 n).ncard : ℤ) = coeff n (Xz ^ 2 * G0 2 + Xz ^ 4 * G1 2 * G1 2 + Xz ^ 2 * Gfl2 2 * G0 2) := by
  let SA : Set Six := {x | ∃ m, 0 < m ∧ 2 * m = n ∧ x = ![0, m, m, 0, m, 0]}
  let SB : Set Six := {x | ∃ u v t0 t1, 2 * u + 2 * v + 4 = n ∧ t0 < u + 1 ∧ t1 < v + 1 ∧
      x = ![0, u + v + 2, u + v + 2, t0 + 1, u + 2, t1]}
  let SC : Set Six := {x | ∃ u v t0, 2 * u + 2 * v + 2 = n ∧ t0 < u / 2 + 1 ∧
      x = ![0, u + v + 1, u + v + 1, v + 1, v + 1, u - t0]}
  have hun : P5 n = SA ∪ SB ∪ SC := by
    ext x
    simp only [Set.mem_union, SA, SB, SC, Set.mem_setOf_eq, mem_P5_iff]
    constructor
    · rintro ⟨m, hm, h2m, hx0, hx1, hx2, he⟩
      rcases he with ⟨h3, h4, h5⟩ | ⟨h3a, h34, h4m, h5⟩ | ⟨h3a, h34, h3m, h5a, h5b⟩
      · left; left; refine ⟨m, hm, h2m, ?_⟩
        funext i; fin_cases i <;> simp [hx0, hx1, hx2, h3, h4, h5]
      · left; right
        refine ⟨x 4 - 2, m - x 4, x 3 - 1, x 5, by omega, by omega, by omega, ?_⟩
        funext i; fin_cases i <;> simp [hx0, hx1, hx2] <;> omega
      · right
        refine ⟨m - x 3, x 3 - 1, m - x 3 - x 5, by omega, by omega, ?_⟩
        funext i; fin_cases i <;> simp [hx0, hx1, hx2] <;> omega
    · rintro ((⟨m, hm, h2m, rfl⟩ | ⟨u, v, t0, t1, hn, ht0, ht1, rfl⟩) | ⟨u, v, t0, hn, ht0, rfl⟩)
      · exact ⟨m, hm, h2m, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · refine ⟨u + v + 2, by omega, by omega, rfl, rfl, rfl, ?_⟩
        simp only [Elem5, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]
        exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)
      · refine ⟨u + v + 1, by omega, by omega, rfl, rfl, rfl, ?_⟩
        simp only [Elem5, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]
        exact Or.inr (Or.inr ⟨by omega, trivial, by omega, by omega, by omega⟩)
  have hAB : Disjoint SA SB := by
    rw [Set.disjoint_left]
    rintro x ⟨m, _, _, rfl⟩ ⟨u, v, t0, t1, _, _, _, h⟩
    have := congrFun h 3; simp at this
  have hABC : Disjoint (SA ∪ SB) SC := by
    rw [Set.disjoint_left]
    rintro x (⟨m, _, _, rfl⟩ | ⟨u, v, t0, t1, _, ht0, _, rfl⟩) ⟨u', v', t0', _, _, h⟩
    · have := congrFun h 3; simp at this
    · have h3 := congrFun h 3; have h4 := congrFun h 4; simp at h3 h4; omega
  -- Compute ncard of SA, SB, SC as Finset cardinalities
  let FA : Finset ℕ := (range (n + 1)).filter (fun u => 2 * u + 2 = n)
  have hSA : SA = (fun u => ![0, u + 1, u + 1, 0, u + 1, 0]) '' (FA : Set ℕ) := by
    ext x; simp only [SA, FA, Set.mem_image, Finset.mem_coe, mem_filter, mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨m, hm, h2m, rfl⟩; exact ⟨m - 1, ⟨by omega, by omega⟩, by congr 1; funext i; fin_cases i <;> simp <;> omega⟩
    · rintro ⟨u, ⟨_, hu⟩, rfl⟩; exact ⟨u + 1, by omega, by omega, rfl⟩
  have hinjA : Function.Injective (fun u : ℕ => (![0, u + 1, u + 1, 0, u + 1, 0] : Six)) := by
    intro a b h; have := congrFun h 1; simp at this; omega
  have hcA : (SA.ncard : ℤ) = coeff n (Xz ^ 2 * G0 2) := by
    rw [hSA, Set.ncard_image_of_injective _ hinjA, Set.ncard_coe_finset,
      G0, coeff_S1 (by decide : 0 < 2)]
    simp only [FA, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  let FB : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    (((range (n + 1)) ×ˢ (range (n + 1))).filter (fun p => 2 * p.1 + 2 * p.2 + 4 = n)).biUnion
      (fun p => mkMap (range (p.1 + 1) ×ˢ range (p.2 + 1))
        (fun t => (p, t)) (fun a b h => by simpa using h))
  have hSB : SB = (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
      ![0, q.1.1 + q.1.2 + 2, q.1.1 + q.1.2 + 2, q.2.1 + 1, q.1.1 + 2, q.2.2]) '' (FB : Set _) := by
    ext x
    simp only [SB, FB, Set.mem_image, Finset.mem_coe, Finset.mem_biUnion, mem_filter,
      mem_product, mem_range, mem_mkMap, Set.mem_setOf_eq]
    constructor
    · rintro ⟨u, v, t0, t1, hn, ht0, ht1, rfl⟩
      exact ⟨((u, v), (t0, t1)), ⟨(u, v), ⟨⟨by dsimp; omega, by dsimp; omega⟩, hn⟩, (t0, t1), ⟨ht0, ht1⟩, rfl⟩, rfl⟩
    · rintro ⟨⟨⟨u, v⟩, ⟨t0, t1⟩⟩, ⟨⟨u', v'⟩, ⟨_, hn⟩, ⟨t0', t1'⟩, ⟨ht0, ht1⟩, heq⟩, rfl⟩
      cases heq
      exact ⟨u, v, t0, t1, hn, ht0, ht1, rfl⟩
  have hinjB : Function.Injective (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
      (![0, q.1.1 + q.1.2 + 2, q.1.1 + q.1.2 + 2, q.2.1 + 1, q.1.1 + 2, q.2.2] : Six)) := by
    rintro ⟨⟨u1, v1⟩, ⟨a1, b1⟩⟩ ⟨⟨u2, v2⟩, ⟨a2, b2⟩⟩ h
    dsimp only at h
    have h1 := congrFun h 1; have h3 := congrFun h 3; have h4 := congrFun h 4; have h5 := congrFun h 5
    simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5] at h1 h3 h4 h5
    simp only [Prod.mk.injEq]; repeat (any_goals apply And.intro); all_goals omega
  have hcB : (SB.ncard : ℤ) = coeff n (Xz ^ 4 * G1 2 * G1 2) := by
    rw [hSB, Set.ncard_image_of_injective _ hinjB, Set.ncard_coe_finset]
    have hcardB : FB.card = ∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1),
        if 2 * u + 2 * v + 4 = n then (u + 1) * (v + 1) else 0 := by
      dsimp only [FB]
      rw [Finset.card_biUnion]
      · simp only [card_mkMap, Finset.card_product, Finset.card_range]
        rw [Finset.sum_filter, Finset.sum_product]
      · intro p1 _ p2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        rintro x hx1 hx2
        simp only [mem_mkMap] at hx1 hx2
        obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, h2⟩ := hx2
        exact hne (congrArg Prod.fst h2).symm
    rw [hcardB]
    simp only [G0, G1, G2, Gk, Gk2, Gfl2]
    rw [coeff_S2 (by decide : 0 < 2) (by decide : 0 < 2)]
    push_cast
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    split_ifs <;> first | (exfalso; omega) | ring
  let FC : Finset ((ℕ × ℕ) × ℕ) :=
    (((range (n + 1)) ×ˢ (range (n + 1))).filter (fun p => 2 * p.1 + 2 * p.2 + 2 = n)).biUnion
      (fun p => mkMap (range (p.1 / 2 + 1)) (fun t => (p, t)) (fun a b h => by simpa using h))
  have hSC : SC = (fun q : (ℕ × ℕ) × ℕ =>
      ![0, q.1.1 + q.1.2 + 1, q.1.1 + q.1.2 + 1, q.1.2 + 1, q.1.2 + 1, q.1.1 - q.2]) '' (FC : Set _) := by
    ext x
    simp only [SC, FC, Set.mem_image, Finset.mem_coe, Finset.mem_biUnion, mem_filter,
      mem_product, mem_range, mem_mkMap, Set.mem_setOf_eq]
    constructor
    · rintro ⟨u, v, t0, hn, ht0, rfl⟩
      exact ⟨((u, v), t0), ⟨(u, v), ⟨⟨by dsimp; omega, by dsimp; omega⟩, hn⟩, t0, ht0, rfl⟩, rfl⟩
    · rintro ⟨⟨⟨u, v⟩, t0⟩, ⟨⟨u', v'⟩, ⟨_, hn⟩, t0', ht0, heq⟩, rfl⟩
      cases heq
      exact ⟨u, v, t0, hn, ht0, rfl⟩
  have hinjC : Set.InjOn (fun q : (ℕ × ℕ) × ℕ =>
      (![0, q.1.1 + q.1.2 + 1, q.1.1 + q.1.2 + 1, q.1.2 + 1, q.1.2 + 1, q.1.1 - q.2] : Six)) (FC : Set _) := by
    rintro ⟨⟨u1, v1⟩, t1⟩ h1 ⟨⟨u2, v2⟩, t2⟩ h2 h
    simp only [FC, Finset.mem_coe, Finset.mem_biUnion, mem_filter, mem_product, mem_range,
      mem_mkMap, Prod.mk.injEq] at h1 h2
    obtain ⟨_, _, _, ht1, ⟨rfl, rfl⟩, rfl⟩ := h1
    obtain ⟨_, _, _, ht2, ⟨rfl, rfl⟩, rfl⟩ := h2
    dsimp only at h
    have e1 := congrFun h 1; have e3 := congrFun h 3; have e5 := congrFun h 5
    simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5] at e1 e3 e5
    simp only [Prod.mk.injEq]; repeat (any_goals apply And.intro); all_goals omega
  have hcC : (SC.ncard : ℤ) = coeff n (Xz ^ 2 * Gfl2 2 * G0 2) := by
    rw [hSC, Set.ncard_image_of_injOn hinjC, Set.ncard_coe_finset]
    have hcardC : FC.card = ∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1),
        if 2 * u + 2 * v + 2 = n then u / 2 + 1 else 0 := by
      dsimp only [FC]
      rw [Finset.card_biUnion]
      · simp only [card_mkMap, Finset.card_range]
        rw [Finset.sum_filter, Finset.sum_product]
      · intro p1 _ p2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        rintro x hx1 hx2
        simp only [mem_mkMap] at hx1 hx2
        obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, h2⟩ := hx2
        exact hne (congrArg Prod.fst h2).symm
    rw [hcardC]
    simp only [G0, G1, G2, Gk, Gk2, Gfl2]
    rw [coeff_S2 (by decide : 0 < 2) (by decide : 0 < 2)]
    push_cast
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    split_ifs <;> first | (exfalso; omega) | ring
  have hfinA : SA.Finite := by rw [hSA]; exact (Finset.finite_toSet FA).image _
  have hfinB : SB.Finite := by rw [hSB]; exact (Finset.finite_toSet FB).image _
  have hfinC : SC.Finite := by rw [hSC]; exact (Finset.finite_toSet FC).image _
  rw [hun, Set.ncard_union_eq hABC (hfinA.union hfinB) hfinC, Set.ncard_union_eq hAB hfinA hfinB]
  push_cast
  rw [hcA, hcB, hcC, map_add, map_add]

lemma GF5_eq : GF5 = Xz ^ 2 * G0 2 + Xz ^ 4 * G1 2 * G1 2 + Xz ^ 2 * Gfl2 2 * G0 2 := by
  ext n; simp only [GF5, coeff_mk]; exact P5_ncard n

lemma GF5_mul_Q : GF5 * Qpoly =
    Xz ^ 2 * ((1 - Xz) ^ 4 * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 4 * (1 + Xz ^ 3 + Xz ^ 6)) +
    Xz ^ 4 * ((1 - Xz) * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 4 * (1 + Xz ^ 3 + Xz ^ 6)) +
    Xz ^ 2 * ((1 - Xz) ^ 2 * (1 + Xz) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 4 * (1 + Xz ^ 3 + Xz ^ 6)) := by
  rw [GF5_eq]
  have h2 := hG0 (by decide : 0 < 2)
  have h21 := hG1 (by decide : 0 < 2)
  have h2f : Gfl2 2 * (1 - Xz ^ 2) * (1 - Xz ^ 4) = 1 := hGfl2 (by decide : 0 < 2)
  have t1 : Xz ^ 2 * G0 2 * Qpoly =
      Xz ^ 2 * ((1 - Xz) ^ 4 * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 4 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (G0 2 * (1 - Xz ^ 2)) * (Xz ^ 2 * ((1 - Xz) ^ 4 * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 4 * (1 + Xz ^ 3 + Xz ^ 6))) := by
            unfold Qpoly; ring
      _ = _ := by rw [h2]; ring
  have t2 : Xz ^ 4 * G1 2 * G1 2 * Qpoly =
      Xz ^ 4 * ((1 - Xz) * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 4 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (G1 2 * (1 - Xz ^ 2) ^ 2) * (G1 2 * (1 - Xz ^ 2) ^ 2) *
            (Xz ^ 4 * ((1 - Xz) * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 4 * (1 + Xz ^ 3 + Xz ^ 6))) := by
            unfold Qpoly; ring
      _ = _ := by rw [h21]; ring
  have t3 : Xz ^ 2 * Gfl2 2 * G0 2 * Qpoly =
      Xz ^ 2 * ((1 - Xz) ^ 2 * (1 + Xz) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 4 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (Gfl2 2 * (1 - Xz ^ 2) * (1 - Xz ^ 4)) * (G0 2 * (1 - Xz ^ 2)) *
            (Xz ^ 2 * ((1 - Xz) ^ 2 * (1 + Xz) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 4 * (1 + Xz ^ 3 + Xz ^ 6))) := by
            unfold Qpoly; ring
      _ = _ := by rw [h2f, h2]; ring
  rw [add_mul, add_mul, t1, t2, t3]

/-! ### Section 5: Pattern P3 (`0 < x0 = x1 = x2 = m`) -/

def Elem3 (m x3 x4 x5 : ℕ) : Prop :=
  x3 + x4 ≤ 2 * m ∧
  2 * m - (x3 + x4) ≤ x3 ∧ x3 ≤ x4 ∧
  2 * m - (x3 + x4) ≤ 2 * m - (x3 + x5) ∧
  2 * m - (x3 + x4) ≤ 2 * m - (x4 + x5) ∧
  2 * m - (x3 + x4) ≤ x5 ∧
  x3 + x5 ≤ 2 * m ∧ x4 + x5 ≤ 2 * m ∧
  (x3 + x4 = 2 * m → x3 = m ∧ x4 = m) ∧
  (x3 = x4 → 2 * m - (x3 + x5) ≤ x5)

set_option maxHeartbeats 2000000 in
lemma mem_P3_iff (n : ℕ) (x : Six) :
    x ∈ P3 n ↔ ∃ m : ℕ, 0 < m ∧ 3 * m = n ∧ x 0 = m ∧ x 1 = m ∧ x 2 = m ∧ Elem3 m (x 3) (x 4) (x 5) := by
  constructor
  · rintro ⟨⟨⟨h1, h2, h3, hlex⟩, hn, _⟩, hx0pos, hx01, hx12⟩
    refine ⟨x 0, hx0pos, by omega, rfl, hx01.symm, (hx01.trans hx12).symm, ?_⟩
    set m := x 0
    have hx1 : x 1 = m := hx01.symm
    have hx2 : x 2 = m := (hx01.trans hx12).symm
    have hd1_3 : 2 * m - (x 3 + x 4) ≤ x 3 := by
      by_contra hlt
      apply hlex (Equiv.refl _) (mkP ![0, 2, 1, 3] ![0, 2, 1, 3])
      apply flat_lt_of_row1
      · simp [row, mkP, hx1, hx2]; exact ⟨rfl, rfl⟩
      · simp only [row, mkP, Equiv.refl_apply, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33, M_mk_00, M_mk_01, M_mk_02, M_mk_03, M_mk_10, M_mk_11, M_mk_12, M_mk_13, M_mk_20, M_mk_21, M_mk_22, M_mk_23, M_mk_30, M_mk_31, M_mk_32, M_mk_33]
        by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
    have h34 : x 3 ≤ x 4 := by
      by_contra hlt
      apply hlex (Equiv.refl _) (mkP ![0, 1, 3, 2] ![0, 1, 3, 2])
      apply flat_lt_of_row1
      · simp [row, mkP, hx1, hx2]
      · simp only [row, mkP, Equiv.refl_apply, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33, M_mk_00, M_mk_01, M_mk_02, M_mk_03, M_mk_10, M_mk_11, M_mk_12, M_mk_13, M_mk_20, M_mk_21, M_mk_22, M_mk_23, M_mk_30, M_mk_31, M_mk_32, M_mk_33]
        by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
    have hd1_d2 : 2 * m - (x 3 + x 4) ≤ 2 * m - (x 3 + x 5) := by
      by_contra hlt
      apply hlex (mkP ![0, 2, 1, 3] ![0, 2, 1, 3]) (mkP ![0, 2, 1, 3] ![0, 2, 1, 3])
      apply flat_lt_of_row1
      · simp [row, mkP, hx1, hx2]; exact ⟨rfl, rfl⟩
      · simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33, M_mk_00, M_mk_01, M_mk_02, M_mk_03, M_mk_10, M_mk_11, M_mk_12, M_mk_13, M_mk_20, M_mk_21, M_mk_22, M_mk_23, M_mk_30, M_mk_31, M_mk_32, M_mk_33]
        by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
    have hd1_d3 : 2 * m - (x 3 + x 4) ≤ 2 * m - (x 4 + x 5) := by
      by_contra hlt
      apply hlex (mkP ![0, 3, 1, 2] ![0, 2, 3, 1]) (mkP ![0, 3, 1, 2] ![0, 2, 3, 1])
      apply flat_lt_of_row1
      · simp [row, mkP, hx1, hx2]; exact ⟨rfl, rfl⟩
      · simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33, M_mk_00, M_mk_01, M_mk_02, M_mk_03, M_mk_10, M_mk_11, M_mk_12, M_mk_13, M_mk_20, M_mk_21, M_mk_22, M_mk_23, M_mk_30, M_mk_31, M_mk_32, M_mk_33]
        by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
    have hd1_5 : 2 * m - (x 3 + x 4) ≤ x 5 := by
      by_contra hlt
      apply hlex (mkP ![0, 2, 1, 3] ![0, 2, 1, 3]) (mkP ![0, 3, 1, 2] ![0, 2, 3, 1])
      apply flat_lt_of_row1
      · simp [row, mkP, hx1, hx2]; exact ⟨rfl, rfl⟩
      · simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33, M_mk_00, M_mk_01, M_mk_02, M_mk_03, M_mk_10, M_mk_11, M_mk_12, M_mk_13, M_mk_20, M_mk_21, M_mk_22, M_mk_23, M_mk_30, M_mk_31, M_mk_32, M_mk_33]
        by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
    have hd1z : x 3 + x 4 = 2 * m → x 3 = m ∧ x 4 = m := by
      intro heq
      have h3m : x 3 = m := by
        by_contra hne
        have hlt : x 3 < m := by omega
        apply hlex (mkP ![1, 0, 2, 3] ![1, 0, 2, 3]) (mkP ![1, 2, 0, 3] ![2, 0, 1, 3])
        apply flat_lt_of_row0
        simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33, M_mk_00, M_mk_01, M_mk_02, M_mk_03, M_mk_10, M_mk_11, M_mk_12, M_mk_13, M_mk_20, M_mk_21, M_mk_22, M_mk_23, M_mk_30, M_mk_31, M_mk_32, M_mk_33]
        by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
      exact ⟨h3m, by omega⟩
    have h34eq : x 3 = x 4 → 2 * m - (x 3 + x 5) ≤ x 5 := by
      intro heq
      by_contra hlt
      apply hlex (Equiv.refl _) (mkP ![0, 1, 3, 2] ![0, 1, 3, 2])
      apply flat_lt_of_row2
      · simp [row, mkP, hx1, hx2]
      · simp [row, mkP, hx1, hx2, heq]
      · simp only [row, mkP, Equiv.refl_apply, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33, M_mk_00, M_mk_01, M_mk_02, M_mk_03, M_mk_10, M_mk_11, M_mk_12, M_mk_13, M_mk_20, M_mk_21, M_mk_22, M_mk_23, M_mk_30, M_mk_31, M_mk_32, M_mk_33]
        by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
    exact ⟨by omega, hd1_3, h34, hd1_d2, hd1_d3, hd1_5, by omega, by omega, hd1z, h34eq⟩
  · rintro ⟨m, hm, h3m, hx0, hx1, hx2, he⟩
    obtain ⟨h1, hd13, h34, hd12, hd13', hd15, h2, h3, hd1z, h34eq⟩ := he
    refine ⟨⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by simp [reg, hx0, hx1]⟩,
      by omega, by omega, by omega⟩
    have hx3_pos : 0 < x 3 := by by_contra h; have := hd1z (by omega); omega
    have hx4_pos : 0 < x 4 := by omega
    have hx5_pos : 0 < x 5 := by by_contra h; have h' := hd1z (by omega); have := h34eq (by omega); omega
    intro s t
    apply not_flat_lt_of_rows
    · rw [imp_iff_not_or] at hd1z h34eq
      (obtain ⟨v_hs0, hs0⟩ : ∃ v : Fin 4, s 0 = v := ⟨s 0, rfl⟩; fin_cases v_hs0)
      · simp only [row, M_00, M_01, M_02, M_03]; rw [hs0]; exact perm4_row_ge_explicit (M x 0) (M_00 x) (M_01 x) (M_02 x) (M_03 x) t (by omega)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)
      · simp only [row, M_00, M_01, M_02, M_03]; rw [hs0]; exact perm4_row_ge_explicit (M x 1) (M_10 x) (M_11 x) (M_12 x) (M_13 x) t (by omega)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)
      · simp only [row, M_00, M_01, M_02, M_03]; rw [hs0]; exact perm4_row_ge_explicit (M x 2) (M_20 x) (M_21 x) (M_22 x) (M_23 x) t (by omega)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)
      · simp only [row, M_00, M_01, M_02, M_03]; rw [hs0]; exact perm4_row_ge_explicit (M x 3) (M_30 x) (M_31 x) (M_32 x) (M_33 x) t (by omega)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)
    · intro e0
      have ⟨e00, e01, e02, e03⟩ := row0_eq_unpack e0
      rw [row, row, list4_lt_iff]
      simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33]
      simp only [M_eq_Mv] at e00 e01 e02 e03 ⊢
      have hs01 : (s 0).val ≠ (s 1).val := Fin.val_ne_of_ne (s.injective.ne (by decide))
      have ht01 : (t 0).val ≠ (t 1).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht02 : (t 0).val ≠ (t 2).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht03 : (t 0).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht12 : (t 1).val ≠ (t 2).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht13 : (t 1).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht23 : (t 2).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have hr0lt : (s 0).val < 4 := (s 0).isLt
      have hr1lt : (s 1).val < 4 := (s 1).isLt
      have hc0lt : (t 0).val < 4 := (t 0).isLt
      have hc1lt : (t 1).val < 4 := (t 1).isLt
      have hc2lt : (t 2).val < 4 := (t 2).isLt
      have hc3lt : (t 3).val < 4 := (t 3).isLt
      rcases (⟨_, rfl⟩ : ∃ r0, (s 0).val = r0) with ⟨r0, hr0e⟩
      rcases (⟨_, rfl⟩ : ∃ r1, (s 1).val = r1) with ⟨r1, hr1e⟩
      rcases (⟨_, rfl⟩ : ∃ c0, (t 0).val = c0) with ⟨c0, hc0e⟩
      rcases (⟨_, rfl⟩ : ∃ c1, (t 1).val = c1) with ⟨c1, hc1e⟩
      rcases (⟨_, rfl⟩ : ∃ c2, (t 2).val = c2) with ⟨c2, hc2e⟩
      rcases (⟨_, rfl⟩ : ∃ c3, (t 3).val = c3) with ⟨c3, hc3e⟩
      rw [hr0e] at hr0lt hs01 e00 e01 e02 e03
      rw [hr1e] at hr1lt hs01 ⊢
      rw [hc0e] at hc0lt ht01 ht02 ht03 e00 ⊢
      rw [hc1e] at hc1lt ht01 ht12 ht13 e01 ⊢
      rw [hc2e] at hc2lt ht02 ht12 ht23 e02 ⊢
      rw [hc3e] at hc3lt ht03 ht13 ht23 e03 ⊢
      clear hr0e hr1e hc0e hc1e hc2e hc3e e0
      interval_cases r0 <;>
        (interval_cases c0 <;> simp only [Mv] at e00 <;> ((try (have := hd1z (by omega))); (try omega))) <;>
        (interval_cases c1 <;> (try exact absurd rfl ht01) <;> simp only [Mv] at e01 <;> (try omega)) <;>
        (interval_cases c2 <;> (try exact absurd rfl ht02) <;> (try exact absurd rfl ht12) <;> simp only [Mv] at e02 <;> (try omega)) <;>
        (interval_cases c3 <;> (try exact absurd rfl ht03) <;> (try exact absurd rfl ht13) <;> (try exact absurd rfl ht23) <;> simp only [Mv] at e03 <;> (try omega)) <;>
        (interval_cases r1 <;> (try exact absurd rfl hs01) <;> simp only [Mv] <;> first | omega | (have := hd1z (by omega); omega) | (have := h34eq (by omega); omega) | (have h_d1 := hd1z (by omega); have := h34eq (by omega); omega))
    · intro e0 e1
      have ⟨e00, e01, e02, e03⟩ := row0_eq_unpack e0
      simp only [row, List.cons.injEq, and_true] at e1
      obtain ⟨e10, e11, e12, e13⟩ := e1
      rw [row, row, list4_lt_iff]
      simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33] at e10 e11 e12 e13 ⊢
      simp only [M_eq_Mv] at e00 e01 e02 e03 e10 e11 e12 e13 ⊢
      have hs01 : (s 0).val ≠ (s 1).val := Fin.val_ne_of_ne (s.injective.ne (by decide))
      have hs02 : (s 0).val ≠ (s 2).val := Fin.val_ne_of_ne (s.injective.ne (by decide))
      have hs12 : (s 1).val ≠ (s 2).val := Fin.val_ne_of_ne (s.injective.ne (by decide))
      have ht01 : (t 0).val ≠ (t 1).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht02 : (t 0).val ≠ (t 2).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht03 : (t 0).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht12 : (t 1).val ≠ (t 2).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht13 : (t 1).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht23 : (t 2).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have hr0lt : (s 0).val < 4 := (s 0).isLt
      have hr1lt : (s 1).val < 4 := (s 1).isLt
      have hr2lt : (s 2).val < 4 := (s 2).isLt
      have hc0lt : (t 0).val < 4 := (t 0).isLt
      have hc1lt : (t 1).val < 4 := (t 1).isLt
      have hc2lt : (t 2).val < 4 := (t 2).isLt
      have hc3lt : (t 3).val < 4 := (t 3).isLt
      rcases (⟨_, rfl⟩ : ∃ r0, (s 0).val = r0) with ⟨r0, hr0e⟩
      rcases (⟨_, rfl⟩ : ∃ r1, (s 1).val = r1) with ⟨r1, hr1e⟩
      rcases (⟨_, rfl⟩ : ∃ r2, (s 2).val = r2) with ⟨r2, hr2e⟩
      rcases (⟨_, rfl⟩ : ∃ c0, (t 0).val = c0) with ⟨c0, hc0e⟩
      rcases (⟨_, rfl⟩ : ∃ c1, (t 1).val = c1) with ⟨c1, hc1e⟩
      rcases (⟨_, rfl⟩ : ∃ c2, (t 2).val = c2) with ⟨c2, hc2e⟩
      rcases (⟨_, rfl⟩ : ∃ c3, (t 3).val = c3) with ⟨c3, hc3e⟩
      rw [hr0e] at hr0lt hs01 hs02 e00 e01 e02 e03
      rw [hr1e] at hr1lt hs01 hs12 e10 e11 e12 e13
      rw [hr2e] at hr2lt hs02 hs12 ⊢
      rw [hc0e] at hc0lt ht01 ht02 ht03 e00 e10 ⊢
      rw [hc1e] at hc1lt ht01 ht12 ht13 e01 e11 ⊢
      rw [hc2e] at hc2lt ht02 ht12 ht23 e02 e12 ⊢
      rw [hc3e] at hc3lt ht03 ht13 ht23 e03 e13 ⊢
      clear hr0e hr1e hr2e hc0e hc1e hc2e hc3e e0
      interval_cases r0 <;>
        (interval_cases c0 <;> simp only [Mv] at e00 <;> ((try (have := hd1z (by omega))); (try omega))) <;>
        (interval_cases c1 <;> (try exact absurd rfl ht01) <;> simp only [Mv] at e01 <;> (try omega)) <;>
        (interval_cases c2 <;> (try exact absurd rfl ht02) <;> (try exact absurd rfl ht12) <;> simp only [Mv] at e02 <;> (try omega)) <;>
        (interval_cases c3 <;> (try exact absurd rfl ht03) <;> (try exact absurd rfl ht13) <;> (try exact absurd rfl ht23) <;> simp only [Mv] at e03 <;> (try omega)) <;>
        (interval_cases r1 <;> (try exact absurd rfl hs01) <;> simp only [Mv] at e10 e11 e12 e13 <;> (try omega)) <;>
        (interval_cases r2 <;> (try exact absurd rfl hs02) <;> (try exact absurd rfl hs12) <;> simp only [Mv] <;> first | omega | (have := hd1z (by omega); omega) | (have := h34eq (by omega); omega) | (have h_d1 := hd1z (by omega); have := h34eq (by omega); omega))
    · exact not_row3_lt (by omega) (by omega) (by omega) s t

noncomputable def GF3 : PowerSeries ℤ := PowerSeries.mk fun n => ((P3 n).ncard : ℤ)

lemma P3_ncard (n : ℕ) :
    ((P3 n).ncard : ℤ) = coeff n ((Gfl2 3 - 1) + Xz ^ 9 * G0 9 * Gfl2 3 +
      Xz ^ 6 * G0 9 * G0 3 * G1 3 + Xz ^ 12 * G0 9 * G0 3 * G1 3) := by
  let SA : Set Six := {x | ∃ m t, 0 < m ∧ 3 * m = n ∧ t < m / 2 + 1 ∧
      x = ![m, m, m, m, m, m - t]}
  let SB : Set Six := {x | ∃ u w t, 9 * u + 3 * w + 9 = n ∧ t < w / 2 + 1 ∧
      x = ![3 * u + w + 3, 3 * u + w + 3, 3 * u + w + 3, 2 * u + w + 2, 2 * u + w + 2, 2 * u + w + 2 - t]}
  let SC0 : Set Six := {x | ∃ a b p t, 9 * a + 3 * b + 3 * p + 6 = n ∧ t < p + 1 ∧
      x = ![3 * a + b + p + 2, 3 * a + b + p + 2, 3 * a + b + p + 2, 2 * a + p + 1, 2 * a + p + 2 * b + 2, 2 * a + 1 + t]}
  let SC1 : Set Six := {x | ∃ a b p t, 9 * a + 3 * b + 3 * p + 12 = n ∧ t < p + 1 ∧
      x = ![3 * a + b + p + 4, 3 * a + b + p + 4, 3 * a + b + p + 4, 2 * a + p + 2, 2 * a + p + 2 * b + 4, 2 * a + 2 + t]}
  have hun : P3 n = SA ∪ SB ∪ SC0 ∪ SC1 := by
    ext x
    simp only [Set.mem_union, SA, SB, SC0, SC1, Set.mem_setOf_eq, mem_P3_iff]
    constructor
    · rintro ⟨m, hm, h3m, hx0, hx1, hx2, h1, hd13, h34, hd12, hd13', hd15, h2, h3, hd1z, h34eq⟩
      by_cases hz : x 3 + x 4 = 2 * m
      · obtain ⟨e3, e4⟩ := hd1z hz
        have heq := h34eq (by omega)
        left; left; left
        refine ⟨m, m - x 5, hm, h3m, by omega, ?_⟩
        funext i; fin_cases i <;> simp [hx0, hx1, hx2, e3, e4] <;> omega
      · by_cases heq34 : x 3 = x 4
        · have heq := h34eq heq34
          left; left; right
          refine ⟨m - x 3 - 1, 3 * x 3 - 2 * m, x 3 - x 5, by omega, by omega, ?_⟩
          funext i; fin_cases i <;> simp [hx0, hx1, hx2] <;> omega
        · set d := 2 * m - (x 3 + x 4) - 1
          set p := x 3 - (2 * m - (x 3 + x 4))
          set q := x 4 - x 3 - 1
          have h2m : 3 * d + 2 * p + q + 4 = 2 * m := by omega
          by_cases hpar : d % 2 = 0
          · left; right
            refine ⟨d / 2, q / 2, p, x 5 - (2 * m - (x 3 + x 4)), by omega, by omega, ?_⟩
            funext i; fin_cases i <;> simp [hx0, hx1, hx2] <;> omega
          · right
            refine ⟨d / 2, q / 2, p, x 5 - (2 * m - (x 3 + x 4)), by omega, by omega, ?_⟩
            funext i; fin_cases i <;> simp [hx0, hx1, hx2] <;> omega
    · rintro (((⟨m, t, hm, h3m, ht, rfl⟩ | ⟨u, w, t, hn, ht, rfl⟩) | ⟨a, b, p, t, hn, ht, rfl⟩) | ⟨a, b, p, t, hn, ht, rfl⟩)
      · refine ⟨m, hm, h3m, rfl, rfl, rfl, ?_⟩
        simp only [Elem3, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ => ⟨trivial, trivial⟩, fun _ => by omega⟩
      · refine ⟨3 * u + w + 3, by omega, by omega, rfl, rfl, rfl, ?_⟩
        simp only [Elem3, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ => by omega, fun _ => by omega⟩
      · refine ⟨3 * a + b + p + 2, by omega, by omega, rfl, rfl, rfl, ?_⟩
        simp only [Elem3, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ => by omega, fun _ => by omega⟩
      · refine ⟨3 * a + b + p + 4, by omega, by omega, rfl, rfl, rfl, ?_⟩
        simp only [Elem3, vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ => by omega, fun _ => by omega⟩
  have hAB : Disjoint SA SB := by
    rw [Set.disjoint_left]; rintro x ⟨m, t, _, _, _, rfl⟩ ⟨u, w, t', _, _, h⟩
    have e0 := congrFun h 0; have e3 := congrFun h 3; simp at e0 e3; omega
  have hABC0 : Disjoint (SA ∪ SB) SC0 := by
    rw [Set.disjoint_left]; rintro x (⟨m, _, _, _, _, rfl⟩ | ⟨u, w, _, _, _, rfl⟩) ⟨a, b, p, _, _, _, h⟩
    · have e3 := congrFun h 3; have e4 := congrFun h 4; simp at e3 e4; omega
    · have e3 := congrFun h 3; have e4 := congrFun h 4; simp at e3 e4; omega
  have hABC1 : Disjoint (SA ∪ SB ∪ SC0) SC1 := by
    rw [Set.disjoint_left]
    rintro x ((⟨m, _, _, _, _, rfl⟩ | ⟨u, w, _, _, _, rfl⟩) | ⟨a, b, p, _, _, _, rfl⟩) ⟨a', b', p', _, _, _, h⟩
    · have e3 := congrFun h 3; have e4 := congrFun h 4; simp at e3 e4; omega
    · have e3 := congrFun h 3; have e4 := congrFun h 4; simp at e3 e4; omega
    · have e0 := congrFun h 0; have e3 := congrFun h 3; have e4 := congrFun h 4
      simp at e0 e3 e4; omega
  -- Count SA
  let FA : Finset (ℕ × ℕ) :=
    ((range (n + 1)).filter (fun m => 0 < m ∧ 3 * m = n)).biUnion
      (fun m => mkMap (range (m / 2 + 1)) (fun t => (m, t)) (fun a b h => by simpa using h))
  have hSA : SA = (fun q : ℕ × ℕ => ![q.1, q.1, q.1, q.1, q.1, q.1 - q.2]) '' (FA : Set _) := by
    ext x; simp only [SA, FA, Set.mem_image, Finset.mem_coe, Finset.mem_biUnion, mem_filter,
      mem_range, mem_mkMap, Set.mem_setOf_eq]
    constructor
    · rintro ⟨m, t, hm, h3m, ht, rfl⟩; exact ⟨(m, t), ⟨m, ⟨by omega, hm, h3m⟩, t, ht, rfl⟩, rfl⟩
    · rintro ⟨⟨m, t⟩, ⟨m', ⟨_, hm, h3m⟩, t', ht, heq⟩, rfl⟩
      cases heq; exact ⟨m, t, hm, h3m, ht, rfl⟩
  have hinjA : Set.InjOn (fun q : ℕ × ℕ => (![q.1, q.1, q.1, q.1, q.1, q.1 - q.2] : Six)) (FA : Set _) := by
    rintro ⟨m1, t1⟩ h1 ⟨m2, t2⟩ h2 h
    simp only [FA, Finset.mem_coe, Finset.mem_biUnion, mem_filter, mem_range, mem_mkMap, Prod.mk.injEq] at h1 h2
    obtain ⟨_, _, _, ht1, rfl, rfl⟩ := h1; obtain ⟨_, _, _, ht2, rfl, rfl⟩ := h2
    have e0 := congrFun h 0; have e5 := congrFun h 5; simp at e0 e5
    exact Prod.ext e0 (by omega)
  have hcA : (SA.ncard : ℤ) = coeff n (Gfl2 3 - 1) := by
    rw [hSA, Set.ncard_image_of_injOn hinjA, Set.ncard_coe_finset, map_sub, Gfl2, coeff_mkStep, coeff_one]
    have hcardA : FA.card = ∑ m ∈ range (n + 1), if 0 < m ∧ 3 * m = n then m / 2 + 1 else 0 := by
      dsimp only [FA]; rw [Finset.card_biUnion]
      · simp only [card_mkMap, Finset.card_range, Finset.sum_filter]
      · intro a _ b _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; rintro x h1 h2
        simp only [mem_mkMap] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2; exact hne (congrArg Prod.fst h2).symm
    rw [hcardA]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · rw [if_neg hn0, sub_zero]
      by_cases hd : 3 ∣ n
      · rw [if_pos hd]
        obtain ⟨m, rfl⟩ := hd
        have hm : 0 < m := by omega
        rw [Nat.mul_div_cancel_left m (by decide : 0 < 3)]
        have hsum : (∑ k ∈ range (3 * m + 1), if 0 < k ∧ 3 * k = 3 * m then k / 2 + 1 else 0) = m / 2 + 1 := by
          rw [Finset.sum_eq_single m]
          · simp [hm]
          · intro b _ hne; rw [if_neg]; omega
          · intro hm'; rw [mem_range] at hm'; omega
        rw [hsum]
      · rw [if_neg hd]
        have hsum : (∑ k ∈ range (n + 1), if 0 < k ∧ 3 * k = n then k / 2 + 1 else 0) = 0 := by
          apply Finset.sum_eq_zero; intro k _; rw [if_neg]; rintro ⟨_, hk⟩; exact hd ⟨k, hk.symm⟩
        rw [hsum]; simp
  -- Count SB
  let FB : Finset ((ℕ × ℕ) × ℕ) :=
    (((range (n + 1)) ×ˢ (range (n + 1))).filter (fun p => 9 * p.1 + 3 * p.2 + 9 = n)).biUnion
      (fun p => mkMap (range (p.2 / 2 + 1)) (fun t => (p, t)) (fun a b h => by simpa using h))
  have hSB : SB = (fun q : (ℕ × ℕ) × ℕ =>
      ![3 * q.1.1 + q.1.2 + 3, 3 * q.1.1 + q.1.2 + 3, 3 * q.1.1 + q.1.2 + 3,
        2 * q.1.1 + q.1.2 + 2, 2 * q.1.1 + q.1.2 + 2, 2 * q.1.1 + q.1.2 + 2 - q.2]) '' (FB : Set _) := by
    ext x; simp only [SB, FB, Set.mem_image, Finset.mem_coe, Finset.mem_biUnion, mem_filter,
      mem_product, mem_range, mem_mkMap, Set.mem_setOf_eq]
    constructor
    · rintro ⟨u, w, t, hn, ht, rfl⟩; exact ⟨((u, w), t), ⟨(u, w), ⟨⟨by dsimp; omega, by dsimp; omega⟩, hn⟩, t, ht, rfl⟩, rfl⟩
    · rintro ⟨⟨⟨u, w⟩, t⟩, ⟨⟨u', w'⟩, ⟨_, hn⟩, t', ht, heq⟩, rfl⟩
      cases heq; exact ⟨u, w, t, hn, ht, rfl⟩
  have hinjB : Set.InjOn (fun q : (ℕ × ℕ) × ℕ =>
      (![3 * q.1.1 + q.1.2 + 3, 3 * q.1.1 + q.1.2 + 3, 3 * q.1.1 + q.1.2 + 3,
        2 * q.1.1 + q.1.2 + 2, 2 * q.1.1 + q.1.2 + 2, 2 * q.1.1 + q.1.2 + 2 - q.2] : Six)) (FB : Set _) := by
    rintro ⟨⟨u1, w1⟩, t1⟩ h1 ⟨⟨u2, w2⟩, t2⟩ h2 h
    simp only [FB, Finset.mem_coe, Finset.mem_biUnion, mem_filter, mem_product, mem_range,
      mem_mkMap, Prod.mk.injEq] at h1 h2
    obtain ⟨_, _, _, ht1, ⟨rfl, rfl⟩, rfl⟩ := h1; obtain ⟨_, _, _, ht2, ⟨rfl, rfl⟩, rfl⟩ := h2
    dsimp only at h
    have e0 := congrFun h 0; have e3 := congrFun h 3; have e5 := congrFun h 5; simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5] at e0 e3 e5
    simp only [Prod.mk.injEq]; repeat (any_goals apply And.intro); all_goals omega
  have hcB : (SB.ncard : ℤ) = coeff n (Xz ^ 9 * G0 9 * Gfl2 3) := by
    rw [hSB, Set.ncard_image_of_injOn hinjB, Set.ncard_coe_finset]
    have hcardB : FB.card = ∑ u ∈ range (n + 1), ∑ w ∈ range (n + 1),
        if 9 * u + 3 * w + 9 = n then w / 2 + 1 else 0 := by
      dsimp only [FB]; rw [Finset.card_biUnion]
      · simp only [card_mkMap, Finset.card_range, Finset.sum_filter, Finset.sum_product]
      · intro a _ b _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; rintro x h1 h2
        simp only [mem_mkMap] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2; exact hne (congrArg Prod.fst h2).symm
    rw [hcardB]
    simp only [G0, G1, G2, Gk, Gk2, Gfl2]
    rw [coeff_S2 (by decide : 0 < 9) (by decide : 0 < 3)]
    push_cast
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro w _
    split_ifs <;> first | (exfalso; omega) | ring
  -- Count SC0
  let FC0 : Finset (((ℕ × ℕ) × ℕ) × ℕ) :=
    ((((range (n + 1)) ×ˢ (range (n + 1))) ×ˢ (range (n + 1))).filter
      (fun p => 9 * p.1.1 + 3 * p.1.2 + 3 * p.2 + 6 = n)).biUnion
      (fun p => mkMap (range (p.2 + 1)) (fun t => (p, t)) (fun a b h => by simpa using h))
  have hSC0 : SC0 = (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      ![3 * q.1.1.1 + q.1.1.2 + q.1.2 + 2, 3 * q.1.1.1 + q.1.1.2 + q.1.2 + 2, 3 * q.1.1.1 + q.1.1.2 + q.1.2 + 2,
        2 * q.1.1.1 + q.1.2 + 1, 2 * q.1.1.1 + q.1.2 + 2 * q.1.1.2 + 2, 2 * q.1.1.1 + 1 + q.2]) '' (FC0 : Set _) := by
    ext x; simp only [SC0, FC0, Set.mem_image, Finset.mem_coe, Finset.mem_biUnion, mem_filter,
      mem_product, mem_range, mem_mkMap, Set.mem_setOf_eq]
    constructor
    · rintro ⟨a, b, p, t, hn, ht, rfl⟩
      exact ⟨(((a, b), p), t), ⟨((a, b), p), ⟨⟨⟨by dsimp; omega, by dsimp; omega⟩, by dsimp; omega⟩, hn⟩, t, ht, rfl⟩, rfl⟩
    · rintro ⟨⟨⟨⟨a, b⟩, p⟩, t⟩, ⟨⟨⟨a', b'⟩, p'⟩, ⟨_, hn⟩, t', ht, heq⟩, rfl⟩
      cases heq; exact ⟨a, b, p, t, hn, ht, rfl⟩
  have hinjC0 : Function.Injective (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      (![3 * q.1.1.1 + q.1.1.2 + q.1.2 + 2, 3 * q.1.1.1 + q.1.1.2 + q.1.2 + 2, 3 * q.1.1.1 + q.1.1.2 + q.1.2 + 2,
        2 * q.1.1.1 + q.1.2 + 1, 2 * q.1.1.1 + q.1.2 + 2 * q.1.1.2 + 2, 2 * q.1.1.1 + 1 + q.2] : Six)) := by
    rintro ⟨⟨⟨a1, b1⟩, p1⟩, t1⟩ ⟨⟨⟨a2, b2⟩, p2⟩, t2⟩ h
    dsimp only at h
    have e0 := congrFun h 0; have e3 := congrFun h 3; have e4 := congrFun h 4; have e5 := congrFun h 5
    simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5] at e0 e3 e4 e5
    simp only [Prod.mk.injEq]; repeat (any_goals apply And.intro); all_goals omega
  have hcC0 : (SC0.ncard : ℤ) = coeff n (Xz ^ 6 * G0 9 * G0 3 * G1 3) := by
    rw [hSC0, Set.ncard_image_of_injective _ hinjC0, Set.ncard_coe_finset]
    have hcardC0 : FC0.card = ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ p ∈ range (n + 1),
        if 9 * a + 3 * b + 3 * p + 6 = n then p + 1 else 0 := by
      dsimp only [FC0]; rw [Finset.card_biUnion]
      · simp only [card_mkMap, Finset.card_range, Finset.sum_filter, Finset.sum_product]
      · intro x _ y _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; rintro z h1 h2
        simp only [mem_mkMap] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2; exact hne (congrArg Prod.fst h2).symm
    rw [hcardC0]
    simp only [G0, G1, G2, Gk, Gk2, Gfl2]
    rw [coeff_S3 (by decide : 0 < 9) (by decide : 0 < 3) (by decide : 0 < 3)]
    push_cast
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro p _
    split_ifs <;> first | (exfalso; omega) | ring
  -- Count SC1
  let FC1 : Finset (((ℕ × ℕ) × ℕ) × ℕ) :=
    ((((range (n + 1)) ×ˢ (range (n + 1))) ×ˢ (range (n + 1))).filter
      (fun p => 9 * p.1.1 + 3 * p.1.2 + 3 * p.2 + 12 = n)).biUnion
      (fun p => mkMap (range (p.2 + 1)) (fun t => (p, t)) (fun a b h => by simpa using h))
  have hSC1 : SC1 = (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      ![3 * q.1.1.1 + q.1.1.2 + q.1.2 + 4, 3 * q.1.1.1 + q.1.1.2 + q.1.2 + 4, 3 * q.1.1.1 + q.1.1.2 + q.1.2 + 4,
        2 * q.1.1.1 + q.1.2 + 2, 2 * q.1.1.1 + q.1.2 + 2 * q.1.1.2 + 4, 2 * q.1.1.1 + 2 + q.2]) '' (FC1 : Set _) := by
    ext x; simp only [SC1, FC1, Set.mem_image, Finset.mem_coe, Finset.mem_biUnion, mem_filter,
      mem_product, mem_range, mem_mkMap, Set.mem_setOf_eq]
    constructor
    · rintro ⟨a, b, p, t, hn, ht, rfl⟩
      exact ⟨(((a, b), p), t), ⟨((a, b), p), ⟨⟨⟨by dsimp; omega, by dsimp; omega⟩, by dsimp; omega⟩, hn⟩, t, ht, rfl⟩, rfl⟩
    · rintro ⟨⟨⟨⟨a, b⟩, p⟩, t⟩, ⟨⟨⟨a', b'⟩, p'⟩, ⟨_, hn⟩, t', ht, heq⟩, rfl⟩
      cases heq; exact ⟨a, b, p, t, hn, ht, rfl⟩
  have hinjC1 : Function.Injective (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      (![3 * q.1.1.1 + q.1.1.2 + q.1.2 + 4, 3 * q.1.1.1 + q.1.1.2 + q.1.2 + 4, 3 * q.1.1.1 + q.1.1.2 + q.1.2 + 4,
        2 * q.1.1.1 + q.1.2 + 2, 2 * q.1.1.1 + q.1.2 + 2 * q.1.1.2 + 4, 2 * q.1.1.1 + 2 + q.2] : Six)) := by
    rintro ⟨⟨⟨a1, b1⟩, p1⟩, t1⟩ ⟨⟨⟨a2, b2⟩, p2⟩, t2⟩ h
    dsimp only at h
    have e0 := congrFun h 0; have e3 := congrFun h 3; have e4 := congrFun h 4; have e5 := congrFun h 5
    simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5] at e0 e3 e4 e5
    simp only [Prod.mk.injEq]; repeat (any_goals apply And.intro); all_goals omega
  have hcC1 : (SC1.ncard : ℤ) = coeff n (Xz ^ 12 * G0 9 * G0 3 * G1 3) := by
    rw [hSC1, Set.ncard_image_of_injective _ hinjC1, Set.ncard_coe_finset]
    have hcardC1 : FC1.card = ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ p ∈ range (n + 1),
        if 9 * a + 3 * b + 3 * p + 12 = n then p + 1 else 0 := by
      dsimp only [FC1]; rw [Finset.card_biUnion]
      · simp only [card_mkMap, Finset.card_range, Finset.sum_filter, Finset.sum_product]
      · intro x _ y _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; rintro z h1 h2
        simp only [mem_mkMap] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2; exact hne (congrArg Prod.fst h2).symm
    rw [hcardC1]
    simp only [G0, G1, G2, Gk, Gk2, Gfl2]
    rw [coeff_S3 (by decide : 0 < 9) (by decide : 0 < 3) (by decide : 0 < 3)]
    push_cast
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro p _
    split_ifs <;> first | (exfalso; omega) | ring
  have hfinA : SA.Finite := by rw [hSA]; exact (Finset.finite_toSet FA).image _
  have hfinB : SB.Finite := by rw [hSB]; exact (Finset.finite_toSet FB).image _
  have hfinC0 : SC0.Finite := by rw [hSC0]; exact (Finset.finite_toSet FC0).image _
  have hfinC1 : SC1.Finite := by rw [hSC1]; exact (Finset.finite_toSet FC1).image _
  rw [hun, Set.ncard_union_eq hABC1 ((hfinA.union hfinB).union hfinC0) hfinC1,
      Set.ncard_union_eq hABC0 (hfinA.union hfinB) hfinC0,
      Set.ncard_union_eq hAB hfinA hfinB]
  push_cast
  rw [hcA, hcB, hcC0, hcC1, map_add, map_add, map_add]

lemma GF3_eq : GF3 = (Gfl2 3 - 1) + Xz ^ 9 * G0 9 * Gfl2 3 +
    Xz ^ 6 * G0 9 * G0 3 * G1 3 + Xz ^ 12 * G0 9 * G0 3 * G1 3 := by
  ext n; simp only [GF3, coeff_mk]; exact P3_ncard n

lemma GF3_mul_Q : GF3 * Qpoly =
    (1 - (1 - Xz ^ 3) * (1 - Xz ^ 6)) * ((1 - Xz) ^ 3 * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 2 * (1 + Xz ^ 3 + Xz ^ 6)) +
    Xz ^ 9 * ((1 - Xz) ^ 2 * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 + Xz + Xz ^ 2)) +
    (Xz ^ 6 + Xz ^ 12) * ((1 - Xz) * (1 + Xz) ^ 4 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2)) := by
  rw [GF3_eq]
  have h3 := hG0 (by decide : 0 < 3)
  have h9 := hG0 (by decide : 0 < 9)
  have h31 := hG1 (by decide : 0 < 3)
  have h3f : Gfl2 3 * (1 - Xz ^ 3) * (1 - Xz ^ 6) = 1 := hGfl2 (by decide : 0 < 3)
  have t1 : (Gfl2 3 - 1) * Qpoly =
      (1 - (1 - Xz ^ 3) * (1 - Xz ^ 6)) * ((1 - Xz) ^ 3 * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 2 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc (Gfl2 3 - 1) * Qpoly
        = ((Gfl2 3 * (1 - Xz ^ 3) * (1 - Xz ^ 6)) - (1 - Xz ^ 3) * (1 - Xz ^ 6)) *
            ((1 - Xz) ^ 3 * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 2 * (1 + Xz ^ 3 + Xz ^ 6)) := by
            unfold Qpoly; ring
      _ = _ := by rw [h3f]
  have t2 : Xz ^ 9 * G0 9 * Gfl2 3 * Qpoly =
      Xz ^ 9 * ((1 - Xz) ^ 2 * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 + Xz + Xz ^ 2)) := by
    calc _ = (G0 9 * (1 - Xz ^ 9)) * (Gfl2 3 * (1 - Xz ^ 3) * (1 - Xz ^ 6)) *
            (Xz ^ 9 * ((1 - Xz) ^ 2 * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 + Xz + Xz ^ 2))) := by
            unfold Qpoly; ring
      _ = _ := by rw [h9, h3f]; ring
  have t3 : (Xz ^ 6 * G0 9 * G0 3 * G1 3 + Xz ^ 12 * G0 9 * G0 3 * G1 3) * Qpoly =
      (Xz ^ 6 + Xz ^ 12) * ((1 - Xz) * (1 + Xz) ^ 4 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2)) := by
    calc _ = (G0 9 * (1 - Xz ^ 9)) * (G0 3 * (1 - Xz ^ 3)) * (G1 3 * (1 - Xz ^ 3) ^ 2) *
            ((Xz ^ 6 + Xz ^ 12) * ((1 - Xz) * (1 + Xz) ^ 4 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2))) := by
            unfold Qpoly; ring
      _ = _ := by rw [h9, h3, h31]; ring
  calc _ = (Gfl2 3 - 1) * Qpoly + Xz ^ 9 * G0 9 * Gfl2 3 * Qpoly +
            (Xz ^ 6 * G0 9 * G0 3 * G1 3 + Xz ^ 12 * G0 9 * G0 3 * G1 3) * Qpoly := by ring
    _ = _ := by rw [t1, t2, t3]

/-! ### Section 6: Pattern P4 (`0 = x0 < x1 < x2`) -/

def Elem4 (x1 x2 x3 x4 x5 : ℕ) : Prop :=
  x3 + x5 ≤ x2 ∧ x4 + x5 ≤ x1 ∧ 1 ≤ x3 ∧
  (x4 = 0 → (x1 < x3 ∧ 1 ≤ x5) ∨ (x3 = x1 ∧ x5 = x1) ∨ (x3 = x2 ∧ x5 = 0))

set_option maxHeartbeats 600000 in
lemma mem_P4_iff (n : ℕ) (x : Six) :
    x ∈ P4 n ↔ x 0 = 0 ∧ 0 < x 1 ∧ x 1 < x 2 ∧ x 1 + x 2 = n ∧ Elem4 (x 1) (x 2) (x 3) (x 4) (x 5) := by
  constructor
  · rintro ⟨⟨⟨h1, h2, h3, hlex⟩, hn, _⟩, hx0, hx1pos, hx12⟩
    refine ⟨hx0, hx1pos, hx12, by omega, by omega, by omega, ?_, ?_⟩
    · by_contra h3z
      have hx3 : x 3 = 0 := by omega
      by_cases hx4lt : x 4 < x 1
      · apply hlex (mkP ![1, 0, 2, 3] ![1, 0, 2, 3]) (mkP ![0, 2, 3, 1] ![0, 3, 1, 2])
        apply flat_lt_of_row0
        simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33, M_mk_00, M_mk_01, M_mk_02, M_mk_03, M_mk_10, M_mk_11, M_mk_12, M_mk_13, M_mk_20, M_mk_21, M_mk_22, M_mk_23, M_mk_30, M_mk_31, M_mk_32, M_mk_33]
        by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
      · have hx4 : x 4 = x 1 := by omega
        have hx5 : x 5 = 0 := by omega
        apply hlex (mkP ![0, 2, 1, 3] ![0, 2, 1, 3]) (mkP ![1, 0, 2, 3] ![1, 0, 2, 3])
        apply flat_lt_of_row1
        · simp [row, mkP, hx0]
        · simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33]
          by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
    · intro hx4
      have h3ge : x 1 ≤ x 3 := by
        by_contra hlt
        apply hlex (mkP ![1, 0, 2, 3] ![1, 0, 2, 3]) (mkP ![0, 3, 2, 1] ![0, 3, 2, 1])
        apply flat_lt_of_row0
        simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33, M_mk_00, M_mk_01, M_mk_02, M_mk_03, M_mk_10, M_mk_11, M_mk_12, M_mk_13, M_mk_20, M_mk_21, M_mk_22, M_mk_23, M_mk_30, M_mk_31, M_mk_32, M_mk_33]
        by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
      by_cases h3eq : x 3 = x 1
      · right; left
        have hx5eq : x 5 = x 1 := by
          by_contra hne
          have hlt : x 5 < x 1 := by omega
          apply hlex (mkP ![0, 3, 1, 2] ![0, 2, 3, 1]) (mkP ![1, 0, 2, 3] ![1, 0, 2, 3])
          apply flat_lt_of_row1
          · simp [row, mkP, hx0]
          · simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33, M_mk_00, M_mk_01, M_mk_02, M_mk_03, M_mk_10, M_mk_11, M_mk_12, M_mk_13, M_mk_20, M_mk_21, M_mk_22, M_mk_23, M_mk_30, M_mk_31, M_mk_32, M_mk_33]
            by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
        exact ⟨h3eq, hx5eq⟩
      · by_cases hx5z : x 5 = 0
        · right; right
          have hx3eq : x 3 = x 2 := by
            by_contra hne
            have hlt : x 3 < x 2 := by omega
            apply hlex (mkP ![3, 0, 1, 2] ![1, 2, 3, 0]) (mkP ![1, 2, 3, 0] ![3, 0, 1, 2])
            apply flat_lt_of_row1
            · simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33, M_mk_00, M_mk_01, M_mk_02, M_mk_03, M_mk_10, M_mk_11, M_mk_12, M_mk_13, M_mk_20, M_mk_21, M_mk_22, M_mk_23, M_mk_30, M_mk_31, M_mk_32, M_mk_33, List.cons.injEq, and_true]
              repeat' constructor <;> omega
            · simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33, M_mk_00, M_mk_01, M_mk_02, M_mk_03, M_mk_10, M_mk_11, M_mk_12, M_mk_13, M_mk_20, M_mk_21, M_mk_22, M_mk_23, M_mk_30, M_mk_31, M_mk_32, M_mk_33]
              by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
          exact ⟨hx3eq, hx5z⟩
        · left; exact ⟨by omega, by omega⟩
  · rintro ⟨hx0, hx1pos, hx12, hn, h2, h3, h3pos, h4z⟩
    have h1 : x 3 + x 4 ≤ x 1 + x 2 := by omega
    refine ⟨⟨⟨h1, by omega, by omega, ?_⟩, by omega, by simp [reg, hx0]⟩, hx0, hx1pos, hx12⟩
    rw [imp_iff_not_or] at h4z
    intro s t
    apply not_flat_lt_of_rows
    · (obtain ⟨v_hs0, hs0⟩ : ∃ v : Fin 4, s 0 = v := ⟨s 0, rfl⟩; fin_cases v_hs0)
      · simp only [row, M_00, M_01, M_02, M_03]; rw [hs0]; exact perm4_row_ge_explicit (M x 0) (M_00 x) (M_01 x) (M_02 x) (M_03 x) t (by omega)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)
      · simp only [row, M_00, M_01, M_02, M_03]; rw [hs0]; exact perm4_row_ge_explicit (M x 1) (M_10 x) (M_11 x) (M_12 x) (M_13 x) t (by omega)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)
      · simp only [row, M_00, M_01, M_02, M_03]; rw [hs0]; exact perm4_row_ge_explicit (M x 2) (M_20 x) (M_21 x) (M_22 x) (M_23 x) t (by omega)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)
      · simp only [row, M_00, M_01, M_02, M_03]; rw [hs0]; exact perm4_row_ge_explicit (M x 3) (M_30 x) (M_31 x) (M_32 x) (M_33 x) t (by omega)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)
    · intro e0
      have ⟨e00, e01, e02, e03⟩ := row0_eq_unpack e0
      rw [row, row, list4_lt_iff]
      simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33]
      simp only [M_eq_Mv] at e00 e01 e02 e03 ⊢
      have hs01 : (s 0).val ≠ (s 1).val := Fin.val_ne_of_ne (s.injective.ne (by decide))
      have ht01 : (t 0).val ≠ (t 1).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht02 : (t 0).val ≠ (t 2).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht03 : (t 0).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht12 : (t 1).val ≠ (t 2).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht13 : (t 1).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht23 : (t 2).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have hr0lt : (s 0).val < 4 := (s 0).isLt
      have hr1lt : (s 1).val < 4 := (s 1).isLt
      have hc0lt : (t 0).val < 4 := (t 0).isLt
      have hc1lt : (t 1).val < 4 := (t 1).isLt
      have hc2lt : (t 2).val < 4 := (t 2).isLt
      have hc3lt : (t 3).val < 4 := (t 3).isLt
      rcases (⟨_, rfl⟩ : ∃ r0, (s 0).val = r0) with ⟨r0, hr0e⟩
      rcases (⟨_, rfl⟩ : ∃ r1, (s 1).val = r1) with ⟨r1, hr1e⟩
      rcases (⟨_, rfl⟩ : ∃ c0, (t 0).val = c0) with ⟨c0, hc0e⟩
      rcases (⟨_, rfl⟩ : ∃ c1, (t 1).val = c1) with ⟨c1, hc1e⟩
      rcases (⟨_, rfl⟩ : ∃ c2, (t 2).val = c2) with ⟨c2, hc2e⟩
      rcases (⟨_, rfl⟩ : ∃ c3, (t 3).val = c3) with ⟨c3, hc3e⟩
      rw [hr0e] at hr0lt hs01 e00 e01 e02 e03
      rw [hr1e] at hr1lt hs01 ⊢
      rw [hc0e] at hc0lt ht01 ht02 ht03 e00 ⊢
      rw [hc1e] at hc1lt ht01 ht12 ht13 e01 ⊢
      rw [hc2e] at hc2lt ht02 ht12 ht23 e02 ⊢
      rw [hc3e] at hc3lt ht03 ht13 ht23 e03 ⊢
      clear hr0e hr1e hc0e hc1e hc2e hc3e e0
      interval_cases r0 <;>
        (interval_cases c0 <;> simp only [Mv] at e00 <;> (try omega)) <;>
        (interval_cases c1 <;> (try exact absurd rfl ht01) <;> simp only [Mv] at e01 <;> (try omega)) <;>
        (interval_cases c2 <;> (try exact absurd rfl ht02) <;> (try exact absurd rfl ht12) <;> simp only [Mv] at e02 <;> (try omega)) <;>
        (interval_cases c3 <;> (try exact absurd rfl ht03) <;> (try exact absurd rfl ht13) <;> (try exact absurd rfl ht23) <;> simp only [Mv] at e03 <;> (try omega)) <;>
        (interval_cases r1 <;> (try exact absurd rfl hs01) <;> simp only [Mv] <;> omega)
    · intro e0 e1
      have ⟨e00, e01, e02, e03⟩ := row0_eq_unpack e0
      simp only [row, List.cons.injEq, and_true] at e1
      obtain ⟨e10, e11, e12, e13⟩ := e1
      rw [row, row, list4_lt_iff]
      simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33] at e10 e11 e12 e13 ⊢
      simp only [M_eq_Mv] at e00 e01 e02 e03 e10 e11 e12 e13 ⊢
      have hs01 : (s 0).val ≠ (s 1).val := Fin.val_ne_of_ne (s.injective.ne (by decide))
      have hs02 : (s 0).val ≠ (s 2).val := Fin.val_ne_of_ne (s.injective.ne (by decide))
      have hs12 : (s 1).val ≠ (s 2).val := Fin.val_ne_of_ne (s.injective.ne (by decide))
      have ht01 : (t 0).val ≠ (t 1).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht02 : (t 0).val ≠ (t 2).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht03 : (t 0).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht12 : (t 1).val ≠ (t 2).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht13 : (t 1).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht23 : (t 2).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have hr0lt : (s 0).val < 4 := (s 0).isLt
      have hr1lt : (s 1).val < 4 := (s 1).isLt
      have hr2lt : (s 2).val < 4 := (s 2).isLt
      have hc0lt : (t 0).val < 4 := (t 0).isLt
      have hc1lt : (t 1).val < 4 := (t 1).isLt
      have hc2lt : (t 2).val < 4 := (t 2).isLt
      have hc3lt : (t 3).val < 4 := (t 3).isLt
      rcases (⟨_, rfl⟩ : ∃ r0, (s 0).val = r0) with ⟨r0, hr0e⟩
      rcases (⟨_, rfl⟩ : ∃ r1, (s 1).val = r1) with ⟨r1, hr1e⟩
      rcases (⟨_, rfl⟩ : ∃ r2, (s 2).val = r2) with ⟨r2, hr2e⟩
      rcases (⟨_, rfl⟩ : ∃ c0, (t 0).val = c0) with ⟨c0, hc0e⟩
      rcases (⟨_, rfl⟩ : ∃ c1, (t 1).val = c1) with ⟨c1, hc1e⟩
      rcases (⟨_, rfl⟩ : ∃ c2, (t 2).val = c2) with ⟨c2, hc2e⟩
      rcases (⟨_, rfl⟩ : ∃ c3, (t 3).val = c3) with ⟨c3, hc3e⟩
      rw [hr0e] at hr0lt hs01 hs02 e00 e01 e02 e03
      rw [hr1e] at hr1lt hs01 hs12 e10 e11 e12 e13
      rw [hr2e] at hr2lt hs02 hs12 ⊢
      rw [hc0e] at hc0lt ht01 ht02 ht03 e00 e10 ⊢
      rw [hc1e] at hc1lt ht01 ht12 ht13 e01 e11 ⊢
      rw [hc2e] at hc2lt ht02 ht12 ht23 e02 e12 ⊢
      rw [hc3e] at hc3lt ht03 ht13 ht23 e03 e13 ⊢
      clear hr0e hr1e hr2e hc0e hc1e hc2e hc3e e0
      interval_cases r0 <;>
        (interval_cases c0 <;> simp only [Mv] at e00 <;> (try omega)) <;>
        (interval_cases c1 <;> (try exact absurd rfl ht01) <;> simp only [Mv] at e01 <;> (try omega)) <;>
        (interval_cases c2 <;> (try exact absurd rfl ht02) <;> (try exact absurd rfl ht12) <;> simp only [Mv] at e02 <;> (try omega)) <;>
        (interval_cases c3 <;> (try exact absurd rfl ht03) <;> (try exact absurd rfl ht13) <;> (try exact absurd rfl ht23) <;> simp only [Mv] at e03 <;> (try omega)) <;>
        (interval_cases r1 <;> (try exact absurd rfl hs01) <;> simp only [Mv] at e10 e11 e12 e13 <;> (try omega)) <;>
        (interval_cases r2 <;> (try exact absurd rfl hs02) <;> (try exact absurd rfl hs12) <;> simp only [Mv] <;> omega)
    · exact not_row3_lt h1 (by omega) (by omega) s t

noncomputable def GF4 : PowerSeries ℤ := PowerSeries.mk fun n => ((P4 n).ncard : ℤ)

lemma P4_ncard (n : ℕ) :
    ((P4 n).ncard : ℤ) = coeff n (Xz ^ 1 * G0 2 * Gk2 2 * G0 1 + G0 2 * Gk 2 * Gk 1 +
      Xz ^ 3 * G0 2 * G0 1 + Xz ^ 3 * G0 3 * G0 1 + Xz ^ 3 * G0 3 * G0 2 * Gk 1) := by
  let SA1 : Set Six := {x | ∃ u p q t0 t1, 2 * u + 2 * p + q + 1 = n ∧ t0 < p ∧ t1 < p ∧
      x = ![0, u + p, u + p + q + 1, t0 + 1, t1 + 1, u]}
  let SA2 : Set Six := {x | ∃ u p q t0 t1, 2 * u + 2 * p + q = n ∧ t0 < p ∧ t1 < q ∧
      x = ![0, u + p, u + p + q, p + t1 + 1, t0 + 1, u]}
  let SB1 : Set Six := {x | ∃ p q, 2 * p + q + 3 = n ∧
      x = ![0, p + 1, p + q + 2, p + q + 2, 0, 0]}
  let SB2 : Set Six := {x | ∃ p r, 3 * p + r + 3 = n ∧
      x = ![0, p + 1, 2 * p + r + 2, p + 1, 0, p + 1]}
  let SB3 : Set Six := {x | ∃ a b c t, 3 * a + 2 * b + c + 3 = n ∧ t < c ∧
      x = ![0, a + b + 1, 2 * a + b + c + 2, a + b + t + 2, 0, a + 1]}
  have hun : P4 n = SA1 ∪ SA2 ∪ SB1 ∪ SB2 ∪ SB3 := by
    ext x
    simp only [Set.mem_union, SA1, SA2, SB1, SB2, SB3, Set.mem_setOf_eq, mem_P4_iff, Elem4]
    constructor
    · rintro ⟨hx0, hx1pos, hx12, hn, h2, h3, h3pos, h4z⟩
      by_cases hx4 : x 4 = 0
      · rcases h4z hx4 with ⟨h13, h5pos⟩ | ⟨h31, h51⟩ | ⟨h32, h5z⟩
        · right
          refine ⟨x 5 - 1, x 1 - x 5, x 2 - x 1 - x 5, x 3 - x 1 - 1, by omega, by omega, ?_⟩
          funext i; fin_cases i <;> simp [hx0, hx4] <;> omega
        · left; right
          refine ⟨x 1 - 1, x 2 - 2 * x 1, by omega, ?_⟩
          funext i; fin_cases i <;> simp [hx0, hx4, h31, h51] <;> omega
        · left; left; right
          refine ⟨x 1 - 1, x 2 - x 1 - 1, by omega, ?_⟩
          funext i; fin_cases i <;> simp [hx0, hx4, h32, h5z] <;> omega
      · by_cases hlt : x 3 ≤ x 1 - x 5
        · left; left; left; left
          refine ⟨x 5, x 1 - x 5, x 2 - x 1 - 1, x 3 - 1, x 4 - 1, by omega, by omega, by omega, ?_⟩
          funext i; fin_cases i <;> simp [hx0] <;> omega
        · left; left; left; right
          refine ⟨x 5, x 1 - x 5, x 2 - x 1, x 4 - 1, x 3 - (x 1 - x 5) - 1, by omega, by omega, by omega, ?_⟩
          funext i; fin_cases i <;> simp [hx0] <;> omega
    · rintro ((((⟨u, p, q, t0, t1, hn, ht0, ht1, rfl⟩ | ⟨u, p, q, t0, t1, hn, ht0, ht1, rfl⟩) |
        ⟨p, q, hn, rfl⟩) | ⟨p, r, hn, rfl⟩) | ⟨a, b, c, t, hn, ht, rfl⟩)
      · simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]
        exact ⟨trivial, by omega, by omega, by omega, by omega, by omega, by omega, fun h => by omega⟩
      · simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]
        exact ⟨trivial, by omega, by omega, by omega, by omega, by omega, by omega, fun h => by omega⟩
      · simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]
        exact ⟨trivial, by omega, by omega, by omega, by omega, by omega, by omega, fun _ => Or.inr (Or.inr ⟨trivial, trivial⟩)⟩
      · simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]
        exact ⟨trivial, by omega, by omega, by omega, by omega, by omega, by omega, fun _ => Or.inr (Or.inl ⟨trivial, trivial⟩)⟩
      · simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]
        exact ⟨trivial, by omega, by omega, by omega, by omega, by omega, by omega, fun _ => Or.inl ⟨by omega, by omega⟩⟩
  -- Pairwise disjointness
  have dA12 : Disjoint SA1 SA2 := by
    rw [Set.disjoint_left]
    rintro x ⟨u, p, q, t0, t1, _, ht0, _, rfl⟩ ⟨u', p', q', t0', t1', _, _, _, h⟩
    have e1 := congrFun h 1; have e3 := congrFun h 3; have e5 := congrFun h 5
    simp at e1 e3 e5; omega
  have dAB1 : Disjoint (SA1 ∪ SA2) SB1 := by
    rw [Set.disjoint_left]
    rintro x (⟨_, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩) ⟨_, _, _, h⟩ <;>
      (have e4 := congrFun h 4; simp at e4)
  have dAB2 : Disjoint (SA1 ∪ SA2 ∪ SB1) SB2 := by
    rw [Set.disjoint_left]
    rintro x ((⟨_, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩) | ⟨_, _, _, rfl⟩) ⟨_, _, _, h⟩
    · have e4 := congrFun h 4; simp at e4
    · have e4 := congrFun h 4; simp at e4
    · have e5 := congrFun h 5; simp at e5
  have dAB3 : Disjoint (SA1 ∪ SA2 ∪ SB1 ∪ SB2) SB3 := by
    rw [Set.disjoint_left]
    rintro x (((⟨_, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩) | ⟨_, _, _, rfl⟩) | ⟨_, _, _, rfl⟩) ⟨_, _, _, _, _, _, h⟩
    · have e4 := congrFun h 4; simp at e4
    · have e4 := congrFun h 4; simp at e4
    · have e5 := congrFun h 5; simp at e5
    · have e1 := congrFun h 1; have e3 := congrFun h 3; simp at e1 e3; omega
  -- Count SA1
  let FA1 : Finset (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) :=
    ((((range (n + 1)) ×ˢ (range (n + 1))) ×ˢ (range (n + 1))).filter
      (fun p => 2 * p.1.1 + 2 * p.1.2 + p.2 + 1 = n)).biUnion
      (fun p => mkMap (range p.1.2 ×ˢ range p.1.2) (fun t => (p, t)) (fun a b h => by simpa using h))
  have hSA1 : SA1 = (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
      ![0, q.1.1.1 + q.1.1.2, q.1.1.1 + q.1.1.2 + q.1.2 + 1, q.2.1 + 1, q.2.2 + 1, q.1.1.1]) '' (FA1 : Set _) := by
    ext x; simp only [SA1, FA1, Set.mem_image, Finset.mem_coe, Finset.mem_biUnion, mem_filter,
      mem_product, mem_range, mem_mkMap, Set.mem_setOf_eq]
    constructor
    · rintro ⟨u, p, q, t0, t1, hn, ht0, ht1, rfl⟩
      exact ⟨(((u, p), q), (t0, t1)), ⟨((u, p), q), ⟨⟨⟨by dsimp; omega, by dsimp; omega⟩, by dsimp; omega⟩, hn⟩, (t0, t1), ⟨ht0, ht1⟩, rfl⟩, rfl⟩
    · rintro ⟨⟨⟨⟨u, p⟩, q⟩, ⟨t0, t1⟩⟩, ⟨⟨⟨u', p'⟩, q'⟩, ⟨_, hn⟩, ⟨t0', t1'⟩, ⟨ht0, ht1⟩, heq⟩, rfl⟩
      cases heq
      exact ⟨u, p, q, t0, t1, hn, ht0, ht1, rfl⟩
  have hinjA1 : Function.Injective (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
      (![0, q.1.1.1 + q.1.1.2, q.1.1.1 + q.1.1.2 + q.1.2 + 1, q.2.1 + 1, q.2.2 + 1, q.1.1.1] : Six)) := by
    rintro ⟨⟨⟨u1, p1⟩, q1⟩, ⟨a1, b1⟩⟩ ⟨⟨⟨u2, p2⟩, q2⟩, ⟨a2, b2⟩⟩ h
    dsimp only at h
    have e1 := congrFun h 1; have e2 := congrFun h 2; have e3 := congrFun h 3; have e4 := congrFun h 4; have e5 := congrFun h 5
    simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5] at e1 e2 e3 e4 e5
    simp only [Prod.mk.injEq]; repeat (any_goals apply And.intro); all_goals omega
  have hcA1 : (SA1.ncard : ℤ) = coeff n (Xz ^ 1 * G0 2 * Gk2 2 * G0 1) := by
    rw [hSA1, Set.ncard_image_of_injective _ hinjA1, Set.ncard_coe_finset]
    have hcard : FA1.card = ∑ u ∈ range (n + 1), ∑ p ∈ range (n + 1), ∑ q ∈ range (n + 1),
        if 2 * u + 2 * p + q + 1 = n then p * p else 0 := by
      dsimp only [FA1]; rw [Finset.card_biUnion]
      · simp only [card_mkMap, Finset.card_product, Finset.card_range, Finset.sum_filter, Finset.sum_product]
      · intro x _ y _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; rintro z h1 h2
        simp only [mem_mkMap] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2; exact hne (congrArg Prod.fst h2).symm
    rw [hcard]
    simp only [G0, G1, G2, Gk, Gk2, Gfl2]
    rw [coeff_S3 (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1)]
    push_cast
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro q _
    split_ifs <;> first | (exfalso; omega) | ring
  -- Count SA2
  let FA2 : Finset (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) :=
    ((((range (n + 1)) ×ˢ (range (n + 1))) ×ˢ (range (n + 1))).filter
      (fun p => 2 * p.1.1 + 2 * p.1.2 + p.2 = n)).biUnion
      (fun p => mkMap (range p.1.2 ×ˢ range p.2) (fun t => (p, t)) (fun a b h => by simpa using h))
  have hSA2 : SA2 = (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
      ![0, q.1.1.1 + q.1.1.2, q.1.1.1 + q.1.1.2 + q.1.2, q.1.1.2 + q.2.2 + 1, q.2.1 + 1, q.1.1.1]) '' (FA2 : Set _) := by
    ext x; simp only [SA2, FA2, Set.mem_image, Finset.mem_coe, Finset.mem_biUnion, mem_filter,
      mem_product, mem_range, mem_mkMap, Set.mem_setOf_eq]
    constructor
    · rintro ⟨u, p, q, t0, t1, hn, ht0, ht1, rfl⟩
      exact ⟨(((u, p), q), (t0, t1)), ⟨((u, p), q), ⟨⟨⟨by dsimp; omega, by dsimp; omega⟩, by dsimp; omega⟩, hn⟩, (t0, t1), ⟨ht0, ht1⟩, rfl⟩, rfl⟩
    · rintro ⟨⟨⟨⟨u, p⟩, q⟩, ⟨t0, t1⟩⟩, ⟨⟨⟨u', p'⟩, q'⟩, ⟨_, hn⟩, ⟨t0', t1'⟩, ⟨ht0, ht1⟩, heq⟩, rfl⟩
      cases heq
      exact ⟨u, p, q, t0, t1, hn, ht0, ht1, rfl⟩
  have hinjA2 : Function.Injective (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
      (![0, q.1.1.1 + q.1.1.2, q.1.1.1 + q.1.1.2 + q.1.2, q.1.1.2 + q.2.2 + 1, q.2.1 + 1, q.1.1.1] : Six)) := by
    rintro ⟨⟨⟨u1, p1⟩, q1⟩, ⟨a1, b1⟩⟩ ⟨⟨⟨u2, p2⟩, q2⟩, ⟨a2, b2⟩⟩ h
    dsimp only at h
    have e1 := congrFun h 1; have e2 := congrFun h 2; have e3 := congrFun h 3; have e4 := congrFun h 4; have e5 := congrFun h 5
    simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5] at e1 e2 e3 e4 e5
    simp only [Prod.mk.injEq]; repeat (any_goals apply And.intro); all_goals omega
  have hcA2 : (SA2.ncard : ℤ) = coeff n (G0 2 * Gk 2 * Gk 1) := by
    rw [hSA2, Set.ncard_image_of_injective _ hinjA2, Set.ncard_coe_finset]
    have hcard : FA2.card = ∑ u ∈ range (n + 1), ∑ p ∈ range (n + 1), ∑ q ∈ range (n + 1),
        if 2 * u + 2 * p + q = n then p * q else 0 := by
      dsimp only [FA2]; rw [Finset.card_biUnion]
      · simp only [card_mkMap, Finset.card_product, Finset.card_range, Finset.sum_filter, Finset.sum_product]
      · intro x _ y _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; rintro z h1 h2
        simp only [mem_mkMap] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2; exact hne (congrArg Prod.fst h2).symm
    have hpow0 : G0 2 * Gk 2 * Gk 1 = Xz ^ 0 * G0 2 * Gk 2 * Gk 1 := by simp
    rw [hcard, hpow0]
    simp only [G0, G1, G2, Gk, Gk2, Gfl2]
    rw [coeff_S3 (by decide : 0 < 2) (by decide : 0 < 2) (by decide : 0 < 1)]
    push_cast
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro q _
    split_ifs <;> first | (exfalso; omega) | ring
  -- Count SB1
  let FB1 : Finset (ℕ × ℕ) := ((range (n + 1)) ×ˢ (range (n + 1))).filter (fun p => 2 * p.1 + p.2 + 3 = n)
  have hSB1 : SB1 = (fun p : ℕ × ℕ => ![0, p.1 + 1, p.1 + p.2 + 2, p.1 + p.2 + 2, 0, 0]) '' (FB1 : Set _) := by
    ext x; simp only [SB1, FB1, Set.mem_image, Finset.mem_coe, mem_filter, mem_product, mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨p, q, hn, rfl⟩; exact ⟨(p, q), ⟨⟨by dsimp; omega, by dsimp; omega⟩, hn⟩, rfl⟩
    · rintro ⟨⟨p, q⟩, ⟨_, hn⟩, rfl⟩; exact ⟨p, q, hn, rfl⟩
  have hinjB1 : Function.Injective (fun p : ℕ × ℕ => (![0, p.1 + 1, p.1 + p.2 + 2, p.1 + p.2 + 2, 0, 0] : Six)) := by
    rintro ⟨p1, q1⟩ ⟨p2, q2⟩ h; have e1 := congrFun h 1; have e2 := congrFun h 2; simp at e1 e2; exact Prod.ext (by omega) (by omega)
  have hcB1 : (SB1.ncard : ℤ) = coeff n (Xz ^ 3 * G0 2 * G0 1) := by
    rw [hSB1, Set.ncard_image_of_injective _ hinjB1, Set.ncard_coe_finset]
    simp only [G0, G1, G2, Gk, Gk2, Gfl2]
    rw [coeff_S2 (by decide : 0 < 2) (by decide : 0 < 1)]
    simp only [FB1, Finset.card_filter, Finset.sum_product, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, one_mul, one_mul]
  -- Count SB2
  let FB2 : Finset (ℕ × ℕ) := ((range (n + 1)) ×ˢ (range (n + 1))).filter (fun p => 3 * p.1 + p.2 + 3 = n)
  have hSB2 : SB2 = (fun p : ℕ × ℕ => ![0, p.1 + 1, 2 * p.1 + p.2 + 2, p.1 + 1, 0, p.1 + 1]) '' (FB2 : Set _) := by
    ext x; simp only [SB2, FB2, Set.mem_image, Finset.mem_coe, mem_filter, mem_product, mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨p, r, hn, rfl⟩; exact ⟨(p, r), ⟨⟨by dsimp; omega, by dsimp; omega⟩, hn⟩, rfl⟩
    · rintro ⟨⟨p, r⟩, ⟨_, hn⟩, rfl⟩; exact ⟨p, r, hn, rfl⟩
  have hinjB2 : Function.Injective (fun p : ℕ × ℕ => (![0, p.1 + 1, 2 * p.1 + p.2 + 2, p.1 + 1, 0, p.1 + 1] : Six)) := by
    rintro ⟨p1, r1⟩ ⟨p2, r2⟩ h; have e1 := congrFun h 1; have e2 := congrFun h 2; simp at e1 e2; exact Prod.ext (by omega) (by omega)
  have hcB2 : (SB2.ncard : ℤ) = coeff n (Xz ^ 3 * G0 3 * G0 1) := by
    rw [hSB2, Set.ncard_image_of_injective _ hinjB2, Set.ncard_coe_finset]
    simp only [G0, G1, G2, Gk, Gk2, Gfl2]
    rw [coeff_S2 (by decide : 0 < 3) (by decide : 0 < 1)]
    simp only [FB2, Finset.card_filter, Finset.sum_product, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, one_mul, one_mul]
  -- Count SB3
  let FB3 : Finset (((ℕ × ℕ) × ℕ) × ℕ) :=
    ((((range (n + 1)) ×ˢ (range (n + 1))) ×ˢ (range (n + 1))).filter
      (fun p => 3 * p.1.1 + 2 * p.1.2 + p.2 + 3 = n)).biUnion
      (fun p => mkMap (range p.2) (fun t => (p, t)) (fun a b h => by simpa using h))
  have hSB3 : SB3 = (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      ![0, q.1.1.1 + q.1.1.2 + 1, 2 * q.1.1.1 + q.1.1.2 + q.1.2 + 2, q.1.1.1 + q.1.1.2 + q.2 + 2, 0, q.1.1.1 + 1]) '' (FB3 : Set _) := by
    ext x; simp only [SB3, FB3, Set.mem_image, Finset.mem_coe, Finset.mem_biUnion, mem_filter,
      mem_product, mem_range, mem_mkMap, Set.mem_setOf_eq]
    constructor
    · rintro ⟨a, b, c, t, hn, ht, rfl⟩
      exact ⟨(((a, b), c), t), ⟨((a, b), c), ⟨⟨⟨by dsimp; omega, by dsimp; omega⟩, by dsimp; omega⟩, hn⟩, t, ht, rfl⟩, rfl⟩
    · rintro ⟨⟨⟨⟨a, b⟩, c⟩, t⟩, ⟨⟨⟨a', b'⟩, c'⟩, ⟨_, hn⟩, t', ht, heq⟩, rfl⟩
      cases heq; exact ⟨a, b, c, t, hn, ht, rfl⟩
  have hinjB3 : Function.Injective (fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      (![0, q.1.1.1 + q.1.1.2 + 1, 2 * q.1.1.1 + q.1.1.2 + q.1.2 + 2, q.1.1.1 + q.1.1.2 + q.2 + 2, 0, q.1.1.1 + 1] : Six)) := by
    rintro ⟨⟨⟨a1, b1⟩, c1⟩, t1⟩ ⟨⟨⟨a2, b2⟩, c2⟩, t2⟩ h
    dsimp only at h
    have e1 := congrFun h 1; have e2 := congrFun h 2; have e3 := congrFun h 3; have e5 := congrFun h 5
    simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5] at e1 e2 e3 e5
    simp only [Prod.mk.injEq]; repeat (any_goals apply And.intro); all_goals omega
  have hcB3 : (SB3.ncard : ℤ) = coeff n (Xz ^ 3 * G0 3 * G0 2 * Gk 1) := by
    rw [hSB3, Set.ncard_image_of_injective _ hinjB3, Set.ncard_coe_finset]
    have hcard : FB3.card = ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ c ∈ range (n + 1),
        if 3 * a + 2 * b + c + 3 = n then c else 0 := by
      dsimp only [FB3]; rw [Finset.card_biUnion]
      · simp only [card_mkMap, Finset.card_range, Finset.sum_filter, Finset.sum_product]
      · intro x _ y _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; rintro z h1 h2
        simp only [mem_mkMap] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2; exact hne (congrArg Prod.fst h2).symm
    rw [hcard]
    simp only [G0, G1, G2, Gk, Gk2, Gfl2]
    rw [coeff_S3 (by decide : 0 < 3) (by decide : 0 < 2) (by decide : 0 < 1)]
    push_cast
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    split_ifs <;> first | (exfalso; omega) | ring
  have hfA1 : SA1.Finite := by rw [hSA1]; exact (Finset.finite_toSet FA1).image _
  have hfA2 : SA2.Finite := by rw [hSA2]; exact (Finset.finite_toSet FA2).image _
  have hfB1 : SB1.Finite := by rw [hSB1]; exact (Finset.finite_toSet FB1).image _
  have hfB2 : SB2.Finite := by rw [hSB2]; exact (Finset.finite_toSet FB2).image _
  have hfB3 : SB3.Finite := by rw [hSB3]; exact (Finset.finite_toSet FB3).image _
  rw [hun, Set.ncard_union_eq dAB3 (((hfA1.union hfA2).union hfB1).union hfB2) hfB3,
      Set.ncard_union_eq dAB2 ((hfA1.union hfA2).union hfB1) hfB2,
      Set.ncard_union_eq dAB1 (hfA1.union hfA2) hfB1,
      Set.ncard_union_eq dA12 hfA1 hfA2]
  push_cast
  rw [hcA1, hcA2, hcB1, hcB2, hcB3, map_add, map_add, map_add, map_add]

lemma GF4_eq : GF4 = Xz ^ 1 * G0 2 * Gk2 2 * G0 1 + G0 2 * Gk 2 * Gk 1 +
    Xz ^ 3 * G0 2 * G0 1 + Xz ^ 3 * G0 3 * G0 1 + Xz ^ 3 * G0 3 * G0 2 * Gk 1 := by
  ext n; simp only [GF4, coeff_mk]; exact P4_ncard n

lemma GF4_mul_Q : GF4 * Qpoly =
    Xz ^ 3 * (1 + Xz ^ 2) * ((1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 4 * (1 + Xz ^ 3 + Xz ^ 6)) +
    Xz ^ 3 * ((1 + Xz) * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 4 * (1 + Xz ^ 3 + Xz ^ 6)) +
    Xz ^ 3 * ((1 - Xz) ^ 3 * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 4 * (1 + Xz ^ 3 + Xz ^ 6)) +
    Xz ^ 3 * ((1 - Xz) ^ 3 * (1 + Xz) ^ 4 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6)) +
    Xz ^ 4 * ((1 - Xz) * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6)) := by
  rw [GF4_eq]
  have h1 := hG0 (by decide : 0 < 1); simp only [pow_one] at h1
  have h2 := hG0 (by decide : 0 < 2)
  have h3 := hG0 (by decide : 0 < 3)
  have hk1 := hGk (by decide : 0 < 1); simp only [pow_one] at hk1
  have hk2 := hGk (by decide : 0 < 2)
  have hk22 := hGk2 (by decide : 0 < 2)
  have t1 : Xz ^ 1 * G0 2 * Gk2 2 * G0 1 * Qpoly =
      Xz ^ 3 * (1 + Xz ^ 2) * ((1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 4 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (G0 2 * (1 - Xz ^ 2)) * (Gk2 2 * (1 - Xz ^ 2) ^ 3) * (G0 1 * (1 - Xz)) *
            (Xz * ((1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 4 * (1 + Xz ^ 3 + Xz ^ 6))) := by
            unfold Qpoly; ring
      _ = _ := by rw [h2, hk22, h1]; ring
  have t2 : G0 2 * Gk 2 * Gk 1 * Qpoly =
      Xz ^ 3 * ((1 + Xz) * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 4 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (G0 2 * (1 - Xz ^ 2)) * (Gk 2 * (1 - Xz ^ 2) ^ 2) * (Gk 1 * (1 - Xz) ^ 2) *
            ((1 + Xz) * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 4 * (1 + Xz ^ 3 + Xz ^ 6)) := by
            unfold Qpoly; ring
      _ = _ := by rw [h2, hk2, hk1]; ring
  have t3 : Xz ^ 3 * G0 2 * G0 1 * Qpoly =
      Xz ^ 3 * ((1 - Xz) ^ 3 * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 4 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (G0 2 * (1 - Xz ^ 2)) * (G0 1 * (1 - Xz)) *
            (Xz ^ 3 * ((1 - Xz) ^ 3 * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 4 * (1 + Xz ^ 3 + Xz ^ 6))) := by
            unfold Qpoly; ring
      _ = _ := by rw [h2, h1]; ring
  have t4 : Xz ^ 3 * G0 3 * G0 1 * Qpoly =
      Xz ^ 3 * ((1 - Xz) ^ 3 * (1 + Xz) ^ 4 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (G0 3 * (1 - Xz ^ 3)) * (G0 1 * (1 - Xz)) *
            (Xz ^ 3 * ((1 - Xz) ^ 3 * (1 + Xz) ^ 4 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6))) := by
            unfold Qpoly; ring
      _ = _ := by rw [h3, h1]; ring
  have t5 : Xz ^ 3 * G0 3 * G0 2 * Gk 1 * Qpoly =
      Xz ^ 4 * ((1 - Xz) * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (G0 3 * (1 - Xz ^ 3)) * (G0 2 * (1 - Xz ^ 2)) * (Gk 1 * (1 - Xz) ^ 2) *
            (Xz ^ 3 * ((1 - Xz) * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6))) := by
            unfold Qpoly; ring
      _ = _ := by rw [h3, h2, hk1]; ring
  rw [add_mul, add_mul, add_mul, add_mul, t1, t2, t3, t4, t5]

/-! Universal zero-wall inequalities for any `adm x` (reused by P0, P1, P2). -/
lemma adm_zero_walls {x : Six} (h : adm x) :
    (x 3 + x 4 = x 1 + x 2 → x 1 ≤ x 3 ∧ x 1 ≤ x 4) ∧
    (x 3 = 0 → x 1 ≤ x 1 + x 2 - (x 3 + x 4) ∧ x 1 ≤ x 4 ∧ x 0 ≤ x 0 + x 2 - (x 3 + x 5) ∧ x 0 ≤ x 5) ∧
    (x 4 = 0 → x 1 ≤ x 1 + x 2 - (x 3 + x 4) ∧ x 1 ≤ x 3 ∧ x 0 ≤ x 0 + x 1 - (x 4 + x 5) ∧ x 0 ≤ x 5) ∧
    (x 3 + x 5 = x 0 + x 2 → x 0 ≤ x 3 ∧ x 0 ≤ x 5) ∧
    (x 5 = 0 → x 0 ≤ x 0 + x 2 - (x 3 + x 5) ∧ x 0 ≤ x 3 ∧ x 0 ≤ x 0 + x 1 - (x 4 + x 5) ∧ x 0 ≤ x 4) ∧
    (x 4 + x 5 = x 0 + x 1 → x 0 ≤ x 4 ∧ x 0 ≤ x 5) := by
  obtain ⟨h1, h2, h3, hlex⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hd1; constructor
    · by_contra hlt; apply hlex (mkP ![1, 0, 2, 3] ![1, 0, 2, 3]) (mkP ![1, 0, 2, 3] ![1, 0, 2, 3])
      apply flat_lt_of_row0; simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33]; by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
    · by_contra hlt; apply hlex (mkP ![1, 0, 2, 3] ![1, 0, 2, 3]) (mkP ![1, 0, 3, 2] ![1, 0, 3, 2])
      apply flat_lt_of_row0; simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33]; by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
  · intro hx3; refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra hlt; apply hlex (mkP ![1, 0, 2, 3] ![1, 0, 2, 3]) (mkP ![2, 0, 1, 3] ![1, 2, 0, 3])
      apply flat_lt_of_row0; simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33]; by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
    · by_contra hlt; apply hlex (mkP ![1, 0, 2, 3] ![1, 0, 2, 3]) (mkP ![2, 0, 3, 1] ![1, 3, 0, 2])
      apply flat_lt_of_row0; simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33]; by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
    · by_contra hlt; apply hlex (mkP ![2, 0, 1, 3] ![1, 2, 0, 3]) (mkP ![1, 2, 0, 3] ![2, 0, 1, 3])
      apply flat_lt_of_row0; simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33]; by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
    · by_contra hlt; apply hlex (mkP ![2, 0, 1, 3] ![1, 2, 0, 3]) (mkP ![1, 3, 0, 2] ![2, 0, 3, 1])
      apply flat_lt_of_row0; simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33]; by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
  · intro hx4; refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra hlt; apply hlex (mkP ![1, 0, 2, 3] ![1, 0, 2, 3]) (mkP ![3, 0, 1, 2] ![1, 2, 3, 0])
      apply flat_lt_of_row0; simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33]; by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
    · by_contra hlt; apply hlex (mkP ![1, 0, 2, 3] ![1, 0, 2, 3]) (mkP ![3, 0, 2, 1] ![1, 3, 2, 0])
      apply flat_lt_of_row0; simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33]; by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
    · by_contra hlt; apply hlex (mkP ![3, 0, 1, 2] ![1, 2, 3, 0]) (mkP ![1, 3, 2, 0] ![3, 0, 2, 1])
      apply flat_lt_of_row0; simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33]; by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
    · by_contra hlt; apply hlex (mkP ![3, 0, 1, 2] ![1, 2, 3, 0]) (mkP ![1, 2, 3, 0] ![3, 0, 1, 2])
      apply flat_lt_of_row0; simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33]; by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
  · intro hd2; constructor
    · by_contra hlt; apply hlex (mkP ![2, 0, 1, 3] ![1, 2, 0, 3]) (mkP ![2, 1, 0, 3] ![2, 1, 0, 3])
      apply flat_lt_of_row0; simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33]; by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
    · by_contra hlt; apply hlex (mkP ![2, 0, 1, 3] ![1, 2, 0, 3]) (mkP ![2, 3, 0, 1] ![2, 3, 0, 1])
      apply flat_lt_of_row0; simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33]; by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
  · intro hx5; refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra hlt; apply hlex (mkP ![2, 0, 1, 3] ![1, 2, 0, 3]) (mkP ![3, 2, 0, 1] ![2, 3, 1, 0])
      apply flat_lt_of_row0; simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33]; by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
    · by_contra hlt; apply hlex (mkP ![2, 0, 1, 3] ![1, 2, 0, 3]) (mkP ![3, 1, 0, 2] ![2, 1, 3, 0])
      apply flat_lt_of_row0; simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33]; by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
    · by_contra hlt; apply hlex (mkP ![3, 0, 1, 2] ![1, 2, 3, 0]) (mkP ![2, 3, 1, 0] ![3, 2, 0, 1])
      apply flat_lt_of_row0; simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33]; by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
    · by_contra hlt; apply hlex (mkP ![3, 0, 1, 2] ![1, 2, 3, 0]) (mkP ![2, 1, 3, 0] ![3, 1, 0, 2])
      apply flat_lt_of_row0; simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33]; by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
  · intro hd3; constructor
    · by_contra hlt; apply hlex (mkP ![3, 0, 1, 2] ![1, 2, 3, 0]) (mkP ![3, 1, 2, 0] ![3, 1, 2, 0])
      apply flat_lt_of_row0; simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33]; by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
    · by_contra hlt; apply hlex (mkP ![3, 0, 1, 2] ![1, 2, 3, 0]) (mkP ![3, 2, 1, 0] ![3, 2, 1, 0])
      apply flat_lt_of_row0; simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33]; by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega

/-! ### Section 7: Pattern P0 (`0 < x0 < x1 < x2`, at least one inner zero) -/

abbrev Elem0 (x0 x1 x2 x3 x4 x5 : ℕ) : Prop :=
  x3 + x4 ≤ x1 + x2 ∧ x3 + x5 ≤ x0 + x2 ∧ x4 + x5 ≤ x0 + x1 ∧
  (x3 = 0 ∨ x4 = 0 ∨ x5 = 0 ∨ x3 + x4 = x1 + x2 ∨ x3 + x5 = x0 + x2 ∨ x4 + x5 = x0 + x1) ∧
  (x3 + x4 = x1 + x2 → x1 ≤ x3 ∧ x1 ≤ x4) ∧
  (x3 = 0 → x1 ≤ x1 + x2 - (x3 + x4) ∧ x1 ≤ x4 ∧ x0 ≤ x0 + x2 - (x3 + x5) ∧ x0 ≤ x5) ∧
  (x4 = 0 → x1 ≤ x1 + x2 - (x3 + x4) ∧ x1 ≤ x3 ∧ x0 ≤ x0 + x1 - (x4 + x5) ∧ x0 ≤ x5) ∧
  (x3 + x5 = x0 + x2 → x0 ≤ x3 ∧ x0 ≤ x5) ∧
  (x5 = 0 → x0 ≤ x0 + x2 - (x3 + x5) ∧ x0 ≤ x3 ∧ x0 ≤ x0 + x1 - (x4 + x5) ∧ x0 ≤ x4) ∧
  (x4 + x5 = x0 + x1 → x0 ≤ x4 ∧ x0 ≤ x5) ∧
  ¬ (x4 = 0 ∧ x5 = x0 ∧ x3 < x2) ∧
  ¬ (x5 = 0 ∧ x3 = x0 ∧ x4 = x1 ∧ x0 + x1 < x2)

set_option maxHeartbeats 2000000 in
lemma mem_P0_iff (n : ℕ) (x : Six) :
    x ∈ P0 n ↔ 0 < x 0 ∧ x 0 < x 1 ∧ x 1 < x 2 ∧ x 0 + x 1 + x 2 = n ∧
      Elem0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  constructor
  · rintro ⟨⟨hadm, hn, hnr⟩, h0, h01, h12⟩
    have hw := adm_zero_walls hadm
    obtain ⟨h1, h2, h3, hlex⟩ := hadm
    refine ⟨h0, h01, h12, hn, h1, h2, h3, ?_, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2, ?_, ?_⟩
    · by_contra hall
      apply hnr
      exact ⟨h0, h01, h12, by omega, by omega, by omega, by omega, by omega, by omega⟩
    · rintro ⟨hx4, hx5, hx3lt⟩
      apply hlex (mkP ![3, 0, 1, 2] ![1, 2, 3, 0]) (mkP ![1, 2, 3, 0] ![3, 0, 1, 2])
      apply flat_lt_of_row1
      · simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33, M_mk_00, M_mk_01, M_mk_02, M_mk_03, M_mk_10, M_mk_11, M_mk_12, M_mk_13, M_mk_20, M_mk_21, M_mk_22, M_mk_23, M_mk_30, M_mk_31, M_mk_32, M_mk_33, List.cons.injEq, and_true]; repeat' constructor <;> omega
      · simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33, M_mk_00, M_mk_01, M_mk_02, M_mk_03, M_mk_10, M_mk_11, M_mk_12, M_mk_13, M_mk_20, M_mk_21, M_mk_22, M_mk_23, M_mk_30, M_mk_31, M_mk_32, M_mk_33]; by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
    · rintro ⟨hx5, hx3, hx4, hsumlt⟩
      apply hlex (mkP ![2, 3, 0, 1] ![2, 3, 0, 1]) (mkP ![3, 1, 0, 2] ![2, 1, 3, 0])
      apply flat_lt_of_row1
      · simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33, M_mk_00, M_mk_01, M_mk_02, M_mk_03, M_mk_10, M_mk_11, M_mk_12, M_mk_13, M_mk_20, M_mk_21, M_mk_22, M_mk_23, M_mk_30, M_mk_31, M_mk_32, M_mk_33, List.cons.injEq, and_true]; exact ⟨hx5, hx3, trivial, by omega⟩
      · simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33, M_mk_00, M_mk_01, M_mk_02, M_mk_03, M_mk_10, M_mk_11, M_mk_12, M_mk_13, M_mk_20, M_mk_21, M_mk_22, M_mk_23, M_mk_30, M_mk_31, M_mk_32, M_mk_33]; by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
  · rintro ⟨h0, h01, h12, hn, h1, h2, h3, hzero, wd1, wx3, wx4, wd2, wx5, wd3, htb1, htb2⟩
    refine ⟨⟨⟨h1, h2, h3, ?_⟩, hn, ?_⟩, h0, h01, h12⟩
    · clear hzero
      intro s t
      apply not_flat_lt_of_rows
      · rw [imp_iff_not_or] at wd1 wx3 wx4 wd2 wx5 wd3
        (obtain ⟨v_hs0, hs0⟩ : ∃ v : Fin 4, s 0 = v := ⟨s 0, rfl⟩; fin_cases v_hs0)
        · simp only [row, M_00, M_01, M_02, M_03]; rw [hs0]; exact perm4_row_ge_explicit (M x 0) (M_00 x) (M_01 x) (M_02 x) (M_03 x) t (by omega)

            (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

            (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

            (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)

            (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)
        · simp only [row, M_00, M_01, M_02, M_03]; rw [hs0]; exact perm4_row_ge_explicit (M x 1) (M_10 x) (M_11 x) (M_12 x) (M_13 x) t (by omega)

            (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

            (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

            (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)

            (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)
        · simp only [row, M_00, M_01, M_02, M_03]; rw [hs0]; exact perm4_row_ge_explicit (M x 2) (M_20 x) (M_21 x) (M_22 x) (M_23 x) t (by omega)

            (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

            (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

            (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)

            (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)
        · simp only [row, M_00, M_01, M_02, M_03]; rw [hs0]; exact perm4_row_ge_explicit (M x 3) (M_30 x) (M_31 x) (M_32 x) (M_33 x) t (by omega)

            (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

            (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

            (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)

            (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)
      · intro e0
        have ⟨e00, e01, e02, e03⟩ := row0_eq_unpack e0
        rw [row, row, list4_lt_iff]
        simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33]
        simp only [M_eq_Mv] at e00 e01 e02 e03 ⊢
        have hs01 : (s 0).val ≠ (s 1).val := Fin.val_ne_of_ne (s.injective.ne (by decide))
        have ht01 : (t 0).val ≠ (t 1).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
        have ht02 : (t 0).val ≠ (t 2).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
        have ht03 : (t 0).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
        have ht12 : (t 1).val ≠ (t 2).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
        have ht13 : (t 1).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
        have ht23 : (t 2).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
        have hr0lt : (s 0).val < 4 := (s 0).isLt
        have hr1lt : (s 1).val < 4 := (s 1).isLt
        have hc0lt : (t 0).val < 4 := (t 0).isLt
        have hc1lt : (t 1).val < 4 := (t 1).isLt
        have hc2lt : (t 2).val < 4 := (t 2).isLt
        have hc3lt : (t 3).val < 4 := (t 3).isLt
        rcases (⟨_, rfl⟩ : ∃ r0, (s 0).val = r0) with ⟨r0, hr0e⟩
        rcases (⟨_, rfl⟩ : ∃ r1, (s 1).val = r1) with ⟨r1, hr1e⟩
        rcases (⟨_, rfl⟩ : ∃ c0, (t 0).val = c0) with ⟨c0, hc0e⟩
        rcases (⟨_, rfl⟩ : ∃ c1, (t 1).val = c1) with ⟨c1, hc1e⟩
        rcases (⟨_, rfl⟩ : ∃ c2, (t 2).val = c2) with ⟨c2, hc2e⟩
        rcases (⟨_, rfl⟩ : ∃ c3, (t 3).val = c3) with ⟨c3, hc3e⟩
        rw [hr0e] at hr0lt hs01 e00 e01 e02 e03
        rw [hr1e] at hr1lt hs01 ⊢
        rw [hc0e] at hc0lt ht01 ht02 ht03 e00 ⊢
        rw [hc1e] at hc1lt ht01 ht12 ht13 e01 ⊢
        rw [hc2e] at hc2lt ht02 ht12 ht23 e02 ⊢
        rw [hc3e] at hc3lt ht03 ht13 ht23 e03 ⊢
        clear hr0e hr1e hc0e hc1e hc2e hc3e e0
        interval_cases r0 <;>
          (interval_cases c0 <;> simp only [Mv] at e00 <;> ((try (have := wd1 (by omega))); (try (have := wx3 (by omega))); (try (have := wx4 (by omega))); (try (have := wd2 (by omega))); (try (have := wx5 (by omega))); (try (have := wd3 (by omega))); (try omega))) <;>
          (interval_cases c1 <;> (try exact absurd rfl ht01) <;> simp only [Mv] at e01 <;> (try omega)) <;>
          (interval_cases c2 <;> (try exact absurd rfl ht02) <;> (try exact absurd rfl ht12) <;> simp only [Mv] at e02 <;> (try omega)) <;>
          (interval_cases c3 <;> (try exact absurd rfl ht03) <;> (try exact absurd rfl ht13) <;> (try exact absurd rfl ht23) <;> simp only [Mv] at e03 <;> ((try (have := wd1 (by omega))); (try (have := wx3 (by omega))); (try (have := wx4 (by omega))); (try (have := wd2 (by omega))); (try (have := wx5 (by omega))); (try (have := wd3 (by omega))); clear wd1 wx3 wx4 wd2 wx5 wd3; (try omega))) <;>
          (interval_cases r1 <;> (try exact absurd rfl hs01) <;> simp only [Mv] <;> first | omega | (have h_tb1 : ¬ x 3 < x 2 := fun h => htb1 ⟨by omega, by omega, h⟩; omega) | (have h_tb2 : ¬ x 0 + x 1 < x 2 := fun h => htb2 ⟨by omega, by omega, by omega, h⟩; omega))
      · intro e0 e1
        clear wd1 wx3 wx4 wd2 wx5 wd3
        have ⟨e00, e01, e02, e03⟩ := row0_eq_unpack e0
        simp only [row, List.cons.injEq, and_true] at e1
        obtain ⟨e10, e11, e12, e13⟩ := e1
        rw [row, row, list4_lt_iff]
        simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33] at e10 e11 e12 e13 ⊢
        simp only [M_eq_Mv] at e00 e01 e02 e03 e10 e11 e12 e13 ⊢
        have hs01 : (s 0).val ≠ (s 1).val := Fin.val_ne_of_ne (s.injective.ne (by decide))
        have hs02 : (s 0).val ≠ (s 2).val := Fin.val_ne_of_ne (s.injective.ne (by decide))
        have hs12 : (s 1).val ≠ (s 2).val := Fin.val_ne_of_ne (s.injective.ne (by decide))
        have ht01 : (t 0).val ≠ (t 1).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
        have ht02 : (t 0).val ≠ (t 2).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
        have ht03 : (t 0).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
        have ht12 : (t 1).val ≠ (t 2).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
        have ht13 : (t 1).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
        have ht23 : (t 2).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
        have hr0lt : (s 0).val < 4 := (s 0).isLt
        have hr1lt : (s 1).val < 4 := (s 1).isLt
        have hr2lt : (s 2).val < 4 := (s 2).isLt
        have hc0lt : (t 0).val < 4 := (t 0).isLt
        have hc1lt : (t 1).val < 4 := (t 1).isLt
        have hc2lt : (t 2).val < 4 := (t 2).isLt
        have hc3lt : (t 3).val < 4 := (t 3).isLt
        rcases (⟨_, rfl⟩ : ∃ r0, (s 0).val = r0) with ⟨r0, hr0e⟩
        rcases (⟨_, rfl⟩ : ∃ r1, (s 1).val = r1) with ⟨r1, hr1e⟩
        rcases (⟨_, rfl⟩ : ∃ r2, (s 2).val = r2) with ⟨r2, hr2e⟩
        rcases (⟨_, rfl⟩ : ∃ c0, (t 0).val = c0) with ⟨c0, hc0e⟩
        rcases (⟨_, rfl⟩ : ∃ c1, (t 1).val = c1) with ⟨c1, hc1e⟩
        rcases (⟨_, rfl⟩ : ∃ c2, (t 2).val = c2) with ⟨c2, hc2e⟩
        rcases (⟨_, rfl⟩ : ∃ c3, (t 3).val = c3) with ⟨c3, hc3e⟩
        rw [hr0e] at hr0lt hs01 hs02 e00 e01 e02 e03
        rw [hr1e] at hr1lt hs01 hs12 e10 e11 e12 e13
        rw [hr2e] at hr2lt hs02 hs12 ⊢
        rw [hc0e] at hc0lt ht01 ht02 ht03 e00 e10 ⊢
        rw [hc1e] at hc1lt ht01 ht12 ht13 e01 e11 ⊢
        rw [hc2e] at hc2lt ht02 ht12 ht23 e02 e12 ⊢
        rw [hc3e] at hc3lt ht03 ht13 ht23 e03 e13 ⊢
        clear hr0e hr1e hr2e hc0e hc1e hc2e hc3e e0
        interval_cases r0 <;>
          (interval_cases c0 <;> simp only [Mv] at e00 <;> (try omega)) <;>
          (interval_cases c1 <;> (try exact absurd rfl ht01) <;> simp only [Mv] at e01 <;> (try omega)) <;>
          (interval_cases c2 <;> (try exact absurd rfl ht02) <;> (try exact absurd rfl ht12) <;> simp only [Mv] at e02 <;> (try omega)) <;>
          (interval_cases c3 <;> (try exact absurd rfl ht03) <;> (try exact absurd rfl ht13) <;> (try exact absurd rfl ht23) <;> simp only [Mv] at e03 <;> (try omega)) <;>
          (interval_cases r1 <;> (try exact absurd rfl hs01) <;> simp only [Mv] at e10 e11 e12 e13 <;> (try omega)) <;>
          (interval_cases r2 <;> (try exact absurd rfl hs02) <;> (try exact absurd rfl hs12) <;> simp only [Mv] <;> first | omega | (have h_tb1 : ¬ x 3 < x 2 := fun h => htb1 ⟨by omega, by omega, h⟩; omega) | (have h_tb2 : ¬ x 0 + x 1 < x 2 := fun h => htb2 ⟨by omega, by omega, by omega, h⟩; omega))
      · exact not_row3_lt h1 h2 h3 s t
    · intro hr; unfold reg at hr; omega

/-! Fiber cardinality for P0 in `(a, b, c)` coordinates (`x0=a+1, x1=a+b+2, x2=a+b+c+3`). -/
def Fiber0 (a b c : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  let x0 := a + 1; let x1 := a + b + 2; let x2 := a + b + c + 3
  ((range (x1 + x2 + 1)) ×ˢ (range (x0 + x1 + 1)) ×ˢ (range (x0 + x1 + 1))).filter
    (fun t => Elem0 x0 x1 x2 t.1 t.2.1 t.2.2)

lemma sum_tri_nat (k : ℕ) : (∑ i ∈ range k, i) = k * (k - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]
      have h1 : 2 ∣ (k + 1) * k := by
        simpa [mul_comm] using (Nat.even_mul_succ_self k).two_dvd
      have h2 : 2 ∣ (k + 2) * (k + 1) := by
        simpa [mul_comm] using (Nat.even_mul_succ_self (k + 1)).two_dvd
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rw [mul_add, Nat.mul_div_cancel' h1, Nat.mul_div_cancel' h2]; ring

lemma tri_add_self (k : ℕ) : k * (k - 1) / 2 + k = k * (k + 1) / 2 := by
  rcases k with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]
    have h1 : 2 ∣ (k + 1) * k := by
      simpa [mul_comm] using (Nat.even_mul_succ_self k).two_dvd
    have h2 : 2 ∣ (k + 1) * (k + 2) := (Nat.even_mul_succ_self (k + 1)).two_dvd
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [mul_add, Nat.mul_div_cancel' h1, Nat.mul_div_cancel' h2]; ring

lemma sum_linear_down (M K : ℕ) (hK : K ≤ M + 1) :
    (∑ u ∈ range K, ((M - u : ℕ) : ℤ)) = (K : ℤ) * (M : ℤ) - (((K * (K - 1) / 2 : ℕ) : ℤ)) := by
  have h1 : ∀ u ∈ range K, ((M - u : ℕ) : ℤ) = (M : ℤ) - (u : ℤ) := by
    intro u hu; rw [mem_range] at hu; omega
  have h2 : (∑ u ∈ range K, ((M - u : ℕ) : ℤ)) = ∑ u ∈ range K, ((M : ℤ) - (u : ℤ)) :=
    Finset.sum_congr rfl h1
  rw [h2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h3 : (∑ u ∈ range K, (u : ℤ)) = ((K * (K - 1) / 2 : ℕ) : ℤ) := by
    rw [← Nat.cast_sum, sum_tri_nat]
  rw [h3]

set_option maxHeartbeats 600000 in
lemma Fiber0_card (a b c : ℕ) :
    ((Fiber0 a b c).card : ℤ) =
      (a : ℤ) ^ 2 + 2 * (a : ℤ) * (b : ℤ) + 3 * (((b * (b + 1) / 2 : ℕ) : ℤ)) +
      3 * (b : ℤ) * (c : ℤ) + 4 * (a : ℤ) + 9 * (b : ℤ) + 5 * (c : ℤ) + 15 -
      (if c + 2 ≤ a then ((a - c - 1 : ℕ) : ℤ) * ((a - c - 2 : ℕ) : ℤ) else 0) +
      (if c + 2 ≤ b then ((((b - c - 1) * (b - c) / 2 : ℕ) : ℤ)) else 0) -
      (if a < c then 1 else 0) := by
  set x0 := a + 1
  set x1 := a + b + 2
  set x2 := a + b + c + 3
  -- Partition Fiber0 into 5 disjoint faces: F1 (d1=0), F2 (d2=0, d1>=1), F3 (d3=0, d1,d2>=1), F5 (x4=0, d1,d2,d3,x3>=1), F6 (x5=0, rest>=1)
  let F1 := (Fiber0 a b c).filter (fun t => t.1 + t.2.1 = x1 + x2)
  let F2 := (Fiber0 a b c).filter (fun t => t.1 + t.2.1 < x1 + x2 ∧ t.1 + t.2.2 = x0 + x2)
  let F3 := (Fiber0 a b c).filter (fun t => t.1 + t.2.1 < x1 + x2 ∧ t.1 + t.2.2 < x0 + x2 ∧ t.2.1 + t.2.2 = x0 + x1)
  let F5 := (Fiber0 a b c).filter (fun t => t.1 + t.2.1 < x1 + x2 ∧ t.1 + t.2.2 < x0 + x2 ∧ t.2.1 + t.2.2 < x0 + x1 ∧ t.2.1 = 0)
  let F6 := (Fiber0 a b c).filter (fun t => t.1 + t.2.1 < x1 + x2 ∧ t.1 + t.2.2 < x0 + x2 ∧ t.2.1 + t.2.2 < x0 + x1 ∧ 0 < t.2.1 ∧ t.2.2 = 0)
  have hpart : Fiber0 a b c = F1 ∪ F2 ∪ F3 ∪ F5 ∪ F6 := by
    ext ⟨x3, x4, x5⟩
    simp only [F1, F2, F3, F5, F6, mem_union, mem_filter]
    constructor
    · intro h
      dsimp only [Fiber0] at h
      have he := (mem_filter.mp h).2
      dsimp only [Elem0] at he
      obtain ⟨h1, h2, h3, hz, _, wx3, _, _, _, _, _, _⟩ := he
      by_cases e1 : x3 + x4 = x1 + x2
      · left; left; left; left; exact ⟨h, e1⟩
      · by_cases e2 : x3 + x5 = x0 + x2
        · left; left; left; right; exact ⟨h, by omega, e2⟩
        · by_cases e3 : x4 + x5 = x0 + x1
          · left; left; right; exact ⟨h, by omega, by omega, e3⟩
          · have hx3p : 0 < x3 := by
              by_contra h3z; have := wx3 (by omega); omega
            by_cases e4 : x4 = 0
            · left; right; exact ⟨h, by omega, by omega, by omega, e4⟩
            · right; exact ⟨h, by omega, by omega, by omega, by omega, by omega⟩
    · rintro ((((h | h) | h) | h) | h) <;> exact h.1
  have hd12 : Disjoint F1 F2 := by rw [Finset.disjoint_left]; rintro t h1 h2; simp only [F1, F2, mem_filter] at h1 h2; omega
  have hd123 : Disjoint (F1 ∪ F2) F3 := by rw [Finset.disjoint_left]; rintro t h1 h2; simp only [F1, F2, F3, mem_union, mem_filter] at h1 h2; rcases h1 with h1 | h1 <;> omega
  have hd1235 : Disjoint (F1 ∪ F2 ∪ F3) F5 := by rw [Finset.disjoint_left]; rintro t h1 h2; simp only [F1, F2, F3, F5, mem_union, mem_filter] at h1 h2; rcases h1 with (h1 | h1) | h1 <;> omega
  have hdall : Disjoint (F1 ∪ F2 ∪ F3 ∪ F5) F6 := by rw [Finset.disjoint_left]; rintro t h1 h2; simp only [F1, F2, F3, F5, F6, mem_union, mem_filter] at h1 h2; rcases h1 with ((h1 | h1) | h1) | h1 <;> omega
  have hsplit : (Fiber0 a b c).card = F1.card + F2.card + F3.card + F5.card + F6.card := by
    rw [hpart, card_union_of_disjoint hdall, card_union_of_disjoint hd1235,
      card_union_of_disjoint hd123, card_union_of_disjoint hd12]
  -- Count F1: x4=x1 gives x5 in [0..x0] (x0+1 = a+2); x4=x1+u (1<=u<=min(a, c+1)) gives x5 in [1..a-u] (max 0 (a-u))
  -- Note: let M1 = min a (c+1). For u in 1..M1, count is a - u (since u <= a)!
  have hc1 : (F1.card : ℤ) = (a : ℤ) + 2 + ((min a (c + 1) : ℕ) : ℤ) * (a : ℤ) -
      (((min a (c + 1) * (min a (c + 1) + 1) / 2 : ℕ) : ℤ)) := by
    let M1 := min a (c + 1)
    let G1a := (range (a + 2)).image (fun x5 => (x2, x1, x5))
    let G1b := (range M1).biUnion (fun u =>
      mkMap (range (a - (u + 1))) (fun t => (x2 - (u + 1), x1 + (u + 1), t + 1)) (fun p q h => by simpa using h))
    have hF1 : F1 = G1a ∪ G1b := by
      ext ⟨x3, x4, x5⟩
      simp only [F1, Fiber0, G1a, G1b, mem_union, mem_filter, mem_product, mem_range, mem_image,
        mem_biUnion, mem_mkMap, Prod.mk.injEq, Elem0]
      constructor
      · rintro ⟨⟨_, ⟨h1, h2, h3, _, wd1, _, _, _, wx5, wd3, _, _⟩⟩, hd1⟩
        have ⟨h3ge, h4ge⟩ := wd1 hd1
        by_cases h4eq : x4 = x1
        · left; exact ⟨x5, by omega, by omega, h4eq.symm, rfl⟩
        · right
          have hx5pos : 0 < x5 := by by_contra hz; have := wx5 (by omega); omega
          have hd3pos : x4 + x5 < x0 + x1 := by by_contra hz; have := wd3 (by omega); omega
          exact ⟨x4 - x1 - 1, by omega, x5 - 1, by omega, by omega, by omega, by omega⟩
      · rintro (⟨t, ht, rfl, rfl, rfl⟩ | ⟨u, hu, t, ht, rfl, rfl, rfl⟩)
        · refine ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega,
            by right; right; right; left; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
          all_goals (intro; (repeat apply And.intro) <;> omega)
        · refine ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega,
            by right; right; right; left; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
          all_goals (intro; (repeat apply And.intro) <;> omega)
    have hdis1 : Disjoint G1a G1b := by
      rw [Finset.disjoint_left]; rintro x ha hb
      simp only [G1a, G1b, mem_image, mem_biUnion, mem_mkMap] at ha hb
      obtain ⟨_, _, rfl⟩ := ha; obtain ⟨u, _, _, _, h⟩ := hb
      have h4 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) h; try dsimp only at h4; omega
    have hc1b : G1b.card = ∑ u ∈ range M1, (a - (u + 1)) := by
      dsimp only [G1b]; rw [Finset.card_biUnion]
      · simp only [card_mkMap, Finset.card_range]
      · intro u1 _ u2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; rintro x h1 h2
        simp only [mem_mkMap] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2
        have := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) h2; try dsimp only at this; omega
    rw [hF1, card_union_of_disjoint hdis1, card_image_of_injective _ (fun p q h => by simpa using h),
      card_range, hc1b, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat, Nat.cast_sum]
    have hsum : (∑ u ∈ range M1, ((a - (u + 1) : ℕ) : ℤ)) =
        (M1 : ℤ) * (a : ℤ) - (((M1 * (M1 + 1) / 2 : ℕ) : ℤ)) := by
      have hsub : ∀ u ∈ range M1, ((a - (u + 1) : ℕ) : ℤ) = (a : ℤ) - ((u : ℤ) + 1) := by
        intro u hu; rw [mem_range] at hu; omega
      rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hs : (∑ u ∈ range M1, ((u : ℤ) + 1)) = ((M1 * (M1 + 1) / 2 : ℕ) : ℤ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        have ht : (∑ u ∈ range M1, (u : ℤ)) = ((M1 * (M1 - 1) / 2 : ℕ) : ℤ) := by rw [← Nat.cast_sum, sum_tri_nat]
        rw [ht]
        have hnat : M1 * (M1 - 1) / 2 + M1 = M1 * (M1 + 1) / 2 := tri_add_self M1
        exact_mod_cast hnat
      rw [hs]
    rw [hsum]; dsimp only [M1]; ring
  -- Count F2: d2 = 0, d1 >= 1 => x3 = x0 + x2 - x5, x5 in [x0 .. x2]
  -- Split into: (a) x4 >= 1, d3 >= 1: u = x5 - x0 in [0 .. min(a+b+1, b+c+2)], x4 in [1 .. a+b+1-u]
  --             (b) x4 = 0: x5 in [x0 .. x0 + min(b+1, c+1)] (count 2 + min b c)
  --             (c) d3 = 0, x4 >= 1: x5 in [x0+1 .. x1] (count b+1)
  have hc2 : (F2.card : ℤ) =
      (((b + 1 + min a (c + 1) + 1 : ℕ) : ℤ) * ((a + b + 1 : ℕ) : ℤ) -
        (((b + 1 + min a (c + 1)) * (b + 1 + min a (c + 1) + 1) / 2 : ℕ) : ℤ)) +
      ((min b c : ℕ) : ℤ) + 2 + ((b : ℤ) + 1) := by
    let M2 := b + 1 + min a (c + 1)
    let G2a := (range (M2 + 1)).biUnion (fun u =>
      mkMap (range (a + b + 1 - u)) (fun t => (x2 - u, t + 1, x0 + u)) (fun p q h => by simpa using h))
    let G2b := (range (min b c + 2)).image (fun u => (x2 - u, 0, x0 + u))
    let G2c := (range (b + 1)).image (fun u => (x2 - (u + 1), b - u + a + 1, x0 + u + 1))
    have hF2 : F2 = G2a ∪ G2b ∪ G2c := by
      ext ⟨x3, x4, x5⟩
      simp only [F2, Fiber0, G2a, G2b, G2c, mem_union, mem_filter, mem_product, mem_range, mem_image,
        mem_biUnion, mem_mkMap, Prod.mk.injEq, Elem0]
      constructor
      · rintro ⟨⟨_, ⟨h1, h2, h3, _, _, _, wx4, wd2, _, wd3, _, _⟩⟩, hd1, hd2⟩
        have ⟨h3ge, h5ge⟩ := wd2 hd2
        by_cases hx4z : x4 = 0
        · have := wx4 hx4z
          left; right; exact ⟨x5 - x0, by omega, by omega, hx4z.symm, by omega⟩
        · by_cases hd3z : x4 + x5 = x0 + x1
          · have := wd3 hd3z
            right; exact ⟨x5 - x0 - 1, by omega, by omega, by omega, by omega⟩
          · left; left
            exact ⟨x5 - x0, by omega, x4 - 1, by omega, by omega, by omega, by omega⟩
      · rintro ((⟨u, hu, t, ht, rfl, rfl, rfl⟩ | ⟨u, hu, rfl, rfl, rfl⟩) | ⟨u, hu, rfl, rfl, rfl⟩)
        · refine ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega,
            by right; right; right; right; left; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega, by omega⟩
          all_goals (intro; (repeat apply And.intro) <;> omega)
        · refine ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega,
            by right; left; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega, by omega⟩
          all_goals (intro; (repeat apply And.intro) <;> omega)
        · refine ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega,
            by right; right; right; right; left; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega, by omega⟩
          all_goals (intro; (repeat apply And.intro) <;> omega)
    have hd2ab : Disjoint G2a G2b := by
      rw [Finset.disjoint_left]; rintro x ha hb
      simp only [G2a, G2b, mem_biUnion, mem_mkMap, mem_image] at ha hb
      obtain ⟨_, _, _, _, rfl⟩ := ha; obtain ⟨_, _, h⟩ := hb
      have := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) h; try dsimp only at this; omega
    have hd2abc : Disjoint (G2a ∪ G2b) G2c := by
      rw [Finset.disjoint_left]; rintro x hab hc
      simp only [G2a, G2b, G2c, mem_union, mem_biUnion, mem_mkMap, mem_image] at hab hc
      obtain ⟨u', _, hu'⟩ := hc
      rcases hab with ⟨u, _, t, ht, rfl⟩ | ⟨u, _, rfl⟩
      · have h4 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hu'
        have h5 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hu'
        try dsimp only at h4 h5; rw [mem_range] at ht; omega
      · have h4 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hu'; try dsimp only at h4; omega
    have hc2a : G2a.card = ∑ u ∈ range (M2 + 1), (a + b + 1 - u) := by
      dsimp only [G2a]; rw [Finset.card_biUnion]
      · simp only [card_mkMap, Finset.card_range]
      · intro u1 _ u2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; rintro x h1 h2
        simp only [mem_mkMap] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2
        have := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) h2; try dsimp only at this; omega
    rw [hF2, card_union_of_disjoint hd2abc, card_union_of_disjoint hd2ab, hc2a,
      card_image_of_injective _ (fun p q h => by have := congrArg (fun r : ℕ × ℕ × ℕ => r.2.2) h; try dsimp only at this; omega),
      card_image_of_injective _ (fun p q h => by have := congrArg (fun r : ℕ × ℕ × ℕ => r.2.2) h; try dsimp only at this; omega),
      card_range, card_range]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sum]
    have hsum := sum_linear_down (a + b + 1) (M2 + 1) (by omega)
    rw [hsum]
    have hmul : (M2 + 1) * (M2 + 1 - 1) = M2 * (M2 + 1) := by simp [mul_comm]
    rw [hmul]; dsimp only [M2]
    simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]; ring
  -- Count F3: d3 = 0, d1 >= 1, d2 >= 1 => (x3=0, x4=x1, x5=x0) [1 pt] + x4=x0+u (u in 0..b+1), x3 in [1 .. a+c+1+u]
  have hc3 : (F3.card : ℤ) = 1 + ((b + 2 : ℕ) : ℤ) * ((a + c + 1 : ℕ) : ℤ) + (((b + 1) * (b + 2) / 2 : ℕ) : ℤ) := by
    let G3a : Finset (ℕ × ℕ × ℕ) := {(0, x1, x0)}
    let G3b := (range (b + 2)).biUnion (fun u =>
      mkMap (range (a + c + 1 + u)) (fun t => (t + 1, x0 + u, x1 - u)) (fun p q h => by simpa using h))
    have hF3 : F3 = G3a ∪ G3b := by
      ext ⟨x3, x4, x5⟩
      simp only [F3, Fiber0, G3a, G3b, mem_union, mem_singleton, mem_filter, mem_product, mem_range,
        mem_biUnion, mem_mkMap, Prod.mk.injEq, Elem0]
      constructor
      · rintro ⟨⟨_, ⟨h1, h2, h3, _, _, wx3, _, _, _, wd3, _, _⟩⟩, hd1, hd2, hd3⟩
        have ⟨h4ge, h5ge⟩ := wd3 hd3
        by_cases hx3z : x3 = 0
        · have := wx3 hx3z; left; exact ⟨hx3z, by omega, by omega⟩
        · right; exact ⟨x4 - x0, by omega, x3 - 1, by omega, by omega, by omega, by omega⟩
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨u, hu, t, ht, rfl, rfl, rfl⟩)
        · refine ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega,
            by left; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega, by omega, by omega⟩
          all_goals (intro; (repeat apply And.intro) <;> omega)
        · refine ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega,
            by right; right; right; right; right; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega, by omega, by omega⟩
          all_goals (intro; (repeat apply And.intro) <;> omega)
    have hd3ab : Disjoint G3a G3b := by
      rw [Finset.disjoint_left]; rintro x ha hb
      simp only [G3a, G3b, mem_singleton, mem_biUnion, mem_mkMap] at ha hb
      subst ha; obtain ⟨_, _, _, _, h⟩ := hb; have := congrArg Prod.fst h; try dsimp only at this; omega
    have hc3b : G3b.card = ∑ u ∈ range (b + 2), (a + c + 1 + u) := by
      dsimp only [G3b]; rw [Finset.card_biUnion]
      · simp only [card_mkMap, Finset.card_range]
      · intro u1 _ u2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; rintro x h1 h2
        simp only [mem_mkMap] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2
        have := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) h2; try dsimp only at this; omega
    rw [hF3, card_union_of_disjoint hd3ab, card_singleton, hc3b, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, smul_eq_mul, sum_tri_nat]
    have hmul : (b + 2) * (b + 2 - 1) = (b + 1) * (b + 2) := by simp [mul_comm]
    rw [hmul]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]; ring
  -- Count F5: x4 = 0, d1,d2,d3 >= 1, x3 >= 1 => x5 = x0 + 1 + u (0 <= u < min(b+1, c+1)), x3 in [x1 .. x2 - 2 - u] (count c + 1 - (u + 1) = c - u)
  have hc5 : (F5.card : ℤ) = ((min b c + 1 : ℕ) : ℤ) * ((c + 1 : ℕ) : ℤ) -
      (((min b c + 1) * (min b c + 2) / 2 : ℕ) : ℤ) := by
    let M5 := min b c + 1
    let G5 := (range M5).biUnion (fun u =>
      mkMap (range (c + 1 - (u + 1))) (fun t => (x1 + t, 0, x0 + 1 + u)) (fun p q h => by simpa using h))
    have hF5 : F5 = G5 := by
      ext ⟨x3, x4, x5⟩
      simp only [F5, Fiber0, G5, mem_filter, mem_product, mem_range, mem_biUnion, mem_mkMap, Prod.mk.injEq, Elem0]
      constructor
      · rintro ⟨⟨_, ⟨h1, h2, h3, _, _, _, wx4, _, _, _, htb1, _⟩⟩, hd1, hd2, hd3, hx4⟩
        have := wx4 hx4
        have hx5gt : x0 < x5 := by by_contra hle; apply htb1; exact ⟨hx4, by omega, by omega⟩
        exact ⟨x5 - x0 - 1, by omega, x3 - x1, by omega, by omega, hx4.symm, by omega⟩
      · rintro ⟨u, hu, t, ht, rfl, rfl, rfl⟩
        refine ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega,
          by right; left; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega, by omega, by omega, rfl⟩
        all_goals (intro; (repeat apply And.intro) <;> omega)
    have hc5' : G5.card = ∑ u ∈ range M5, (c + 1 - (u + 1)) := by
      dsimp only [G5]; rw [Finset.card_biUnion]
      · simp only [card_mkMap, Finset.card_range]
      · intro u1 _ u2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; rintro x h1 h2
        simp only [mem_mkMap] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2
        have := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) h2; try dsimp only at this; omega
    rw [hF5, hc5']
    have hsub : ∀ u ∈ range M5, ((c + 1 - (u + 1) : ℕ) : ℤ) = ((c + 1 : ℕ) : ℤ) - ((u : ℤ) + 1) := by
      intro u hu; rw [mem_range] at hu; omega
    rw [Nat.cast_sum, Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hs : (∑ u ∈ range M5, ((u : ℤ) + 1)) = ((M5 * (M5 + 1) / 2 : ℕ) : ℤ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have ht : (∑ u ∈ range M5, (u : ℤ)) = ((M5 * (M5 - 1) / 2 : ℕ) : ℤ) := by rw [← Nat.cast_sum, sum_tri_nat]
      rw [ht]
      have hnat : M5 * (M5 - 1) / 2 + M5 = M5 * (M5 + 1) / 2 := tri_add_self M5
      exact_mod_cast hnat
    rw [hs]
  -- Count F6: x5 = 0, d1,d2,d3 >= 1, x3,x4 >= 1 => (x3 in [x0..x2], x4 in [x0..x1]) \ {(x2, x1)} \ (if a < c then {(x0, x1)} else ∅)
  have hc6 : (F6.card : ℤ) = ((b + c + 3 : ℕ) : ℤ) * ((b + 2 : ℕ) : ℤ) - 1 - (if a < c then 1 else 0) := by
    let Box := (range (b + c + 3) ×ˢ range (b + 2)).image (fun p => (x0 + p.1, x0 + p.2, 0))
    let Exc : Finset (ℕ × ℕ × ℕ) := if a < c then {(x2, x1, 0), (x0, x1, 0)} else {(x2, x1, 0)}
    have hF6 : F6 = Box \ Exc := by
      ext ⟨x3, x4, x5⟩
      simp only [F6, Fiber0, Box, Exc, mem_sdiff, mem_filter, mem_product, mem_range, mem_image,
        Prod.mk.injEq, Elem0]
      constructor
      · rintro ⟨⟨_, ⟨h1, h2, h3, _, _, _, _, _, wx5, _, _, htb2⟩⟩, hd1, hd2, hd3, hx4p, hx5⟩
        have := wx5 hx5
        refine ⟨⟨(x3 - x0, x4 - x0), ⟨by omega, by omega⟩, by omega, by omega, hx5.symm⟩, ?_⟩
        split_ifs with hac
        · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or]; constructor <;> omega
        · simp only [mem_singleton, Prod.mk.injEq]; omega
      · rintro ⟨⟨⟨u, v⟩, ⟨hu, hv⟩, rfl, rfl, rfl⟩, hne⟩
        have hnot1 : ¬ (x0 + u = x2 ∧ x0 + v = x1) := by
          split_ifs at hne with hac <;> simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or] at hne
          · intro h; exact hne.1 ⟨h.1, h.2, trivial⟩
          · intro h; exact hne ⟨h.1, h.2, trivial⟩
        have hnot2 : a < c → ¬ (x0 + u = x0 ∧ x0 + v = x1) := by
          intro hac; rw [if_pos hac] at hne
          simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or] at hne
          intro h; exact hne.2 ⟨h.1, h.2, trivial⟩
        refine ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega,
          by right; right; left; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          by rintro ⟨_, e3, e4, hlt⟩; exact hnot2 (by omega) ⟨e3, e4⟩⟩, by omega, by omega, by omega, by omega, rfl⟩
        all_goals (intro; (repeat apply And.intro) <;> omega)
    have hsub : Exc ⊆ Box := by
      intro p hp
      simp only [Box, Exc, mem_image, mem_product, mem_range, Prod.mk.injEq] at hp ⊢
      split_ifs at hp with hac
      · simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact ⟨(b + c + 2, b + 1), ⟨by omega, by omega⟩, Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) rfl)⟩
        · exact ⟨(0, b + 1), ⟨by omega, by omega⟩, Prod.ext (by dsimp only; try omega) (Prod.ext (by dsimp only; omega) rfl)⟩
      · simp only [mem_singleton] at hp; subst hp
        exact ⟨(b + c + 2, b + 1), ⟨by omega, by omega⟩, Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) rfl)⟩
    have hBox : Box.card = (b + c + 3) * (b + 2) := by
      dsimp only [Box]
      rw [card_image_of_injective _ (fun p q h => by simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)),
        card_product, card_range, card_range]
    have hExc : (Exc.card : ℤ) = 1 + (if a < c then 1 else 0) := by
      dsimp only [Exc]
      split_ifs with hac
      · rw [card_pair (by intro h; simp only [Prod.mk.injEq] at h; omega)]; norm_num
      · simp
    rw [hF6, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), hBox, hExc]
    simp only [Nat.cast_mul]; ring
  -- Combine F1 + F2 + F3 + F5 + F6 algebraically!
  rw [hsplit]
  simp only [Nat.cast_add]
  rw [hc1, hc2, hc3, hc5, hc6]
  have h2_b : 2 * (((b * (b + 1) / 2 : ℕ) : ℤ)) = (b : ℤ) * ((b : ℤ) + 1) := by
    have : 2 ∣ b * (b + 1) := (Nat.even_mul_succ_self b).two_dvd; exact_mod_cast Nat.mul_div_cancel' this
  have h2_b1 : 2 * ((((b + 1) * (b + 2) / 2 : ℕ) : ℤ)) = ((b : ℤ) + 1) * ((b : ℤ) + 2) := by
    have : 2 ∣ (b + 1) * (b + 2) := (Nat.even_mul_succ_self (b + 1)).two_dvd; exact_mod_cast Nat.mul_div_cancel' this
  have h2_m1 : 2 * (((min a (c + 1) * (min a (c + 1) + 1) / 2 : ℕ) : ℤ)) =
      ((min a (c + 1) : ℕ) : ℤ) * (((min a (c + 1) : ℕ) : ℤ) + 1) := by
    have : 2 ∣ min a (c + 1) * (min a (c + 1) + 1) := (Nat.even_mul_succ_self _).two_dvd
    exact_mod_cast Nat.mul_div_cancel' this
  have h2_m2 : 2 * ((((b + 1 + min a (c + 1)) * (b + 1 + min a (c + 1) + 1) / 2 : ℕ) : ℤ)) =
      (((b + 1 + min a (c + 1) : ℕ) : ℤ)) * ((((b + 1 + min a (c + 1) : ℕ) : ℤ)) + 1) := by
    have : 2 ∣ (b + 1 + min a (c + 1)) * (b + 1 + min a (c + 1) + 1) := (Nat.even_mul_succ_self _).two_dvd
    exact_mod_cast Nat.mul_div_cancel' this
  have h2_m5 : 2 * ((((min b c + 1) * (min b c + 2) / 2 : ℕ) : ℤ)) =
      (((min b c + 1 : ℕ) : ℤ)) * ((((min b c + 1 : ℕ) : ℤ)) + 1) := by
    have : 2 ∣ (min b c + 1) * (min b c + 2) := (Nat.even_mul_succ_self _).two_dvd
    exact_mod_cast Nat.mul_div_cancel' this
  have h2_bc : 2 * (if c + 2 ≤ b then ((((b - c - 1) * (b - c) / 2 : ℕ) : ℤ)) else 0) =
      if c + 2 ≤ b then (((b - c - 1 : ℕ) : ℤ)) * (((b - c : ℕ) : ℤ)) else 0 := by
    split_ifs with hbc
    · have : 2 ∣ (b - c - 1) * (b - c) := by
        have e : b - c = (b - c - 1) + 1 := by omega
        rw [e]; exact (Nat.even_mul_succ_self _).two_dvd
      exact_mod_cast Nat.mul_div_cancel' this
    · simp
  apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
  by_cases hac : c + 2 ≤ a <;> by_cases hbc : c + 2 ≤ b
  · have hm1 : min a (c + 1) = c + 1 := by omega
    have hm5 : min b c = c := by omega
    have ea1 : ((a - c - 1 : ℕ) : ℤ) = (a : ℤ) - (c : ℤ) - 1 := by omega
    have ea2 : ((a - c - 2 : ℕ) : ℤ) = (a : ℤ) - (c : ℤ) - 2 := by omega
    have eb1 : ((b - c - 1 : ℕ) : ℤ) = (b : ℤ) - (c : ℤ) - 1 := by omega
    have eb2 : ((b - c : ℕ) : ℤ) = (b : ℤ) - (c : ℤ) := by omega
    simp only [hm1, hm5, if_pos hac, if_pos hbc] at h2_m1 h2_m2 h2_m5 h2_bc ⊢
    rw [ea1, ea2]; rw [eb1, eb2] at h2_bc
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at h2_m1 h2_m2 h2_m5 ⊢
    linear_combination -h2_m1 - h2_m2 + h2_b1 - h2_m5 - 3 * h2_b - h2_bc
  · have hm1 : min a (c + 1) = c + 1 := by omega
    have ea1 : ((a - c - 1 : ℕ) : ℤ) = (a : ℤ) - (c : ℤ) - 1 := by omega
    have ea2 : ((a - c - 2 : ℕ) : ℤ) = (a : ℤ) - (c : ℤ) - 2 := by omega
    by_cases hbc' : b ≤ c
    · have hm5 : min b c = b := by omega
      simp only [hm1, hm5, if_pos hac, if_neg hbc] at h2_m1 h2_m2 h2_m5 h2_bc ⊢
      rw [ea1, ea2]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at h2_m1 h2_m2 h2_m5 ⊢
      linear_combination -h2_m1 - h2_m2 + h2_b1 - h2_m5 - 3 * h2_b - h2_bc
    · have hbeq : b = c + 1 := by omega
      have hm5 : min b c = c := by omega
      simp only [hm1, hm5, if_pos hac, if_neg hbc] at h2_m1 h2_m2 h2_m5 h2_bc ⊢
      have hbcast : (b : ℤ) = (c : ℤ) + 1 := by exact_mod_cast hbeq
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at h2_m1 h2_m2 h2_m5 ⊢
      rw [ea1, ea2]
      simp only [hbcast] at h2_b h2_b1 h2_m1 h2_m2 h2_m5 h2_bc ⊢
      linear_combination -h2_m1 - h2_m2 + h2_b1 - h2_m5 - 3 * h2_b - h2_bc
  · have hm1 : min a (c + 1) = a := by omega
    have hm5 : min b c = c := by omega
    have eb1 : ((b - c - 1 : ℕ) : ℤ) = (b : ℤ) - (c : ℤ) - 1 := by omega
    have eb2 : ((b - c : ℕ) : ℤ) = (b : ℤ) - (c : ℤ) := by omega
    simp only [hm1, hm5, if_neg hac, if_pos hbc] at h2_m1 h2_m2 h2_m5 h2_bc ⊢
    rw [eb1, eb2] at h2_bc
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at h2_m1 h2_m2 h2_m5 ⊢
    linear_combination -h2_m1 - h2_m2 + h2_b1 - h2_m5 - 3 * h2_b - h2_bc
  · have hm1 : min a (c + 1) = a := by omega
    by_cases hbc' : b ≤ c
    · have hm5 : min b c = b := by omega
      simp only [hm1, hm5, if_neg hac, if_neg hbc] at h2_m1 h2_m2 h2_m5 h2_bc ⊢
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at h2_m1 h2_m2 h2_m5 ⊢
      linear_combination -h2_m1 - h2_m2 + h2_b1 - h2_m5 - 3 * h2_b - h2_bc
    · have hbeq : b = c + 1 := by omega
      have hm5 : min b c = c := by omega
      have hbcast : (b : ℤ) = (c : ℤ) + 1 := by exact_mod_cast hbeq
      simp only [hm1, hm5, if_neg hac, if_neg hbc] at h2_m1 h2_m2 h2_m5 h2_bc ⊢
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at h2_m1 h2_m2 h2_m5 ⊢
      simp only [hbcast] at h2_b h2_b1 h2_m1 h2_m2 h2_m5 h2_bc ⊢
      linear_combination -h2_m1 - h2_m2 + h2_b1 - h2_m5 - 3 * h2_b - h2_bc

noncomputable def GF0 : PowerSeries ℤ := PowerSeries.mk fun n => ((P0 n).ncard : ℤ)

noncomputable def GF0_expr : PowerSeries ℤ :=
  Xz ^ 6 * Gk2 3 * G0 2 * G0 1 +
  4 * (Xz ^ 6 * Gk 3 * G0 2 * G0 1) +
  15 * (Xz ^ 6 * G0 3 * G0 2 * G0 1) +
  2 * (Xz ^ 6 * Gk 3 * Gk 2 * G0 1) +
  3 * (Xz ^ 8 * G0 3 * G2 2 * G0 1) +
  9 * (Xz ^ 6 * G0 3 * Gk 2 * G0 1) +
  3 * (Xz ^ 6 * G0 3 * Gk 2 * Gk 1) +
  5 * (Xz ^ 6 * G0 3 * G0 2 * Gk 1) -
  2 * (Xz ^ 15 * G0 4 * G2 3 * G0 2) +
  Xz ^ 10 * G0 3 * G0 3 * G2 2 -
  Xz ^ 7 * G0 4 * G0 2 * G0 1

lemma P0_ncard (n : ℕ) : ((P0 n).ncard : ℤ) = coeff n GF0_expr := by
  let Big : Finset (((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ)) :=
    ((((range (n + 1)) ×ˢ (range (n + 1))) ×ˢ (range (n + 1))).filter
      (fun p => 3 * p.1.1 + 2 * p.1.2 + p.2 + 6 = n)).biUnion
      (fun p => mkMap (Fiber0 p.1.1 p.1.2 p.2) (fun t => (p, t)) (fun a b h => by simpa using h))
  have hP0 : P0 n = (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) =>
      ![q.1.1.1 + 1, q.1.1.1 + q.1.1.2 + 2, q.1.1.1 + q.1.1.2 + q.1.2 + 3, q.2.1, q.2.2.1, q.2.2.2]) '' (Big : Set _) := by
    ext x
    simp only [mem_P0_iff, Big, Fiber0, Set.mem_image, Finset.mem_coe, Finset.mem_biUnion,
      mem_filter, mem_product, mem_range, mem_mkMap, Prod.mk.injEq]
    constructor
    · rintro ⟨h0, h01, h12, hn, he⟩
      set a := x 0 - 1; set b := x 1 - x 0 - 1; set c := x 2 - x 1 - 1
      have ha : x 0 = a + 1 := by omega
      have hb : x 1 = a + b + 2 := by omega
      have hc : x 2 = a + b + c + 3 := by omega
      refine ⟨(((a, b), c), (x 3, x 4, x 5)), ⟨((a, b), c), ⟨⟨⟨by dsimp; omega, by dsimp; omega⟩, by dsimp; omega⟩, by dsimp; omega⟩,
        (x 3, x 4, x 5), ⟨⟨by dsimp only; have := he.1; omega, by dsimp only; have := he.2.2.1; omega, by dsimp only; have := he.2.2.1; omega⟩, ?_⟩, rfl⟩, ?_⟩
      · simpa only [← ha, ← hb, ← hc] using he
      · funext i; fin_cases i <;> simp [ha, hb, hc]
    · rintro ⟨⟨⟨⟨a, b⟩, c⟩, ⟨x3, x4, x5⟩⟩, ⟨⟨⟨a', b'⟩, c'⟩, ⟨_, hn⟩, ⟨y3, y4, y5⟩, ⟨_, he⟩, heq⟩, rfl⟩
      cases heq
      try dsimp only at hn he
      simp only [vec6_0, vec6_1, vec6_2, vec6_3, vec6_4, vec6_5]
      exact ⟨by omega, by omega, by omega, by omega, he⟩
  have hinj : Function.Injective (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ) =>
      (![q.1.1.1 + 1, q.1.1.1 + q.1.1.2 + 2, q.1.1.1 + q.1.1.2 + q.1.2 + 3, q.2.1, q.2.2.1, q.2.2.2] : Six)) := by
    rintro ⟨⟨⟨a1, b1⟩, c1⟩, ⟨x3, x4, x5⟩⟩ ⟨⟨⟨a2, b2⟩, c2⟩, ⟨y3, y4, y5⟩⟩ h
    have e0 := congrFun h 0; have e1 := congrFun h 1; have e2 := congrFun h 2
    have e3 := congrFun h 3; have e4 := congrFun h 4; have e5 := congrFun h 5
    simp at e0 e1 e2 e3 e4 e5
    simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
  have hcard : ((P0 n).ncard : ℤ) =
      ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ c ∈ range (n + 1),
        if 3 * a + 2 * b + c + 6 = n then ((Fiber0 a b c).card : ℤ) else 0 := by
    rw [hP0, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
    have hBig : Big.card = ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ c ∈ range (n + 1),
        if 3 * a + 2 * b + c + 6 = n then (Fiber0 a b c).card else 0 := by
      dsimp only [Big]; rw [Finset.card_biUnion]
      · simp only [card_mkMap, Finset.sum_filter, Finset.sum_product]
      · intro x _ y _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; rintro z h1 h2
        simp only [mem_mkMap] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2; exact hne (congrArg Prod.fst h2).symm
    rw [hBig]; simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
  rw [hcard]
  -- Evaluate the 3 correction sums via bijections
  have hcorr1 : (∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ c ∈ range (n + 1),
      if 3 * a + 2 * b + c + 6 = n then (if c + 2 ≤ a then ((a - c - 1 : ℕ) : ℤ) * ((a - c - 2 : ℕ) : ℤ) else 0) else 0) =
      coeff n (2 * (Xz ^ 15 * G0 4 * G2 3 * G0 2)) := by
    rw [coeff_ofNat_mul]
    simp only [G0, G1, G2, Gk, Gk2, Gfl2]
    rw [coeff_S3 (by decide : 0 < 4) (by decide : 0 < 3) (by decide : 0 < 2)]
    have h1 : (∑ c ∈ range (n + 1), ∑ d ∈ range (n + 1), ∑ b ∈ range (n + 1),
        if 4 * c + 3 * d + 2 * b + 15 = n then (2 : ℤ) * (1 * (((d + 1) * (d + 2) / 2 : ℕ) : ℤ) * 1) else 0) =
        ∑ p ∈ (range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)).filter (fun p => 4 * p.1 + 3 * p.2.1 + 2 * p.2.2 + 15 = n),
          ((p.2.1 + 1 : ℕ) : ℤ) * ((p.2.1 + 2 : ℕ) : ℤ) := by
      simp only [Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl; intro c _
      apply Finset.sum_congr rfl; intro d _
      apply Finset.sum_congr rfl; intro b _
      split_ifs with h
      · have h2 : 2 ∣ (d + 1) * (d + 2) := (Nat.even_mul_succ_self (d + 1)).two_dvd
        have hnat : 2 * ((d + 1) * (d + 2) / 2) = (d + 1) * (d + 2) := Nat.mul_div_cancel' h2
        have hz : (2 : ℤ) * (((d + 1) * (d + 2) / 2 : ℕ) : ℤ) = ((d + 1 : ℕ) : ℤ) * ((d + 2 : ℕ) : ℤ) := by
          exact_mod_cast hnat
        rw [one_mul, mul_one, hz]
      · ring
    rw [show (2 : ℤ) * ∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1), ∑ w ∈ range (n + 1),
        (if 4 * u + 3 * v + 2 * w + 15 = n then 1 * (((v + 1) * (v + 2) / 2 : ℕ) : ℤ) * 1 else 0) =
        ∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1), ∑ w ∈ range (n + 1),
        if 4 * u + 3 * v + 2 * w + 15 = n then (2 : ℤ) * (1 * (((v + 1) * (v + 2) / 2 : ℕ) : ℤ) * 1) else 0 by
      simp [Finset.mul_sum, mul_ite]]
    rw [h1]
    have hL : (∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ c ∈ range (n + 1),
        if 3 * a + 2 * b + c + 6 = n then (if c + 2 ≤ a then ((a - c - 1 : ℕ) : ℤ) * ((a - c - 2 : ℕ) : ℤ) else 0) else 0) =
        ∑ p ∈ (range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)).filter (fun p => 3 * p.1 + 2 * p.2.1 + p.2.2 + 6 = n ∧ p.2.2 + 3 ≤ p.1),
          ((p.1 - p.2.2 - 1 : ℕ) : ℤ) * ((p.1 - p.2.2 - 2 : ℕ) : ℤ) := by
      simp only [Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro c _
      split_ifs <;> first | rfl | (rw [show a - c - 2 = 0 by omega]; simp) | (exfalso; omega)
    rw [hL]
    refine Finset.sum_nbij' (fun p => (p.2.2, p.1 - p.2.2 - 3, p.2.1)) (fun q => (q.1 + q.2.1 + 3, q.2.2, q.1)) ?_ ?_ ?_ ?_ ?_
    · intro ⟨a, b, c⟩ hp; simp only [mem_filter, mem_product, mem_range] at hp ⊢; (repeat apply And.intro) <;> omega
    · intro ⟨c, d, b⟩ hq; simp only [mem_filter, mem_product, mem_range] at hq ⊢; (repeat apply And.intro) <;> omega
    · intro ⟨a, b, c⟩ hp; simp only [mem_filter, mem_product, mem_range] at hp; ext <;> dsimp <;> omega
    · intro ⟨c, d, b⟩ hq; simp only [mem_filter, mem_product, mem_range] at hq; ext <;> dsimp <;> omega
    · intro ⟨a, b, c⟩ hp; simp only [mem_filter, mem_product, mem_range] at hp
      have e1 : a - c - 1 = a - c - 3 + 2 := by omega
      have e2 : a - c - 2 = a - c - 3 + 1 := by omega
      dsimp only; rw [e1, e2]; ring
  have hcorr2 : (∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ c ∈ range (n + 1),
      if 3 * a + 2 * b + c + 6 = n then (if c + 2 ≤ b then ((((b - c - 1) * (b - c) / 2 : ℕ) : ℤ)) else 0) else 0) =
      coeff n (Xz ^ 10 * G0 3 * G0 3 * G2 2) := by
    simp only [G0, G1, G2, Gk, Gk2, Gfl2]
    rw [coeff_S3 (by decide : 0 < 3) (by decide : 0 < 3) (by decide : 0 < 2)]
    have hL : (∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ c ∈ range (n + 1),
        if 3 * a + 2 * b + c + 6 = n then (if c + 2 ≤ b then ((((b - c - 1) * (b - c) / 2 : ℕ) : ℤ)) else 0) else 0) =
        ∑ p ∈ (range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)).filter (fun p => 3 * p.1 + 2 * p.2.1 + p.2.2 + 6 = n ∧ p.2.2 + 2 ≤ p.2.1),
          (((p.2.1 - p.2.2 - 1) * (p.2.1 - p.2.2) / 2 : ℕ) : ℤ) := by
      simp only [Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; apply Finset.sum_congr rfl; intro c _
      split_ifs <;> first | rfl | (exfalso; omega)
    have hR : (∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1), ∑ w ∈ range (n + 1),
        if 3 * u + 3 * v + 2 * w + 10 = n then (1 : ℤ) * 1 * (((w + 1) * (w + 2) / 2 : ℕ) : ℤ) else 0) =
        ∑ q ∈ (range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)).filter (fun q => 3 * q.1 + 3 * q.2.1 + 2 * q.2.2 + 10 = n),
          (((q.2.2 + 1) * (q.2.2 + 2) / 2 : ℕ) : ℤ) := by
      simp only [Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro w _
      split_ifs <;> first | (exfalso; omega) | ring
    rw [hL, hR]
    refine Finset.sum_nbij' (fun p => (p.1, p.2.2, p.2.1 - p.2.2 - 2)) (fun q => (q.1, q.2.1 + q.2.2 + 2, q.2.1)) ?_ ?_ ?_ ?_ ?_
    · intro ⟨a, b, c⟩ hp; simp only [mem_filter, mem_product, mem_range] at hp ⊢; (repeat apply And.intro) <;> omega
    · intro ⟨a, c, d⟩ hq; simp only [mem_filter, mem_product, mem_range] at hq ⊢; (repeat apply And.intro) <;> omega
    · intro ⟨a, b, c⟩ hp; simp only [mem_filter, mem_product, mem_range] at hp; ext <;> dsimp <;> omega
    · intro ⟨a, c, d⟩ hq; simp only [mem_filter, mem_product, mem_range] at hq; ext <;> dsimp <;> omega
    · intro ⟨a, b, c⟩ hp; simp only [mem_filter, mem_product, mem_range] at hp
      have e1 : b - c - 1 = b - c - 2 + 1 := by omega
      have e2 : b - c = b - c - 2 + 2 := by omega
      dsimp only; exact congrArg (fun k : ℕ => ((k / 2 : ℕ) : ℤ)) (congrArg₂ (· * ·) e1 e2)
  have hcorr3 : (∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ c ∈ range (n + 1),
      if 3 * a + 2 * b + c + 6 = n then (if a < c then (1 : ℤ) else 0) else 0) =
      coeff n (Xz ^ 7 * G0 4 * G0 2 * G0 1) := by
    simp only [G0, G1, G2, Gk, Gk2, Gfl2]
    rw [coeff_S3 (by decide : 0 < 4) (by decide : 0 < 2) (by decide : 0 < 1)]
    have hL : (∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ c ∈ range (n + 1),
        if 3 * a + 2 * b + c + 6 = n then (if a < c then (1 : ℤ) else 0) else 0) =
        ∑ p ∈ (range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)).filter (fun p => 3 * p.1 + 2 * p.2.1 + p.2.2 + 6 = n ∧ p.1 < p.2.2), (1 : ℤ) := by
      simp only [Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; apply Finset.sum_congr rfl; intro c _
      split_ifs <;> first | rfl | (exfalso; omega)
    have hR : (∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1), ∑ w ∈ range (n + 1),
        if 4 * u + 2 * v + 1 * w + 7 = n then (1 : ℤ) * 1 * 1 else 0) =
        ∑ q ∈ (range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)).filter (fun q => 4 * q.1 + 2 * q.2.1 + q.2.2 + 7 = n), (1 : ℤ) := by
      simp only [Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro w _
      split_ifs <;> first | (exfalso; omega) | ring
    rw [hL, hR]
    refine Finset.sum_nbij' (fun p => (p.1, p.2.1, p.2.2 - p.1 - 1)) (fun q => (q.1, q.2.1, q.1 + q.2.2 + 1)) ?_ ?_ ?_ ?_ ?_
    · intro ⟨a, b, c⟩ hp; simp only [mem_filter, mem_product, mem_range] at hp ⊢; (repeat apply And.intro) <;> omega
    · intro ⟨a, b, d⟩ hq; simp only [mem_filter, mem_product, mem_range] at hq ⊢; (repeat apply And.intro) <;> omega
    · intro ⟨a, b, c⟩ hp; simp only [mem_filter, mem_product, mem_range] at hp; ext <;> dsimp <;> omega
    · intro ⟨a, b, d⟩ hq; simp only [mem_filter, mem_product, mem_range] at hq; ext <;> dsimp <;> omega
    · intro _ _; rfl
  have hb2 : (∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ c ∈ range (n + 1),
      if 3 * a + 2 * b + c + 6 = n then (((b * (b + 1) / 2 : ℕ) : ℤ)) else 0) =
      coeff n (Xz ^ 8 * G0 3 * G2 2 * G0 1) := by
    simp only [G0, G1, G2, Gk, Gk2, Gfl2]
    rw [coeff_S3 (by decide : 0 < 3) (by decide : 0 < 2) (by decide : 0 < 1)]
    have hL : (∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ c ∈ range (n + 1),
        if 3 * a + 2 * b + c + 6 = n then (((b * (b + 1) / 2 : ℕ) : ℤ)) else 0) =
        ∑ p ∈ (range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)).filter (fun p => 3 * p.1 + 2 * p.2.1 + p.2.2 + 6 = n ∧ 1 ≤ p.2.1),
          (((p.2.1 * (p.2.1 + 1) / 2 : ℕ) : ℤ)) := by
      simp only [Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; apply Finset.sum_congr rfl; intro c _
      split_ifs <;> first | rfl | (rw [show b = 0 by omega]; simp) | (exfalso; omega)
    have hR : (∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1), ∑ w ∈ range (n + 1),
        if 3 * u + 2 * v + 1 * w + 8 = n then (1 : ℤ) * (((v + 1) * (v + 2) / 2 : ℕ) : ℤ) * 1 else 0) =
        ∑ q ∈ (range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)).filter (fun q => 3 * q.1 + 2 * q.2.1 + q.2.2 + 8 = n),
          (((q.2.1 + 1) * (q.2.1 + 2) / 2 : ℕ) : ℤ) := by
      simp only [Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro w _
      split_ifs <;> first | (exfalso; omega) | ring
    rw [hL, hR]
    refine Finset.sum_nbij' (fun p => (p.1, p.2.1 - 1, p.2.2)) (fun q => (q.1, q.2.1 + 1, q.2.2)) ?_ ?_ ?_ ?_ ?_
    · intro ⟨a, b, c⟩ hp; simp only [mem_filter, mem_product, mem_range] at hp ⊢; (repeat apply And.intro) <;> omega
    · intro ⟨a, v, c⟩ hq; simp only [mem_filter, mem_product, mem_range] at hq ⊢; (repeat apply And.intro) <;> omega
    · intro ⟨a, b, c⟩ hp; simp only [mem_filter, mem_product, mem_range] at hp; ext <;> dsimp <;> omega
    · intro ⟨a, v, c⟩ hq; simp only [mem_filter, mem_product, mem_range] at hq; ext <;> dsimp <;> omega
    · intro ⟨a, b, c⟩ hp; simp only [mem_filter, mem_product, mem_range] at hp
      have e1 : b = b - 1 + 1 := by omega
      have e2 : b + 1 = b - 1 + 2 := by omega
      dsimp only; rw [← e1, ← e2]
  -- Expand GF0_expr and match term by term!
  simp only [GF0_expr, map_add, map_sub]
  rw [← hcorr1, ← hcorr2, ← hcorr3]
  repeat rw [coeff_ofNat_mul]
  rw [← hb2]
  simp only [G0, Gk, Gk2, coeff_S3 (by decide : 0 < 3) (by decide : 0 < 2) (by decide : 0 < 1)]
  have hsum_eq : ∀ a ∈ range (n + 1), ∀ b ∈ range (n + 1), ∀ c ∈ range (n + 1),
      (if 3 * a + 2 * b + c + 6 = n then ((Fiber0 a b c).card : ℤ) else 0) =
      (if 3 * a + 2 * b + 1 * c + 6 = n then (a : ℤ) ^ 2 * 1 * 1 else 0) +
      4 * (if 3 * a + 2 * b + 1 * c + 6 = n then (a : ℤ) * 1 * 1 else 0) +
      15 * (if 3 * a + 2 * b + 1 * c + 6 = n then (1 : ℤ) * 1 * 1 else 0) +
      2 * (if 3 * a + 2 * b + 1 * c + 6 = n then (a : ℤ) * (b : ℤ) * 1 else 0) +
      3 * (if 3 * a + 2 * b + c + 6 = n then (((b * (b + 1) / 2 : ℕ) : ℤ)) else 0) +
      9 * (if 3 * a + 2 * b + 1 * c + 6 = n then (1 : ℤ) * (b : ℤ) * 1 else 0) +
      3 * (if 3 * a + 2 * b + 1 * c + 6 = n then (1 : ℤ) * (b : ℤ) * (c : ℤ) else 0) +
      5 * (if 3 * a + 2 * b + 1 * c + 6 = n then (1 : ℤ) * 1 * (c : ℤ) else 0) -
      (if 3 * a + 2 * b + c + 6 = n then (if c + 2 ≤ a then ((a - c - 1 : ℕ) : ℤ) * ((a - c - 2 : ℕ) : ℤ) else 0) else 0) +
      (if 3 * a + 2 * b + c + 6 = n then (if c + 2 ≤ b then (((b - c - 1) * (b - c) / 2 : ℕ) : ℤ) else 0) else 0) -
      (if 3 * a + 2 * b + c + 6 = n then (if a < c then (1 : ℤ) else 0) else 0) := by
    intro a _ b _ c _
    rw [Fiber0_card]
    split_ifs <;> first | (exfalso; omega) | ring
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => Finset.sum_congr rfl (fun c hc => hsum_eq a ha b hb c hc)))]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

lemma GF0_eq : GF0 = GF0_expr := by ext n; simp only [GF0, coeff_mk]; exact P0_ncard n

set_option maxHeartbeats 800000 in
lemma GF0_mul_Q : GF0 * Qpoly =
    15 * Xz ^ 6 + 49 * Xz ^ 7 + 104 * Xz ^ 8 + 174 * Xz ^ 9 + 248 * Xz ^ 10 + 318 * Xz ^ 11 +
    371 * Xz ^ 12 + 405 * Xz ^ 13 + 418 * Xz ^ 14 + 401 * Xz ^ 15 + 361 * Xz ^ 16 + 304 * Xz ^ 17 +
    234 * Xz ^ 18 + 160 * Xz ^ 19 + 90 * Xz ^ 20 + 37 * Xz ^ 21 + 3 * Xz ^ 22 - 10 * Xz ^ 23 -
    8 * Xz ^ 24 - 2 * Xz ^ 25 := by
  rw [GF0_eq]; unfold GF0_expr
  have h1 := hG0 (by decide : 0 < 1); simp only [pow_one] at h1
  have h2 := hG0 (by decide : 0 < 2)
  have h3 := hG0 (by decide : 0 < 3)
  have h4 := hG0 (by decide : 0 < 4)
  have hk1 := hGk (by decide : 0 < 1); simp only [pow_one] at hk1
  have hk2 := hGk (by decide : 0 < 2)
  have hk3 := hGk (by decide : 0 < 3)
  have hk23 := hGk2 (by decide : 0 < 3)
  have h22 := hG2 (by decide : 0 < 2)
  have h23 := hG2 (by decide : 0 < 3)
  -- Multiply each of the 11 terms by Qpoly!
  have t1 : Xz ^ 6 * Gk2 3 * G0 2 * G0 1 * Qpoly =
      Xz ^ 9 * (1 + Xz ^ 3) * ((1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (Gk2 3 * (1 - Xz ^ 3) ^ 3) * (G0 2 * (1 - Xz ^ 2)) * (G0 1 * (1 - Xz)) *
            (Xz ^ 6 * ((1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) * (1 + Xz ^ 3 + Xz ^ 6))) := by unfold Qpoly; ring
      _ = _ := by rw [hk23, h2, h1]; ring
  have t2 : Xz ^ 6 * Gk 3 * G0 2 * G0 1 * Qpoly =
      Xz ^ 9 * ((1 - Xz) * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 2 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (Gk 3 * (1 - Xz ^ 3) ^ 2) * (G0 2 * (1 - Xz ^ 2)) * (G0 1 * (1 - Xz)) *
            (Xz ^ 6 * ((1 - Xz) * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 2 * (1 + Xz ^ 3 + Xz ^ 6))) := by unfold Qpoly; ring
      _ = _ := by rw [hk3, h2, h1]; ring
  have t3 : Xz ^ 6 * G0 3 * G0 2 * G0 1 * Qpoly =
      Xz ^ 6 * ((1 - Xz) ^ 2 * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (G0 3 * (1 - Xz ^ 3)) * (G0 2 * (1 - Xz ^ 2)) * (G0 1 * (1 - Xz)) *
            (Xz ^ 6 * ((1 - Xz) ^ 2 * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6))) := by unfold Qpoly; ring
      _ = _ := by rw [h3, h2, h1]; ring
  have t4 : Xz ^ 6 * Gk 3 * Gk 2 * G0 1 * Qpoly =
      Xz ^ 11 * ((1 + Xz) ^ 2 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 2 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (Gk 3 * (1 - Xz ^ 3) ^ 2) * (Gk 2 * (1 - Xz ^ 2) ^ 2) * (G0 1 * (1 - Xz)) *
            (Xz ^ 6 * ((1 + Xz) ^ 2 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 2 * (1 + Xz ^ 3 + Xz ^ 6))) := by unfold Qpoly; ring
      _ = _ := by rw [hk3, hk2, h1]; ring
  have t5 : Xz ^ 8 * G0 3 * G2 2 * G0 1 * Qpoly =
      Xz ^ 8 * ((1 + Xz) * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (G0 3 * (1 - Xz ^ 3)) * (G2 2 * (1 - Xz ^ 2) ^ 3) * (G0 1 * (1 - Xz)) *
            (Xz ^ 8 * ((1 + Xz) * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6))) := by unfold Qpoly; ring
      _ = _ := by rw [h3, h22, h1]; ring
  have t6 : Xz ^ 6 * G0 3 * Gk 2 * G0 1 * Qpoly =
      Xz ^ 8 * ((1 - Xz) * (1 + Xz) ^ 2 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (G0 3 * (1 - Xz ^ 3)) * (Gk 2 * (1 - Xz ^ 2) ^ 2) * (G0 1 * (1 - Xz)) *
            (Xz ^ 6 * ((1 - Xz) * (1 + Xz) ^ 2 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6))) := by unfold Qpoly; ring
      _ = _ := by rw [h3, hk2, h1]; ring
  have t7 : Xz ^ 6 * G0 3 * Gk 2 * Gk 1 * Qpoly =
      Xz ^ 9 * ((1 + Xz) ^ 2 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (G0 3 * (1 - Xz ^ 3)) * (Gk 2 * (1 - Xz ^ 2) ^ 2) * (Gk 1 * (1 - Xz) ^ 2) *
            (Xz ^ 6 * ((1 + Xz) ^ 2 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6))) := by unfold Qpoly; ring
      _ = _ := by rw [h3, hk2, hk1]; ring
  have t8 : Xz ^ 6 * G0 3 * G0 2 * Gk 1 * Qpoly =
      Xz ^ 7 * ((1 - Xz) * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (G0 3 * (1 - Xz ^ 3)) * (G0 2 * (1 - Xz ^ 2)) * (Gk 1 * (1 - Xz) ^ 2) *
            (Xz ^ 6 * ((1 - Xz) * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6))) := by unfold Qpoly; ring
      _ = _ := by rw [h3, h2, hk1]; ring
  have t9 : Xz ^ 15 * G0 4 * G2 3 * G0 2 * Qpoly =
      Xz ^ 15 * ((1 + Xz) ^ 2 * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (G0 4 * (1 - Xz ^ 4)) * (G2 3 * (1 - Xz ^ 3) ^ 3) * (G0 2 * (1 - Xz ^ 2)) *
            (Xz ^ 15 * ((1 + Xz) ^ 2 * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) * (1 + Xz ^ 3 + Xz ^ 6))) := by unfold Qpoly; ring
      _ = _ := by rw [h4, h23, h2]; ring
  have t10 : Xz ^ 10 * G0 3 * G0 3 * G2 2 * Qpoly =
      Xz ^ 10 * ((1 + Xz) * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 2 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (G0 3 * (1 - Xz ^ 3)) * (G0 3 * (1 - Xz ^ 3)) * (G2 2 * (1 - Xz ^ 2) ^ 3) *
            (Xz ^ 10 * ((1 + Xz) * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 2 * (1 + Xz ^ 3 + Xz ^ 6))) := by unfold Qpoly; ring
      _ = _ := by rw [h3, h22]; ring
  have t11 : Xz ^ 7 * G0 4 * G0 2 * G0 1 * Qpoly =
      Xz ^ 7 * ((1 - Xz) ^ 2 * (1 + Xz) ^ 2 * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 4 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (G0 4 * (1 - Xz ^ 4)) * (G0 2 * (1 - Xz ^ 2)) * (G0 1 * (1 - Xz)) *
            (Xz ^ 7 * ((1 - Xz) ^ 2 * (1 + Xz) ^ 2 * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 4 * (1 + Xz ^ 3 + Xz ^ 6))) := by unfold Qpoly; ring
      _ = _ := by rw [h4, h2, h1]; ring
  calc _ = (Xz ^ 6 * Gk2 3 * G0 2 * G0 1 * Qpoly) + 4 * (Xz ^ 6 * Gk 3 * G0 2 * G0 1 * Qpoly) +
        15 * (Xz ^ 6 * G0 3 * G0 2 * G0 1 * Qpoly) + 2 * (Xz ^ 6 * Gk 3 * Gk 2 * G0 1 * Qpoly) +
        3 * (Xz ^ 8 * G0 3 * G2 2 * G0 1 * Qpoly) + 9 * (Xz ^ 6 * G0 3 * Gk 2 * G0 1 * Qpoly) +
        3 * (Xz ^ 6 * G0 3 * Gk 2 * Gk 1 * Qpoly) + 5 * (Xz ^ 6 * G0 3 * G0 2 * Gk 1 * Qpoly) -
        2 * (Xz ^ 15 * G0 4 * G2 3 * G0 2 * Qpoly) + (Xz ^ 10 * G0 3 * G0 3 * G2 2 * Qpoly) -
        (Xz ^ 7 * G0 4 * G0 2 * G0 1 * Qpoly) := by ring
    _ = _ := by rw [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11]; ring

/-! ### Section 8: Pattern P1 (`0 < a = x0 = x1 < b = x2`) -/

abbrev Elem1 (a b x3 x4 x5 : ℕ) : Prop :=
  x3 + x4 ≤ a + b ∧ x3 + x5 ≤ a + b ∧ x4 + x5 ≤ 2 * a ∧
  a + b - (x3 + x4) ≤ x3 ∧ x5 ≤ x4 ∧
  (x3 + x4 = a + b → a ≤ x3 ∧ a ≤ x4) ∧
  (x3 = 0 → a ≤ a + b - (x3 + x4) ∧ a ≤ x4 ∧ a ≤ a + b - (x3 + x5) ∧ a ≤ x5) ∧
  (x4 = 0 → a ≤ a + b - (x3 + x4) ∧ a ≤ x3 ∧ a ≤ 2 * a - (x4 + x5) ∧ a ≤ x5) ∧
  (x3 + x5 = a + b → a ≤ x3 ∧ a ≤ x5) ∧
  (x5 = 0 → a ≤ a + b - (x3 + x5) ∧ a ≤ x3 ∧ a ≤ 2 * a - (x4 + x5) ∧ a ≤ x4 ∧ a + b - (x3 + x4) ≤ a) ∧
  (x4 + x5 = 2 * a → a ≤ x4 ∧ a ≤ x5)

set_option maxHeartbeats 1500000 in
lemma mem_P1_iff (n : ℕ) (x : Six) :
    x ∈ P1 n ↔ ∃ a b : ℕ, 0 < a ∧ a < b ∧ 2 * a + b = n ∧ x 0 = a ∧ x 1 = a ∧ x 2 = b ∧
      Elem1 a b (x 3) (x 4) (x 5) := by
  constructor
  · rintro ⟨⟨hadm, hn, _⟩, hx0pos, hx01, hx12⟩
    have hw := adm_zero_walls hadm
    obtain ⟨h1, h2, h3, hlex⟩ := hadm
    set a := x 0; set b := x 2
    have hx1 : x 1 = a := hx01.symm
    refine ⟨a, b, hx0pos, by omega, by omega, rfl, hx1, rfl,
      by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_contra hlt
      apply hlex (Equiv.refl _) (mkP ![0, 2, 1, 3] ![0, 2, 1, 3])
      apply flat_lt_of_row1
      · simp only [row, mkP, Equiv.refl_apply, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3, M_00, M_01, M_02, M_03, M_mk_00, M_mk_01, M_mk_02, M_mk_03, hx1]; rfl
      · simp only [row, mkP, Equiv.refl_apply, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33, M_mk_00, M_mk_01, M_mk_02, M_mk_03, M_mk_10, M_mk_11, M_mk_12, M_mk_13, M_mk_20, M_mk_21, M_mk_22, M_mk_23, M_mk_30, M_mk_31, M_mk_32, M_mk_33]; by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
    · by_contra hlt
      apply hlex (mkP ![0, 2, 1, 3] ![0, 2, 1, 3]) (mkP ![0, 2, 1, 3] ![0, 2, 1, 3])
      apply flat_lt_of_row1
      · simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3, M_00, M_01, M_02, M_03, M_mk_00, M_mk_01, M_mk_02, M_mk_03, hx1]; rfl
      · simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33, M_mk_00, M_mk_01, M_mk_02, M_mk_03, M_mk_10, M_mk_11, M_mk_12, M_mk_13, M_mk_20, M_mk_21, M_mk_22, M_mk_23, M_mk_30, M_mk_31, M_mk_32, M_mk_33]; by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
    · intro hd1; have := hw.1 (by omega); omega
    · intro hx3; have := hw.2.1 hx3; omega
    · intro hx4; have := hw.2.2.1 hx4; omega
    · intro hd2; have := hw.2.2.2.1 (by omega); omega
    · intro hx5
      have hw5 := hw.2.2.2.2.1 hx5
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      by_contra hlt
      apply hlex (mkP ![3, 0, 1, 2] ![1, 2, 3, 0]) (mkP ![2, 1, 3, 0] ![3, 1, 0, 2])
      apply flat_lt_of_row1
      · simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33, M_mk_00, M_mk_01, M_mk_02, M_mk_03, M_mk_10, M_mk_11, M_mk_12, M_mk_13, M_mk_20, M_mk_21, M_mk_22, M_mk_23, M_mk_30, M_mk_31, M_mk_32, M_mk_33, List.cons.injEq, and_true]; (repeat apply And.intro) <;> omega
      · simp only [row, mkP, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33, M_mk_00, M_mk_01, M_mk_02, M_mk_03, M_mk_10, M_mk_11, M_mk_12, M_mk_13, M_mk_20, M_mk_21, M_mk_22, M_mk_23, M_mk_30, M_mk_31, M_mk_32, M_mk_33]; by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
    · intro hd3; have := hw.2.2.2.2.2 (by omega); omega
  · rintro ⟨a, b, ha, hab, hn, hx0, hx1, hx2, h1, h2, h3, hd13, h54, wd1, wx3, wx4, wd2, wx5, wd3⟩
    refine ⟨⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by simp [reg, hx0, hx1]⟩,
      by omega, by omega, by omega⟩
    rw [imp_iff_not_or] at wd1 wx3 wx4 wd2 wx5 wd3
    intro s t
    apply not_flat_lt_of_rows
    · (obtain ⟨v_hs0, hs0⟩ : ∃ v : Fin 4, s 0 = v := ⟨s 0, rfl⟩; fin_cases v_hs0)
      · simp only [row, M_00, M_01, M_02, M_03]; rw [hs0]; exact perm4_row_ge_explicit (M x 0) (M_00 x) (M_01 x) (M_02 x) (M_03 x) t (by omega)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)
      · simp only [row, M_00, M_01, M_02, M_03]; rw [hs0]; exact perm4_row_ge_explicit (M x 1) (M_10 x) (M_11 x) (M_12 x) (M_13 x) t (by omega)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)
      · simp only [row, M_00, M_01, M_02, M_03]; rw [hs0]; exact perm4_row_ge_explicit (M x 2) (M_20 x) (M_21 x) (M_22 x) (M_23 x) t (by omega)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)
      · simp only [row, M_00, M_01, M_02, M_03]; rw [hs0]; exact perm4_row_ge_explicit (M x 3) (M_30 x) (M_31 x) (M_32 x) (M_33 x) t (by omega)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)
    · intro e0
      clear wd1 wx3 wx4 wd2 wd3
      have ⟨e00, e01, e02, e03⟩ := row0_eq_unpack e0
      rw [row, row, list4_lt_iff]
      simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33]
      simp only [M_eq_Mv] at e00 e01 e02 e03 ⊢
      have hs01 : (s 0).val ≠ (s 1).val := Fin.val_ne_of_ne (s.injective.ne (by decide))
      have ht01 : (t 0).val ≠ (t 1).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht02 : (t 0).val ≠ (t 2).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht03 : (t 0).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht12 : (t 1).val ≠ (t 2).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht13 : (t 1).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht23 : (t 2).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have hr0lt : (s 0).val < 4 := (s 0).isLt
      have hr1lt : (s 1).val < 4 := (s 1).isLt
      have hc0lt : (t 0).val < 4 := (t 0).isLt
      have hc1lt : (t 1).val < 4 := (t 1).isLt
      have hc2lt : (t 2).val < 4 := (t 2).isLt
      have hc3lt : (t 3).val < 4 := (t 3).isLt
      rcases (⟨_, rfl⟩ : ∃ r0, (s 0).val = r0) with ⟨r0, hr0e⟩
      rcases (⟨_, rfl⟩ : ∃ r1, (s 1).val = r1) with ⟨r1, hr1e⟩
      rcases (⟨_, rfl⟩ : ∃ c0, (t 0).val = c0) with ⟨c0, hc0e⟩
      rcases (⟨_, rfl⟩ : ∃ c1, (t 1).val = c1) with ⟨c1, hc1e⟩
      rcases (⟨_, rfl⟩ : ∃ c2, (t 2).val = c2) with ⟨c2, hc2e⟩
      rcases (⟨_, rfl⟩ : ∃ c3, (t 3).val = c3) with ⟨c3, hc3e⟩
      rw [hr0e] at hr0lt hs01 e00 e01 e02 e03
      rw [hr1e] at hr1lt hs01 ⊢
      rw [hc0e] at hc0lt ht01 ht02 ht03 e00 ⊢
      rw [hc1e] at hc1lt ht01 ht12 ht13 e01 ⊢
      rw [hc2e] at hc2lt ht02 ht12 ht23 e02 ⊢
      rw [hc3e] at hc3lt ht03 ht13 ht23 e03 ⊢
      clear hr0e hr1e hc0e hc1e hc2e hc3e e0
      interval_cases r0 <;>
        (interval_cases c0 <;> simp only [Mv] at e00 <;> (try omega)) <;>
        (interval_cases c1 <;> (try exact absurd rfl ht01) <;> simp only [Mv] at e01 <;> (try omega)) <;>
        (interval_cases c2 <;> (try exact absurd rfl ht02) <;> (try exact absurd rfl ht12) <;> simp only [Mv] at e02 <;> (try omega)) <;>
        (interval_cases c3 <;> (try exact absurd rfl ht03) <;> (try exact absurd rfl ht13) <;> (try exact absurd rfl ht23) <;> simp only [Mv] at e03 <;> (try omega)) <;>
        (interval_cases r1 <;> (try exact absurd rfl hs01) <;> simp only [Mv] <;> omega)
    · intro e0 e1
      clear wd1 wx3 wx4 wd2 wd3
      have ⟨e00, e01, e02, e03⟩ := row0_eq_unpack e0
      simp only [row, List.cons.injEq, and_true] at e1
      obtain ⟨e10, e11, e12, e13⟩ := e1
      rw [row, row, list4_lt_iff]
      simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33] at e10 e11 e12 e13 ⊢
      simp only [M_eq_Mv] at e00 e01 e02 e03 e10 e11 e12 e13 ⊢
      have hs01 : (s 0).val ≠ (s 1).val := Fin.val_ne_of_ne (s.injective.ne (by decide))
      have hs02 : (s 0).val ≠ (s 2).val := Fin.val_ne_of_ne (s.injective.ne (by decide))
      have hs12 : (s 1).val ≠ (s 2).val := Fin.val_ne_of_ne (s.injective.ne (by decide))
      have ht01 : (t 0).val ≠ (t 1).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht02 : (t 0).val ≠ (t 2).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht03 : (t 0).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht12 : (t 1).val ≠ (t 2).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht13 : (t 1).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht23 : (t 2).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have hr0lt : (s 0).val < 4 := (s 0).isLt
      have hr1lt : (s 1).val < 4 := (s 1).isLt
      have hr2lt : (s 2).val < 4 := (s 2).isLt
      have hc0lt : (t 0).val < 4 := (t 0).isLt
      have hc1lt : (t 1).val < 4 := (t 1).isLt
      have hc2lt : (t 2).val < 4 := (t 2).isLt
      have hc3lt : (t 3).val < 4 := (t 3).isLt
      rcases (⟨_, rfl⟩ : ∃ r0, (s 0).val = r0) with ⟨r0, hr0e⟩
      rcases (⟨_, rfl⟩ : ∃ r1, (s 1).val = r1) with ⟨r1, hr1e⟩
      rcases (⟨_, rfl⟩ : ∃ r2, (s 2).val = r2) with ⟨r2, hr2e⟩
      rcases (⟨_, rfl⟩ : ∃ c0, (t 0).val = c0) with ⟨c0, hc0e⟩
      rcases (⟨_, rfl⟩ : ∃ c1, (t 1).val = c1) with ⟨c1, hc1e⟩
      rcases (⟨_, rfl⟩ : ∃ c2, (t 2).val = c2) with ⟨c2, hc2e⟩
      rcases (⟨_, rfl⟩ : ∃ c3, (t 3).val = c3) with ⟨c3, hc3e⟩
      rw [hr0e] at hr0lt hs01 hs02 e00 e01 e02 e03
      rw [hr1e] at hr1lt hs01 hs12 e10 e11 e12 e13
      rw [hr2e] at hr2lt hs02 hs12 ⊢
      rw [hc0e] at hc0lt ht01 ht02 ht03 e00 e10 ⊢
      rw [hc1e] at hc1lt ht01 ht12 ht13 e01 e11 ⊢
      rw [hc2e] at hc2lt ht02 ht12 ht23 e02 e12 ⊢
      rw [hc3e] at hc3lt ht03 ht13 ht23 e03 e13 ⊢
      clear hr0e hr1e hr2e hc0e hc1e hc2e hc3e e0
      interval_cases r0 <;>
        (interval_cases c0 <;> simp only [Mv] at e00 <;> (try omega)) <;>
        (interval_cases c1 <;> (try exact absurd rfl ht01) <;> simp only [Mv] at e01 <;> (try omega)) <;>
        (interval_cases c2 <;> (try exact absurd rfl ht02) <;> (try exact absurd rfl ht12) <;> simp only [Mv] at e02 <;> (try omega)) <;>
        (interval_cases c3 <;> (try exact absurd rfl ht03) <;> (try exact absurd rfl ht13) <;> (try exact absurd rfl ht23) <;> simp only [Mv] at e03 <;> (try omega)) <;>
        (interval_cases r1 <;> (try exact absurd rfl hs01) <;> simp only [Mv] at e10 e11 e12 e13 <;> (try omega)) <;>
        (interval_cases r2 <;> (try exact absurd rfl hs02) <;> (try exact absurd rfl hs12) <;> simp only [Mv] <;> omega)
    · exact not_row3_lt (by omega) (by omega) (by omega) s t

def Fiber1 (a b : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((range (a + b + 1)) ×ˢ (range (2 * a + 1)) ×ˢ (range (2 * a + 1))).filter
    (fun t => Elem1 a b t.1 t.2.1 t.2.2)

lemma sum_even_pairs (M : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range (2 * M), f i) = ∑ p ∈ range M, (f (2 * p) + f (2 * p + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

lemma Fiber1_card {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    (Fiber1 a b).card =
      (∑ k ∈ (range a).filter (fun k => 1 ≤ k),
        ∑ p ∈ range (a - k), (2 * (a - 1 - k - p) + 1 + k + (b - a))) +
      (min a (b - a) + 1) +
      (b / 2 + 1) +
      (∑ x4 ∈ (range (min b (2 * a - 2) + 1)).filter (fun x4 => a ≤ x4), (2 * a - 1 - x4)) := by
  -- Split Fiber1 into 4 disjoint sets: W1 (x5=0), W2 (d3=0, x5>=1), W3 (d1=0, x5>=1, d3>=1), Int (d1,x5,d3>=1)
  let W1 := (Fiber1 a b).filter (fun t => t.2.2 = 0)
  let W2 := (Fiber1 a b).filter (fun t => 1 ≤ t.2.2 ∧ t.2.1 + t.2.2 = 2 * a)
  let W3 := (Fiber1 a b).filter (fun t => 1 ≤ t.2.2 ∧ t.2.1 + t.2.2 < 2 * a ∧ t.1 + t.2.1 = a + b)
  let Int1 := (Fiber1 a b).filter (fun t => 1 ≤ t.2.2 ∧ t.2.1 + t.2.2 < 2 * a ∧ t.1 + t.2.1 < a + b)
  have hpart : Fiber1 a b = Int1 ∪ W1 ∪ W2 ∪ W3 := by
    ext ⟨x3, x4, x5⟩
    simp only [Int1, W1, W2, W3, mem_union, mem_filter]
    constructor
    · intro h
      dsimp only [Fiber1] at h
      have he := (mem_filter.mp h).2; dsimp only [Elem1] at he
      by_cases e5 : x5 = 0
      · left; left; right; exact ⟨h, e5⟩
      · by_cases ed3 : x4 + x5 = 2 * a
        · left; right; exact ⟨h, by omega, ed3⟩
        · by_cases ed1 : x3 + x4 = a + b
          · right; exact ⟨h, by omega, by omega, ed1⟩
          · left; left; left; exact ⟨h, by omega, by omega, by omega⟩
    · rintro (((h | h) | h) | h) <;> exact h.1
  have d1 : Disjoint Int1 W1 := by rw [Finset.disjoint_left]; rintro t h1 h2; simp only [Int1, W1, mem_filter] at h1 h2; omega
  have d2 : Disjoint (Int1 ∪ W1) W2 := by rw [Finset.disjoint_left]; rintro t h1 h2; simp only [Int1, W1, W2, mem_union, mem_filter] at h1 h2; rcases h1 with h1 | h1 <;> omega
  have d3 : Disjoint (Int1 ∪ W1 ∪ W2) W3 := by rw [Finset.disjoint_left]; rintro t h1 h2; simp only [Int1, W1, W2, W3, mem_union, mem_filter] at h1 h2; rcases h1 with (h1 | h1) | h1 <;> omega
  rw [hpart, card_union_of_disjoint d3, card_union_of_disjoint d2, card_union_of_disjoint d1]
  -- W1: x5=0 => x4=a, max a (b-a) <= x3 <= b (count min a (b-a) + 1)
  have hcW1 : W1.card = min a (b - a) + 1 := by
    let G := (range (min a (b - a) + 1)).image (fun t => (b - t, a, 0))
    have hW1 : W1 = G := by
      ext ⟨x3, x4, x5⟩
      simp only [W1, Fiber1, G, mem_filter, mem_product, mem_range, mem_image, Prod.mk.injEq, Elem1]
      constructor
      · rintro ⟨⟨_, ⟨h1, h2, h3, hd13, h54, _, _, _, _, wx5, _⟩⟩, hx5⟩
        have := wx5 hx5
        exact ⟨b - x3, by omega, by omega, by omega, hx5.symm⟩
      · rintro ⟨t, ht, rfl, rfl, rfl⟩
        refine ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega, by omega, by omega,
          ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
        all_goals (intro; (repeat apply And.intro) <;> omega)
    rw [hW1, card_image_of_injOn (fun p hp q hq h => by simp only [Finset.mem_coe, mem_range] at hp hq; simp only [Prod.mk.injEq] at h; omega), card_range]
  -- W2: d3=0, x5>=1 => x4=a, x5=a, x3 in [b - b/2 .. b] (count b/2 + 1)
  have hcW2 : W2.card = b / 2 + 1 := by
    let G := (range (b / 2 + 1)).image (fun t => (b - t, a, a))
    have hW2 : W2 = G := by
      ext ⟨x3, x4, x5⟩
      simp only [W2, Fiber1, G, mem_filter, mem_product, mem_range, mem_image, Prod.mk.injEq, Elem1]
      constructor
      · rintro ⟨⟨_, ⟨h1, h2, h3, hd13, h54, _, _, _, _, _, wd3⟩⟩, hx5, hd3⟩
        have := wd3 hd3
        exact ⟨b - x3, by omega, by omega, by omega, by omega⟩
      · rintro ⟨t, ht, rfl, rfl, rfl⟩
        refine ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega, by omega, by omega,
          ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega, by omega⟩
        all_goals (intro; (repeat apply And.intro) <;> omega)
    rw [hW2, card_image_of_injOn (fun p hp q hq h => by simp only [Finset.mem_coe, mem_range] at hp hq; simp only [Prod.mk.injEq] at h; omega), card_range]
  -- W3: d1=0, x5>=1, d3>=1 => a <= x4 <= min b (2*a - 2), x3 = a+b-x4, 1 <= x5 <= 2*a - 1 - x4
  have hcW3 : W3.card = ∑ x4 ∈ (range (min b (2 * a - 2) + 1)).filter (fun x4 => a ≤ x4), (2 * a - 1 - x4) := by
    let G := ((range (min b (2 * a - 2) + 1)).filter (fun x4 => a ≤ x4)).biUnion (fun x4 =>
      mkMap (range (2 * a - 1 - x4)) (fun t => (a + b - x4, x4, t + 1)) (fun p q h => by simpa using h))
    have hW3 : W3 = G := by
      ext ⟨x3, x4, x5⟩
      simp only [W3, Fiber1, G, mem_filter, mem_product, mem_range, mem_biUnion, mem_mkMap, Prod.mk.injEq, Elem1]
      constructor
      · rintro ⟨⟨_, ⟨h1, h2, h3, hd13, h54, wd1, _, _, _, _, _⟩⟩, hx5, hd3, hd1⟩
        have := wd1 hd1
        exact ⟨x4, ⟨by omega, by omega⟩, x5 - 1, by omega, by omega, rfl, by omega⟩
      · rintro ⟨y4, ⟨hy4a, hy4b⟩, t, ht, rfl, rfl, rfl⟩
        refine ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega, by omega, by omega,
          ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega, by omega, by omega⟩
        all_goals (intro; (repeat apply And.intro) <;> omega)
    rw [hW3, Finset.card_biUnion]
    · simp only [card_mkMap, Finset.card_range]
    · intro u1 _ u2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; rintro x h1 h2
      simp only [mem_mkMap] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2
      have := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) h2; try dsimp only at this; omega
  -- Int1: 1 <= x4 <= 2*a - 2, 1 <= x5 <= min x4 (2*a - 1 - x4), (a+b-x4+1)/2 <= x3 <= a+b-1-x4
  have hcInt : Int1.card = ∑ k ∈ (range a).filter (fun k => 1 ≤ k),
      ∑ p ∈ range (a - k), (2 * (a - 1 - k - p) + 1 + k + (b - a)) := by
    let G := ((range (2 * a - 1)).filter (fun x4 => 1 ≤ x4)).biUnion (fun x4 =>
      mkMap ((range (min x4 (2 * a - 1 - x4))) ×ˢ (range ((a + b - x4) / 2)))
        (fun t => ((a + b - x4 + 1) / 2 + t.2, x4, t.1 + 1)) (fun p q h => by
          simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)))
    have hInt : Int1 = G := by
      ext ⟨x3, x4, x5⟩
      simp only [Int1, Fiber1, G, mem_filter, mem_product, mem_range, mem_biUnion, mem_mkMap, Prod.mk.injEq, Elem1]
      constructor
      · rintro ⟨⟨_, ⟨h1, h2, h3, hd13, h54, _, _, _, _, _, _⟩⟩, hx5, hd3, hd1⟩
        exact ⟨x4, ⟨by omega, by omega⟩, (x5 - 1, x3 - (a + b - x4 + 1) / 2), ⟨by omega, by omega⟩,
          by omega, rfl, by omega⟩
      · rintro ⟨y4, ⟨hy4a, hy4b⟩, ⟨t1, t2⟩, ⟨ht1, ht2⟩, rfl, rfl, rfl⟩
        refine ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega, by omega, by omega,
          ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega, by omega, by omega⟩
        all_goals (intro; (repeat apply And.intro) <;> omega)
    have hG : G.card = ∑ x4 ∈ (range (2 * a - 1)).filter (fun x4 => 1 ≤ x4),
        min x4 (2 * a - 1 - x4) * ((a + b - x4) / 2) := by
      dsimp only [G]; rw [Finset.card_biUnion]
      · simp only [card_mkMap, Finset.card_product, Finset.card_range]
      · intro u1 _ u2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; rintro x h1 h2
        simp only [mem_mkMap] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2
        have := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) h2; try dsimp only at this; omega
    rw [hInt, hG]
    -- Rewrite min x4 (2*a - 1 - x4) as sum over k in [1 .. a-1] with k <= x4 <= 2*a - 1 - k
    have hmin : ∀ x4 ∈ (range (2 * a - 1)).filter (fun x4 => 1 ≤ x4),
        min x4 (2 * a - 1 - x4) * ((a + b - x4) / 2) =
        ∑ k ∈ (range a).filter (fun k => 1 ≤ k),
          if k ≤ x4 ∧ x4 ≤ 2 * a - 1 - k then (a + b - x4) / 2 else 0 := by
      intro x4 hx4
      simp only [mem_filter, mem_range] at hx4
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      congr 1
      have hf : ((range a).filter (fun k => 1 ≤ k)).filter (fun k => k ≤ x4 ∧ x4 ≤ 2 * a - 1 - k) =
          (range (min x4 (2 * a - 1 - x4))).image (fun u => u + 1) := by
        ext k; simp only [mem_filter, mem_range, mem_image]
        constructor
        · rintro ⟨⟨_, _⟩, _, _⟩; exact ⟨k - 1, by omega, by omega⟩
        · rintro ⟨u, hu, rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
      rw [hf, card_image_of_injective _ (fun u v h => by omega), card_range]
    rw [Finset.sum_congr rfl hmin, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [mem_filter, mem_range] at hk
    rw [← Finset.sum_filter]
    have hfilt : ((range (2 * a - 1)).filter (fun x4 => 1 ≤ x4)).filter (fun x4 => k ≤ x4 ∧ x4 ≤ 2 * a - 1 - k) =
        (range (2 * (a - k))).image (fun i => k + i) := by
      ext x4; simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨⟨_, _⟩, _, _⟩; exact ⟨x4 - k, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    rw [hfilt, Finset.sum_image (fun i _ j _ h => by omega), sum_even_pairs]
    apply Finset.sum_congr rfl
    intro p hp
    rw [mem_range] at hp
    omega
  rw [hcInt, hcW1, hcW2, hcW3]

noncomputable def GF1 : PowerSeries ℤ := PowerSeries.mk fun n => ((P1 n).ncard : ℤ)

noncomputable def GF1_expr : PowerSeries ℤ :=
  2 * (Xz ^ 7 * G0 3 * G0 3 * Gk 3 * G0 1) +
  Xz ^ 7 * Gk 3 * G0 3 * G0 3 * G0 1 +
  Xz ^ 7 * G0 3 * G0 3 * G0 3 * Gk 1 +
  3 * (Xz ^ 7 * G0 3 * G0 3 * G0 3 * G0 1) +
  2 * (Xz ^ 4 * G0 3 * G0 1) +
  Xz ^ 4 * G0 4 * G0 3 * G0 1 +
  Xz ^ 4 * G0 6 * G0 2 * G0 1 +
  Xz ^ 8 * G0 6 * G0 2 * G0 1 +
  Xz ^ 7 * G0 6 * G0 3 * G0 1 +
  Xz ^ 7 * G0 4 * Gk 3 * G0 1 +
  Xz ^ 4 * Gk 3 * G0 1

lemma P1_ncard (n : ℕ) : ((P1 n).ncard : ℤ) = coeff n GF1_expr := by
  let Big : Finset ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
    (((range (n + 1)) ×ˢ (range (n + 1))).filter (fun p => 0 < p.1 ∧ p.1 < p.2 ∧ 2 * p.1 + p.2 = n)).biUnion
      (fun p => mkMap (Fiber1 p.1 p.2) (fun t => (p, t)) (fun a b h => by simpa using h))
  have hP1 : P1 n = (fun q : (ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
      ![q.1.1, q.1.1, q.1.2, q.2.1, q.2.2.1, q.2.2.2]) '' (Big : Set _) := by
    ext x
    simp only [mem_P1_iff, Big, Fiber1, Set.mem_image, Finset.mem_coe, Finset.mem_biUnion,
      mem_filter, mem_product, mem_range, mem_mkMap, Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, ha, hab, hn, hx0, hx1, hx2, he⟩
      refine ⟨((a, b), (x 3, x 4, x 5)), ⟨(a, b), ⟨⟨by dsimp; omega, by dsimp; omega⟩, ha, hab, hn⟩,
        (x 3, x 4, x 5), ⟨⟨by dsimp only; have := he.1; omega, by dsimp only; have := he.2.2.1; omega, by dsimp only; have := he.2.2.1; omega⟩, he⟩, rfl⟩, ?_⟩
      funext i; fin_cases i <;> simp [hx0, hx1, hx2]
    · rintro ⟨⟨⟨a, b⟩, ⟨x3, x4, x5⟩⟩, ⟨⟨a', b'⟩, ⟨_, ha, hab, hn⟩, ⟨y3, y4, y5⟩, ⟨_, he⟩, heq⟩, rfl⟩
      cases heq
      exact ⟨a, b, ha, hab, hn, rfl, rfl, rfl, he⟩
  have hinj : Function.Injective (fun q : (ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
      (![q.1.1, q.1.1, q.1.2, q.2.1, q.2.2.1, q.2.2.2] : Six)) := by
    rintro ⟨⟨a1, b1⟩, ⟨x3, x4, x5⟩⟩ ⟨⟨a2, b2⟩, ⟨y3, y4, y5⟩⟩ h
    have e0 := congrFun h 0; have e2 := congrFun h 2; have e3 := congrFun h 3; have e4 := congrFun h 4; have e5 := congrFun h 5
    simp at e0 e2 e3 e4 e5; simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
  have hcard : ((P1 n).ncard : ℤ) =
      ∑ p ∈ ((range (n + 1)) ×ˢ (range (n + 1))).filter (fun p => 0 < p.1 ∧ p.1 < p.2 ∧ 2 * p.1 + p.2 = n),
        ((Fiber1 p.1 p.2).card : ℤ) := by
    rw [hP1, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
    dsimp only [Big]; rw [Finset.card_biUnion]
    · simp only [card_mkMap, Nat.cast_sum]
    · intro x _ y _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; rintro z h1 h2
      simp only [mem_mkMap] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2; exact hne (congrArg Prod.fst h2).symm
  let AB := ((range (n + 1)) ×ˢ (range (n + 1))).filter (fun p => 0 < p.1 ∧ p.1 < p.2 ∧ 2 * p.1 + p.2 = n)
  have hsplit : ((P1 n).ncard : ℤ) =
      (∑ ab ∈ AB, ∑ k ∈ (range ab.1).filter (fun k => 1 ≤ k),
        ∑ p ∈ range (ab.1 - k), ((2 * (ab.1 - 1 - k - p) + 1 + k + (ab.2 - ab.1) : ℕ) : ℤ)) +
      (∑ ab ∈ AB, ((min ab.1 (ab.2 - ab.1) : ℕ) : ℤ)) +
      2 * (∑ ab ∈ AB, (1 : ℤ)) +
      (∑ ab ∈ AB, ((ab.2 / 2 : ℕ) : ℤ)) +
      (∑ ab ∈ AB, ∑ x4 ∈ (range (min ab.2 (2 * ab.1 - 2) + 1)).filter (fun x4 => ab.1 ≤ x4), ((2 * ab.1 - 1 - x4 : ℕ) : ℤ)) := by
    rw [hcard]
    have hcongr : ∀ ab ∈ AB, ((Fiber1 ab.1 ab.2).card : ℤ) =
        (∑ k ∈ (range ab.1).filter (fun k => 1 ≤ k),
          ∑ p ∈ range (ab.1 - k), ((2 * (ab.1 - 1 - k - p) + 1 + k + (ab.2 - ab.1) : ℕ) : ℤ)) +
        ((min ab.1 (ab.2 - ab.1) : ℕ) : ℤ) + 2 * 1 + ((ab.2 / 2 : ℕ) : ℤ) +
        (∑ x4 ∈ (range (min ab.2 (2 * ab.1 - 2) + 1)).filter (fun x4 => ab.1 ≤ x4), ((2 * ab.1 - 1 - x4 : ℕ) : ℤ)) := by
      intro ab hab; simp only [AB, mem_filter, mem_product, mem_range] at hab
      rw [Fiber1_card hab.2.1 hab.2.2.1]; simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_one]; ring
    rw [Finset.sum_congr rfl hcongr]
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  -- Evaluate each of the 5 sums!
  have hS_const : (∑ ab ∈ AB, (1 : ℤ)) = coeff n (Xz ^ 4 * G0 3 * G0 1) := by
    simp only [G0, G1, G2, Gk, Gk2, Gfl2]
    rw [coeff_S2 (by decide : 0 < 3) (by decide : 0 < 1)]
    have hR : (∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1), if 3 * u + 1 * v + 4 = n then (1 : ℤ) * 1 else 0) =
        ∑ q ∈ (range (n + 1) ×ˢ range (n + 1)).filter (fun q => 3 * q.1 + q.2 + 4 = n), (1 : ℤ) := by
      rw [Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _; split_ifs <;> first | (exfalso; omega) | ring
    rw [hR]
    refine Finset.sum_nbij' (fun ab => (ab.1 - 1, ab.2 - ab.1 - 1)) (fun q => (q.1 + 1, q.1 + q.2 + 2)) ?_ ?_ ?_ ?_ ?_
    · intro ⟨a, b⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
    · intro ⟨u, v⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
    · intro ⟨a, b⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h; ext <;> dsimp <;> omega
    · intro ⟨u, v⟩ h; simp only [mem_filter, mem_product, mem_range] at h; ext <;> dsimp <;> omega
    · intro _ _; rfl
  have hS_min : (∑ ab ∈ AB, ((min ab.1 (ab.2 - ab.1) : ℕ) : ℤ)) = coeff n (Xz ^ 4 * G0 4 * G0 3 * G0 1) := by
    simp only [G0, G1, G2, Gk, Gk2, Gfl2]
    rw [coeff_S3 (by decide : 0 < 4) (by decide : 0 < 3) (by decide : 0 < 1)]
    have hL : (∑ ab ∈ AB, ((min ab.1 (ab.2 - ab.1) : ℕ) : ℤ)) =
        ∑ x ∈ (AB ×ˢ range (n + 1)).filter (fun x => 1 ≤ x.2 ∧ x.2 ≤ x.1.1 ∧ x.2 ≤ x.1.2 - x.1.1), (1 : ℤ) := by
      conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl; intro ab hab
      simp only [AB, mem_filter, mem_product, mem_range] at hab
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hf : (range (n + 1)).filter (fun k => 1 ≤ k ∧ k ≤ ab.1 ∧ k ≤ ab.2 - ab.1) =
          (range (min ab.1 (ab.2 - ab.1))).image (fun u => u + 1) := by
        ext k; simp only [mem_filter, mem_range, mem_image]
        constructor
        · rintro ⟨_, _, _, _⟩; exact ⟨k - 1, by omega, by omega⟩
        · rintro ⟨u, hu, rfl⟩; exact ⟨by omega, by omega, by omega, by omega⟩
      rw [hf, card_image_of_injective _ (fun u v h => by omega), card_range]
    have hR : (∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1), ∑ w ∈ range (n + 1),
        if 4 * u + 3 * v + 1 * w + 4 = n then (1 : ℤ) * 1 * 1 else 0) =
        ∑ q ∈ (range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)).filter (fun q => 4 * q.1 + 3 * q.2.1 + q.2.2 + 4 = n), (1 : ℤ) := by
      simp only [Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro w _
      split_ifs <;> first | (exfalso; omega) | ring
    rw [hL, hR]
    refine Finset.sum_nbij' (fun x => (x.2 - 1, x.1.1 - x.2, x.1.2 - x.1.1 - x.2))
      (fun q => ((q.1 + q.2.1 + 1, 2 * q.1 + q.2.1 + q.2.2 + 2), q.1 + 1)) ?_ ?_ ?_ ?_ ?_
    · intro ⟨⟨a, b⟩, k⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
    · intro ⟨u, v, w⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
    · intro ⟨⟨a, b⟩, k⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h
      simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
    · intro ⟨u, v, w⟩ h; simp only [mem_filter, mem_product, mem_range] at h
      simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
    · intro _ _; rfl
  have hS_W2 : (∑ ab ∈ AB, ((ab.2 / 2 : ℕ) : ℤ)) =
      coeff n (Xz ^ 4 * G0 6 * G0 2 * G0 1 + Xz ^ 8 * G0 6 * G0 2 * G0 1 + Xz ^ 7 * G0 6 * G0 3 * G0 1) := by
    have hL : (∑ ab ∈ AB, ((ab.2 / 2 : ℕ) : ℤ)) =
        (∑ x ∈ (AB ×ˢ range (n + 1)).filter (fun x => 1 ≤ x.2 ∧ 2 * x.2 ≤ x.1.2 ∧ x.1.1 < 2 * x.2 ∧ x.1.1 % 2 = 1), (1 : ℤ)) +
        (∑ x ∈ (AB ×ˢ range (n + 1)).filter (fun x => 1 ≤ x.2 ∧ 2 * x.2 ≤ x.1.2 ∧ x.1.1 < 2 * x.2 ∧ x.1.1 % 2 = 0), (1 : ℤ)) +
        (∑ x ∈ (AB ×ˢ range (n + 1)).filter (fun x => 1 ≤ x.2 ∧ 2 * x.2 ≤ x.1.2 ∧ 2 * x.2 ≤ x.1.1), (1 : ℤ)) := by
      have htot : (∑ ab ∈ AB, ((ab.2 / 2 : ℕ) : ℤ)) =
          ∑ x ∈ (AB ×ˢ range (n + 1)).filter (fun x => 1 ≤ x.2 ∧ 2 * x.2 ≤ x.1.2), (1 : ℤ) := by
        conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
        apply Finset.sum_congr rfl; intro ab hab
        simp only [AB, mem_filter, mem_product, mem_range] at hab
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hf : (range (n + 1)).filter (fun k => 1 ≤ k ∧ 2 * k ≤ ab.2) =
            (range (ab.2 / 2)).image (fun u => u + 1) := by
          ext k; simp only [mem_filter, mem_range, mem_image]
          constructor
          · rintro ⟨_, _, _⟩; exact ⟨k - 1, by omega, by omega⟩
          · rintro ⟨u, hu, rfl⟩; exact ⟨by omega, by omega, by omega⟩
        rw [hf, card_image_of_injective _ (fun u v h => by omega), card_range]
      rw [htot]
      let T1 := (AB ×ˢ range (n + 1)).filter (fun x => 1 ≤ x.2 ∧ 2 * x.2 ≤ x.1.2 ∧ x.1.1 < 2 * x.2 ∧ x.1.1 % 2 = 1)
      let T2 := (AB ×ˢ range (n + 1)).filter (fun x => 1 ≤ x.2 ∧ 2 * x.2 ≤ x.1.2 ∧ x.1.1 < 2 * x.2 ∧ x.1.1 % 2 = 0)
      let T3 := (AB ×ˢ range (n + 1)).filter (fun x => 1 ≤ x.2 ∧ 2 * x.2 ≤ x.1.2 ∧ 2 * x.2 ≤ x.1.1)
      have hu : (AB ×ˢ range (n + 1)).filter (fun x => 1 ≤ x.2 ∧ 2 * x.2 ≤ x.1.2) = T1 ∪ T2 ∪ T3 := by
        ext x; simp only [T1, T2, T3, mem_union, mem_filter]; constructor
        · intro ⟨hx, h1, h2⟩
          by_cases hlt : x.1.1 < 2 * x.2
          · by_cases hp : x.1.1 % 2 = 1
            · left; left; exact ⟨hx, h1, h2, hlt, hp⟩
            · left; right; exact ⟨hx, h1, h2, hlt, by omega⟩
          · right; exact ⟨hx, h1, h2, by omega⟩
        · rintro ((⟨hx, h1, h2, _, _⟩ | ⟨hx, h1, h2, _, _⟩) | ⟨hx, h1, h2, _⟩) <;> exact ⟨hx, h1, h2⟩
      have hd12 : Disjoint T1 T2 := by rw [Finset.disjoint_left]; intro x h1 h2; simp only [T1, T2, mem_filter] at h1 h2; omega
      have hd123 : Disjoint (T1 ∪ T2) T3 := by rw [Finset.disjoint_left]; intro x h1 h2; simp only [T1, T2, T3, mem_union, mem_filter] at h1 h2; rcases h1 with h1 | h1 <;> omega
      rw [hu, Finset.sum_union hd123, Finset.sum_union hd12]
    rw [hL, map_add, map_add]
    congr 1; congr 1
    · simp only [G0, G1, G2, Gk, Gk2, Gfl2]
      rw [coeff_S3 (by decide : 0 < 6) (by decide : 0 < 2) (by decide : 0 < 1)]
      have hR : (∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1), ∑ w ∈ range (n + 1),
          if 6 * u + 2 * v + 1 * w + 4 = n then (1 : ℤ) * 1 * 1 else 0) =
          ∑ q ∈ (range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)).filter (fun q => 6 * q.1 + 2 * q.2.1 + q.2.2 + 4 = n), (1 : ℤ) := by
        simp only [Finset.sum_filter, Finset.sum_product]
        apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro w _
        split_ifs <;> first | (exfalso; omega) | ring
      rw [hR]
      refine Finset.sum_nbij' (fun x => ((x.1.1 - 1) / 2, (2 * x.2 - 1 - x.1.1) / 2, x.1.2 - 2 * x.2))
        (fun q => ((2 * q.1 + 1, 2 * q.1 + 2 * q.2.1 + q.2.2 + 2), q.1 + q.2.1 + 1)) ?_ ?_ ?_ ?_ ?_
      · intro ⟨⟨a, b⟩, k⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
      · intro ⟨p, q, w⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
      · intro ⟨⟨a, b⟩, k⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h
        simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
      · intro ⟨p, q, w⟩ h; simp only [mem_filter, mem_product, mem_range] at h
        simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
      · intro _ _; rfl
    · simp only [G0, G1, G2, Gk, Gk2, Gfl2]
      rw [coeff_S3 (by decide : 0 < 6) (by decide : 0 < 2) (by decide : 0 < 1)]
      have hR : (∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1), ∑ w ∈ range (n + 1),
          if 6 * u + 2 * v + 1 * w + 8 = n then (1 : ℤ) * 1 * 1 else 0) =
          ∑ q ∈ (range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)).filter (fun q => 6 * q.1 + 2 * q.2.1 + q.2.2 + 8 = n), (1 : ℤ) := by
        simp only [Finset.sum_filter, Finset.sum_product]
        apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro w _
        split_ifs <;> first | (exfalso; omega) | ring
      rw [hR]
      refine Finset.sum_nbij' (fun x => ((x.1.1 - 2) / 2, (2 * x.2 - 2 - x.1.1) / 2, x.1.2 - 2 * x.2))
        (fun q => ((2 * q.1 + 2, 2 * q.1 + 2 * q.2.1 + q.2.2 + 4), q.1 + q.2.1 + 2)) ?_ ?_ ?_ ?_ ?_
      · intro ⟨⟨a, b⟩, k⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
      · intro ⟨p, q, w⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
      · intro ⟨⟨a, b⟩, k⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h
        simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
      · intro ⟨p, q, w⟩ h; simp only [mem_filter, mem_product, mem_range] at h
        simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
      · intro _ _; rfl
    · simp only [G0, G1, G2, Gk, Gk2, Gfl2]
      rw [coeff_S3 (by decide : 0 < 6) (by decide : 0 < 3) (by decide : 0 < 1)]
      have hR : (∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1), ∑ w ∈ range (n + 1),
          if 6 * u + 3 * v + 1 * w + 7 = n then (1 : ℤ) * 1 * 1 else 0) =
          ∑ q ∈ (range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)).filter (fun q => 6 * q.1 + 3 * q.2.1 + q.2.2 + 7 = n), (1 : ℤ) := by
        simp only [Finset.sum_filter, Finset.sum_product]
        apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro w _
        split_ifs <;> first | (exfalso; omega) | ring
      rw [hR]
      refine Finset.sum_nbij' (fun x => (x.2 - 1, x.1.1 - 2 * x.2, x.1.2 - x.1.1 - 1))
        (fun q => ((2 * q.1 + q.2.1 + 2, 2 * q.1 + q.2.1 + q.2.2 + 3), q.1 + 1)) ?_ ?_ ?_ ?_ ?_
      · intro ⟨⟨a, b⟩, k⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
      · intro ⟨p, u, v⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
      · intro ⟨⟨a, b⟩, k⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h
        simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
      · intro ⟨p, u, v⟩ h; simp only [mem_filter, mem_product, mem_range] at h
        simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
      · intro _ _; rfl
  have hS_W3 : (∑ ab ∈ AB, ∑ x4 ∈ (range (min ab.2 (2 * ab.1 - 2) + 1)).filter (fun x4 => ab.1 ≤ x4), ((2 * ab.1 - 1 - x4 : ℕ) : ℤ)) =
      coeff n (Xz ^ 7 * G0 4 * Gk 3 * G0 1 + Xz ^ 4 * Gk 3 * G0 1) := by
    have hL : (∑ ab ∈ AB, ∑ x4 ∈ (range (min ab.2 (2 * ab.1 - 2) + 1)).filter (fun x4 => ab.1 ≤ x4), ((2 * ab.1 - 1 - x4 : ℕ) : ℤ)) =
        (∑ x ∈ (AB ×ˢ range (n + 1)).filter (fun x => x.1.1 < x.2 ∧ x.2 ≤ x.1.2 ∧ x.2 + 2 ≤ 2 * x.1.1), ((2 * x.1.1 - 1 - x.2 : ℕ) : ℤ)) +
        (∑ x ∈ (AB ×ˢ range (n + 1)).filter (fun x => x.2 = x.1.1 ∧ x.2 ≤ x.1.2 ∧ x.2 + 2 ≤ 2 * x.1.1), ((2 * x.1.1 - 1 - x.2 : ℕ) : ℤ)) := by
      have htot : (∑ ab ∈ AB, ∑ x4 ∈ (range (min ab.2 (2 * ab.1 - 2) + 1)).filter (fun x4 => ab.1 ≤ x4), ((2 * ab.1 - 1 - x4 : ℕ) : ℤ)) =
          ∑ x ∈ (AB ×ˢ range (n + 1)).filter (fun x => x.1.1 ≤ x.2 ∧ x.2 ≤ x.1.2 ∧ x.2 + 2 ≤ 2 * x.1.1), ((2 * x.1.1 - 1 - x.2 : ℕ) : ℤ) := by
        conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
        apply Finset.sum_congr rfl; intro ab hab
        simp only [AB, mem_filter, mem_product, mem_range] at hab
        rw [← Finset.sum_filter]
        congr 1; ext x4; simp only [mem_filter, mem_range]; omega
      rw [htot]
      let T1 := (AB ×ˢ range (n + 1)).filter (fun x => x.1.1 < x.2 ∧ x.2 ≤ x.1.2 ∧ x.2 + 2 ≤ 2 * x.1.1)
      let T2 := (AB ×ˢ range (n + 1)).filter (fun x => x.2 = x.1.1 ∧ x.2 ≤ x.1.2 ∧ x.2 + 2 ≤ 2 * x.1.1)
      have hu : (AB ×ˢ range (n + 1)).filter (fun x => x.1.1 ≤ x.2 ∧ x.2 ≤ x.1.2 ∧ x.2 + 2 ≤ 2 * x.1.1) = T1 ∪ T2 := by
        ext x; simp only [T1, T2, mem_union, mem_filter]; constructor
        · intro ⟨hx, h1, h2, h3⟩
          by_cases heq : x.2 = x.1.1
          · right; exact ⟨hx, heq, h2, h3⟩
          · left; exact ⟨hx, by omega, h2, h3⟩
        · rintro (⟨hx, h1, h2, h3⟩ | ⟨hx, h1, h2, h3⟩) <;> exact ⟨hx, by omega, h2, h3⟩
      have hd : Disjoint T1 T2 := by rw [Finset.disjoint_left]; intro x h1 h2; simp only [T1, T2, mem_filter] at h1 h2; omega
      rw [hu, Finset.sum_union hd]
    rw [hL, map_add]
    congr 1
    · simp only [G0, G1, G2, Gk, Gk2, Gfl2]
      rw [coeff_S3 (by decide : 0 < 4) (by decide : 0 < 3) (by decide : 0 < 1)]
      have hR : (∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1), ∑ w ∈ range (n + 1),
          if 4 * u + 3 * v + 1 * w + 7 = n then (1 : ℤ) * (v : ℤ) * 1 else 0) =
          ∑ q ∈ (range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)).filter (fun q => 4 * q.1 + 3 * q.2.1 + q.2.2 + 7 = n ∧ 1 ≤ q.2.1), (q.2.1 : ℤ) := by
        simp only [Finset.sum_filter, Finset.sum_product]
        apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro w _
        split_ifs <;> first | (exfalso; omega) | (rw [show v = 0 by omega]; simp) | ring
      rw [hR]
      refine Finset.sum_nbij' (fun x => (x.2 - x.1.1 - 1, 2 * x.1.1 - 1 - x.2, x.1.2 - x.2))
        (fun q => ((q.1 + q.2.1 + 2, 2 * q.1 + q.2.1 + q.2.2 + 3), 2 * q.1 + q.2.1 + 3)) ?_ ?_ ?_ ?_ ?_
      · intro ⟨⟨a, b⟩, x4⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
      · intro ⟨u, v, w⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
      · intro ⟨⟨a, b⟩, x4⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h
        simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
      · intro ⟨u, v, w⟩ h; simp only [mem_filter, mem_product, mem_range] at h
        simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
      · intro _ _; rfl
    · simp only [G0, G1, G2, Gk, Gk2, Gfl2]
      rw [coeff_S2 (by decide : 0 < 3) (by decide : 0 < 1)]
      have hR : (∑ v ∈ range (n + 1), ∑ w ∈ range (n + 1),
          if 3 * v + 1 * w + 4 = n then (v : ℤ) * 1 else 0) =
          ∑ q ∈ (range (n + 1) ×ˢ range (n + 1)).filter (fun q => 3 * q.1 + q.2 + 4 = n ∧ 1 ≤ q.1), (q.1 : ℤ) := by
        rw [Finset.sum_filter, Finset.sum_product]
        apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro w _
        split_ifs <;> first | (exfalso; omega) | (rw [show v = 0 by omega]; simp) | ring
      rw [hR]
      refine Finset.sum_nbij' (fun x => (x.1.1 - 1, x.1.2 - x.1.1 - 1))
        (fun q => ((q.1 + 1, q.1 + q.2 + 2), q.1 + 1)) ?_ ?_ ?_ ?_ ?_
      · intro ⟨⟨a, b⟩, x4⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
      · intro ⟨v, w⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h ⊢
        exact ⟨⟨⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩, by omega⟩, trivial, by omega, by omega⟩
      · intro ⟨⟨a, b⟩, x4⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h
        simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
      · intro ⟨v, w⟩ h; simp only [mem_filter, mem_product, mem_range] at h
        simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
      · intro ⟨⟨a, b⟩, x4⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h
        have : 2 * a - 1 - x4 = a - 1 := by omega
        dsimp; rw [this]
  have hS_Int : (∑ ab ∈ AB, ∑ k ∈ (range ab.1).filter (fun k => 1 ≤ k),
      ∑ p ∈ range (ab.1 - k), ((2 * (ab.1 - 1 - k - p) + 1 + k + (ab.2 - ab.1) : ℕ) : ℤ)) =
      coeff n (2 * (Xz ^ 7 * G0 3 * G0 3 * Gk 3 * G0 1) + Xz ^ 7 * Gk 3 * G0 3 * G0 3 * G0 1 +
        Xz ^ 7 * G0 3 * G0 3 * G0 3 * Gk 1 + 3 * (Xz ^ 7 * G0 3 * G0 3 * G0 3 * G0 1)) := by
    have hL : (∑ ab ∈ AB, ∑ k ∈ (range ab.1).filter (fun k => 1 ≤ k),
        ∑ p ∈ range (ab.1 - k), ((2 * (ab.1 - 1 - k - p) + 1 + k + (ab.2 - ab.1) : ℕ) : ℤ)) =
        ∑ x ∈ (AB ×ˢ range (n + 1) ×ˢ range (n + 1)).filter (fun x => 1 ≤ x.2.1 ∧ x.2.1 + x.2.2 < x.1.1),
          ((2 * (x.1.1 - 1 - x.2.1 - x.2.2) + 1 + x.2.1 + (x.1.2 - x.1.1) : ℕ) : ℤ) := by
      conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl; intro ab hab
      simp only [AB, mem_filter, mem_product, mem_range] at hab
      rw [Finset.sum_product]
      have h1 : ∀ k ∈ (range ab.1).filter (fun k => 1 ≤ k),
          (∑ p ∈ range (ab.1 - k), ((2 * (ab.1 - 1 - k - p) + 1 + k + (ab.2 - ab.1) : ℕ) : ℤ)) =
          ∑ p ∈ range (n + 1), if 1 ≤ k ∧ k + p < ab.1 then ((2 * (ab.1 - 1 - k - p) + 1 + k + (ab.2 - ab.1) : ℕ) : ℤ) else 0 := by
        intro k hk; simp only [mem_filter, mem_range] at hk
        rw [← Finset.sum_filter]; congr 1; ext p; simp only [mem_filter, mem_range]; omega
      rw [Finset.sum_congr rfl h1]
      have hsub : (range ab.1).filter (fun k => 1 ≤ k) ⊆ range (n + 1) := by
        intro k hk; simp only [mem_filter, mem_range] at hk ⊢; omega
      rw [Finset.sum_subset hsub]
      · intro k hk hnk; simp only [mem_filter, mem_range] at hk hnk
        apply Finset.sum_eq_zero; intro p _; rw [if_neg]; omega
    have hR : coeff n (2 * (Xz ^ 7 * G0 3 * G0 3 * Gk 3 * G0 1) + Xz ^ 7 * Gk 3 * G0 3 * G0 3 * G0 1 +
          Xz ^ 7 * G0 3 * G0 3 * G0 3 * Gk 1 + 3 * (Xz ^ 7 * G0 3 * G0 3 * G0 3 * G0 1)) =
        ∑ q ∈ (range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)).filter
          (fun q => 3 * q.1 + 3 * q.2.1 + 3 * q.2.2.1 + q.2.2.2 + 7 = n),
          (2 * (q.2.2.1 : ℤ) + (q.1 : ℤ) + (q.2.2.2 : ℤ) + 3) := by
      simp only [map_add]; repeat rw [coeff_ofNat_mul]
      simp only [G0, Gk,
        coeff_S4 (by decide : 0 < 3) (by decide : 0 < 3) (by decide : 0 < 3) (by decide : 0 < 1)]
      simp only [Finset.sum_filter, Finset.sum_product]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k' _
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro q _
      apply Finset.sum_congr rfl; intro d' _
      split_ifs <;> first | (exfalso; omega) | ring
    rw [hL, hR]
    refine Finset.sum_nbij' (fun x => (x.2.1 - 1, x.2.2, x.1.1 - 1 - x.2.1 - x.2.2, x.1.2 - x.1.1 - 1))
      (fun q => ((q.1 + q.2.1 + q.2.2.1 + 2, q.1 + q.2.1 + q.2.2.1 + q.2.2.2 + 3), q.1 + 1, q.2.1)) ?_ ?_ ?_ ?_ ?_
    · intro ⟨⟨a, b⟩, k, p⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
    · intro ⟨k', p, q, d'⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
    · intro ⟨⟨a, b⟩, k, p⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h
      simp only [Prod.mk.injEq]; exact ⟨⟨by omega, by omega⟩, by omega, trivial⟩
    · intro ⟨k', p, q, d'⟩ h; simp only [mem_filter, mem_product, mem_range] at h
      simp only [Prod.mk.injEq]; exact ⟨by omega, trivial, by omega, by omega⟩
    · intro ⟨⟨a, b⟩, k, p⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h
      dsimp; omega
  rw [hsplit, hS_Int, hS_min, hS_const, hS_W2, hS_W3]
  simp only [GF1_expr, map_add]; repeat rw [coeff_ofNat_mul]
  ring

lemma GF1_eq : GF1 = GF1_expr := by ext n; simp only [GF1, coeff_mk]; exact P1_ncard n

set_option maxHeartbeats 800000 in
lemma GF1_mul_Q : GF1 * Qpoly =
    4 * Xz ^ 4 + 12 * Xz ^ 5 + 17 * Xz ^ 6 + 19 * Xz ^ 7 + 20 * Xz ^ 8 + 19 * Xz ^ 9 +
    23 * Xz ^ 10 + 31 * Xz ^ 11 + 33 * Xz ^ 12 + 37 * Xz ^ 13 + 44 * Xz ^ 14 + 44 * Xz ^ 15 +
    47 * Xz ^ 16 + 51 * Xz ^ 17 + 44 * Xz ^ 18 + 39 * Xz ^ 19 + 37 * Xz ^ 20 + 29 * Xz ^ 21 +
    21 * Xz ^ 22 + 12 * Xz ^ 23 + Xz ^ 24 - 4 * Xz ^ 25 - 3 * Xz ^ 26 - Xz ^ 27 := by
  rw [GF1_eq]; unfold GF1_expr
  have h1 := hG0 (by decide : 0 < 1); simp only [pow_one] at h1
  have h2 := hG0 (by decide : 0 < 2)
  have h3 := hG0 (by decide : 0 < 3)
  have h4 := hG0 (by decide : 0 < 4)
  have h6 := hG0 (by decide : 0 < 6)
  have hk1 := hGk (by decide : 0 < 1); simp only [pow_one] at hk1
  have hk3 := hGk (by decide : 0 < 3)
  have t1 : Xz ^ 7 * G0 3 * G0 3 * Gk 3 * G0 1 * Qpoly =
      Xz ^ 10 * ((1 + Xz) ^ 4 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (G0 3 * (1 - Xz ^ 3)) * (G0 3 * (1 - Xz ^ 3)) * (Gk 3 * (1 - Xz ^ 3) ^ 2) * (G0 1 * (1 - Xz)) *
            (Xz ^ 7 * ((1 + Xz) ^ 4 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz ^ 3 + Xz ^ 6))) := by unfold Qpoly; ring
      _ = _ := by rw [h3, hk3, h1]; ring
  have t2 : Xz ^ 7 * Gk 3 * G0 3 * G0 3 * G0 1 * Qpoly =
      Xz ^ 10 * ((1 + Xz) ^ 4 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = Xz ^ 7 * G0 3 * G0 3 * Gk 3 * G0 1 * Qpoly := by ring
      _ = _ := t1
  have t3 : Xz ^ 7 * G0 3 * G0 3 * G0 3 * Gk 1 * Qpoly =
      Xz ^ 8 * ((1 + Xz) ^ 4 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (G0 3 * (1 - Xz ^ 3)) * (G0 3 * (1 - Xz ^ 3)) * (G0 3 * (1 - Xz ^ 3)) * (Gk 1 * (1 - Xz) ^ 2) *
            (Xz ^ 7 * ((1 + Xz) ^ 4 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) * (1 + Xz ^ 3 + Xz ^ 6))) := by unfold Qpoly; ring
      _ = _ := by rw [h3, hk1]; ring
  have t4 : Xz ^ 7 * G0 3 * G0 3 * G0 3 * G0 1 * Qpoly =
      Xz ^ 7 * ((1 - Xz) * (1 + Xz) ^ 4 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (G0 3 * (1 - Xz ^ 3)) * (G0 3 * (1 - Xz ^ 3)) * (G0 3 * (1 - Xz ^ 3)) * (G0 1 * (1 - Xz)) *
            (Xz ^ 7 * ((1 - Xz) * (1 + Xz) ^ 4 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) * (1 + Xz ^ 3 + Xz ^ 6))) := by unfold Qpoly; ring
      _ = _ := by rw [h3, h1]; ring
  have t5 : Xz ^ 4 * G0 3 * G0 1 * Qpoly =
      Xz ^ 4 * ((1 - Xz) ^ 3 * (1 + Xz) ^ 4 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (G0 3 * (1 - Xz ^ 3)) * (G0 1 * (1 - Xz)) *
            (Xz ^ 4 * ((1 - Xz) ^ 3 * (1 + Xz) ^ 4 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6))) := by unfold Qpoly; ring
      _ = _ := by rw [h3, h1]; ring
  have t6 : Xz ^ 4 * G0 4 * G0 3 * G0 1 * Qpoly =
      Xz ^ 4 * ((1 - Xz) ^ 2 * (1 + Xz) ^ 3 * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (G0 4 * (1 - Xz ^ 4)) * (G0 3 * (1 - Xz ^ 3)) * (G0 1 * (1 - Xz)) *
            (Xz ^ 4 * ((1 - Xz) ^ 2 * (1 + Xz) ^ 3 * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6))) := by unfold Qpoly; ring
      _ = _ := by rw [h4, h3, h1]; ring
  have t7 : Xz ^ 4 * G0 6 * G0 2 * G0 1 * Qpoly =
      Xz ^ 4 * ((1 - Xz) ^ 2 * (1 + Xz) ^ 2 * (1 + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (G0 6 * (1 - Xz ^ 6)) * (G0 2 * (1 - Xz ^ 2)) * (G0 1 * (1 - Xz)) *
            (Xz ^ 4 * ((1 - Xz) ^ 2 * (1 + Xz) ^ 2 * (1 + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6))) := by unfold Qpoly; ring
      _ = _ := by rw [h6, h2, h1]; ring
  have t8 : Xz ^ 8 * G0 6 * G0 2 * G0 1 * Qpoly =
      Xz ^ 8 * ((1 - Xz) ^ 2 * (1 + Xz) ^ 2 * (1 + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = Xz ^ 4 * (Xz ^ 4 * G0 6 * G0 2 * G0 1 * Qpoly) := by ring
      _ = _ := by rw [t7]; ring
  have t9 : Xz ^ 7 * G0 6 * G0 3 * G0 1 * Qpoly =
      Xz ^ 7 * ((1 - Xz) ^ 2 * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 2 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (G0 6 * (1 - Xz ^ 6)) * (G0 3 * (1 - Xz ^ 3)) * (G0 1 * (1 - Xz)) *
            (Xz ^ 7 * ((1 - Xz) ^ 2 * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 2 * (1 + Xz ^ 3 + Xz ^ 6))) := by unfold Qpoly; ring
      _ = _ := by rw [h6, h3, h1]; ring
  have t10 : Xz ^ 7 * G0 4 * Gk 3 * G0 1 * Qpoly =
      Xz ^ 10 * ((1 - Xz) * (1 + Xz) ^ 3 * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 2 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (G0 4 * (1 - Xz ^ 4)) * (Gk 3 * (1 - Xz ^ 3) ^ 2) * (G0 1 * (1 - Xz)) *
            (Xz ^ 7 * ((1 - Xz) * (1 + Xz) ^ 3 * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 2 * (1 + Xz ^ 3 + Xz ^ 6))) := by unfold Qpoly; ring
      _ = _ := by rw [h4, hk3, h1]; ring
  have t11 : Xz ^ 4 * Gk 3 * G0 1 * Qpoly =
      Xz ^ 7 * ((1 - Xz) ^ 2 * (1 + Xz) ^ 4 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 2 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (Gk 3 * (1 - Xz ^ 3) ^ 2) * (G0 1 * (1 - Xz)) *
            (Xz ^ 4 * ((1 - Xz) ^ 2 * (1 + Xz) ^ 4 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 2 * (1 + Xz ^ 3 + Xz ^ 6))) := by unfold Qpoly; ring
      _ = _ := by rw [hk3, h1]; ring
  calc _ = 2 * (Xz ^ 7 * G0 3 * G0 3 * Gk 3 * G0 1 * Qpoly) +
        (Xz ^ 7 * Gk 3 * G0 3 * G0 3 * G0 1 * Qpoly) +
        (Xz ^ 7 * G0 3 * G0 3 * G0 3 * Gk 1 * Qpoly) +
        3 * (Xz ^ 7 * G0 3 * G0 3 * G0 3 * G0 1 * Qpoly) +
        2 * (Xz ^ 4 * G0 3 * G0 1 * Qpoly) +
        (Xz ^ 4 * G0 4 * G0 3 * G0 1 * Qpoly) +
        (Xz ^ 4 * G0 6 * G0 2 * G0 1 * Qpoly) +
        (Xz ^ 8 * G0 6 * G0 2 * G0 1 * Qpoly) +
        (Xz ^ 7 * G0 6 * G0 3 * G0 1 * Qpoly) +
        (Xz ^ 7 * G0 4 * Gk 3 * G0 1 * Qpoly) +
        (Xz ^ 4 * Gk 3 * G0 1 * Qpoly) := by ring
    _ = _ := by rw [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11]; ring

/-! ### Section 9: Pattern P2 (`0 < a = x0 < b = x1 = x2`) -/

abbrev Elem2 (a b x3 x4 x5 : ℕ) : Prop :=
  x3 + x4 ≤ 2 * b ∧ x3 + x5 ≤ a + b ∧ x4 + x5 ≤ a + b ∧
  x3 ≤ x4 ∧ (x3 = x4 → a + b - (x3 + x5) ≤ x5) ∧
  (x3 + x4 = 2 * b → b ≤ x3 ∧ b ≤ x4) ∧
  (x3 = 0 → b ≤ 2 * b - (x3 + x4) ∧ b ≤ x4 ∧ a ≤ a + b - (x3 + x5) ∧ a ≤ x5) ∧
  (x4 = 0 → b ≤ 2 * b - (x3 + x4) ∧ b ≤ x3 ∧ a ≤ a + b - (x4 + x5) ∧ a ≤ x5) ∧
  (x3 + x5 = a + b → a ≤ x3 ∧ a ≤ x5) ∧
  (x5 = 0 → a ≤ a + b - (x3 + x5) ∧ a ≤ x3 ∧ a ≤ a + b - (x4 + x5) ∧ a ≤ x4) ∧
  (x4 + x5 = a + b → a ≤ x4 ∧ a ≤ x5)

set_option maxHeartbeats 1200000 in
lemma mem_P2_iff (n : ℕ) (x : Six) :
    x ∈ P2 n ↔ ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + 2 * b = n ∧ x 0 = a ∧ x 1 = b ∧ x 2 = b ∧
      Elem2 a b (x 3) (x 4) (x 5) := by
  constructor
  · rintro ⟨⟨hadm, hn, _⟩, hx0pos, hx01, hx12⟩
    have hw := adm_zero_walls hadm
    obtain ⟨h1, h2, h3, hlex⟩ := hadm
    set a := x 0; set b := x 1
    have hx2 : x 2 = b := hx12.symm
    refine ⟨a, b, hx0pos, by omega, by omega, rfl, rfl, hx2,
      by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_contra hlt
      apply hlex (Equiv.refl _) (mkP ![0, 1, 3, 2] ![0, 1, 3, 2])
      apply flat_lt_of_row1
      · simp only [row, mkP, Equiv.refl_apply, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3, M_00, M_01, M_02, M_03, M_mk_00, M_mk_01, M_mk_02, M_mk_03, hx2]; rfl
      · simp only [row, mkP, Equiv.refl_apply, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33, M_mk_00, M_mk_01, M_mk_02, M_mk_03, M_mk_10, M_mk_11, M_mk_12, M_mk_13, M_mk_20, M_mk_21, M_mk_22, M_mk_23, M_mk_30, M_mk_31, M_mk_32, M_mk_33]; by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
    · intro heq
      by_contra hlt
      apply hlex (Equiv.refl _) (mkP ![0, 1, 3, 2] ![0, 1, 3, 2])
      apply flat_lt_of_row2
      · simp only [row, mkP, Equiv.refl_apply, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3, M_00, M_01, M_02, M_03, M_mk_00, M_mk_01, M_mk_02, M_mk_03, hx2]; rfl
      · simp only [row, mkP, Equiv.refl_apply, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3, M_10, M_11, M_12, M_13, M_mk_10, M_mk_11, M_mk_12, M_mk_13, heq]
      · simp only [row, mkP, Equiv.refl_apply, Equiv.coe_fn_mk, vec4_0, vec4_1, vec4_2, vec4_3]; simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33, M_mk_00, M_mk_01, M_mk_02, M_mk_03, M_mk_10, M_mk_11, M_mk_12, M_mk_13, M_mk_20, M_mk_21, M_mk_22, M_mk_23, M_mk_30, M_mk_31, M_mk_32, M_mk_33]; by_contra h_neg; rw [list4_not_lt_iff] at h_neg; omega
    · intro hd1; have := hw.1 (by omega); omega
    · intro hx3; have := hw.2.1 hx3; omega
    · intro hx4; have := hw.2.2.1 hx4; omega
    · intro hd2; have := hw.2.2.2.1 (by omega); omega
    · intro hx5; have := hw.2.2.2.2.1 hx5; omega
    · intro hd3; have := hw.2.2.2.2.2 (by omega); omega
  · rintro ⟨a, b, ha, hab, hn, hx0, hx1, hx2, h1, h2, h3, h34, h34eq, wd1, wx3, wx4, wd2, wx5, wd3⟩
    refine ⟨⟨⟨by omega, by omega, by omega, ?_⟩, by omega, by simp [reg, hx1, hx2]⟩,
      by omega, by omega, by omega⟩
    rw [imp_iff_not_or] at h34eq wd1 wx3 wx4 wd2 wx5 wd3
    intro s t
    apply not_flat_lt_of_rows
    · (obtain ⟨v_hs0, hs0⟩ : ∃ v : Fin 4, s 0 = v := ⟨s 0, rfl⟩; fin_cases v_hs0)
      · simp only [row, M_00, M_01, M_02, M_03]; rw [hs0]; exact perm4_row_ge_explicit (M x 0) (M_00 x) (M_01 x) (M_02 x) (M_03 x) t (by omega)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)
      · simp only [row, M_00, M_01, M_02, M_03]; rw [hs0]; exact perm4_row_ge_explicit (M x 1) (M_10 x) (M_11 x) (M_12 x) (M_13 x) t (by omega)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)
      · simp only [row, M_00, M_01, M_02, M_03]; rw [hs0]; exact perm4_row_ge_explicit (M x 2) (M_20 x) (M_21 x) (M_22 x) (M_23 x) t (by omega)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)
      · simp only [row, M_00, M_01, M_02, M_03]; rw [hs0]; exact perm4_row_ge_explicit (M x 3) (M_30 x) (M_31 x) (M_32 x) (M_33 x) t (by omega)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega, by omega⟩) (fun _ => ⟨by omega, by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)

          (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩) (fun _ => ⟨by omega, by omega⟩)
    · intro e0
      have ⟨e00, e01, e02, e03⟩ := row0_eq_unpack e0
      rw [row, row, list4_lt_iff]
      simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33]
      simp only [M_eq_Mv] at e00 e01 e02 e03 ⊢
      have hs01 : (s 0).val ≠ (s 1).val := Fin.val_ne_of_ne (s.injective.ne (by decide))
      have ht01 : (t 0).val ≠ (t 1).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht02 : (t 0).val ≠ (t 2).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht03 : (t 0).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht12 : (t 1).val ≠ (t 2).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht13 : (t 1).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht23 : (t 2).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have hr0lt : (s 0).val < 4 := (s 0).isLt
      have hr1lt : (s 1).val < 4 := (s 1).isLt
      have hc0lt : (t 0).val < 4 := (t 0).isLt
      have hc1lt : (t 1).val < 4 := (t 1).isLt
      have hc2lt : (t 2).val < 4 := (t 2).isLt
      have hc3lt : (t 3).val < 4 := (t 3).isLt
      rcases (⟨_, rfl⟩ : ∃ r0, (s 0).val = r0) with ⟨r0, hr0e⟩
      rcases (⟨_, rfl⟩ : ∃ r1, (s 1).val = r1) with ⟨r1, hr1e⟩
      rcases (⟨_, rfl⟩ : ∃ c0, (t 0).val = c0) with ⟨c0, hc0e⟩
      rcases (⟨_, rfl⟩ : ∃ c1, (t 1).val = c1) with ⟨c1, hc1e⟩
      rcases (⟨_, rfl⟩ : ∃ c2, (t 2).val = c2) with ⟨c2, hc2e⟩
      rcases (⟨_, rfl⟩ : ∃ c3, (t 3).val = c3) with ⟨c3, hc3e⟩
      rw [hr0e] at hr0lt hs01 e00 e01 e02 e03
      rw [hr1e] at hr1lt hs01 ⊢
      rw [hc0e] at hc0lt ht01 ht02 ht03 e00 ⊢
      rw [hc1e] at hc1lt ht01 ht12 ht13 e01 ⊢
      rw [hc2e] at hc2lt ht02 ht12 ht23 e02 ⊢
      rw [hc3e] at hc3lt ht03 ht13 ht23 e03 ⊢
      clear hr0e hr1e hc0e hc1e hc2e hc3e e0
      interval_cases r0 <;>
        (interval_cases c0 <;> simp only [Mv] at e00 <;> (try omega)) <;>
        (interval_cases c1 <;> (try exact absurd rfl ht01) <;> simp only [Mv] at e01 <;> (try omega)) <;>
        (interval_cases c2 <;> (try exact absurd rfl ht02) <;> (try exact absurd rfl ht12) <;> simp only [Mv] at e02 <;> (try omega)) <;>
        (interval_cases c3 <;> (try exact absurd rfl ht03) <;> (try exact absurd rfl ht13) <;> (try exact absurd rfl ht23) <;> simp only [Mv] at e03 <;> (try omega)) <;>
        (interval_cases r1 <;> (try exact absurd rfl hs01) <;> simp only [Mv] <;> omega)
    · intro e0 e1
      clear wd1 wx3 wx4 wd2 wx5 wd3
      have ⟨e00, e01, e02, e03⟩ := row0_eq_unpack e0
      simp only [row, List.cons.injEq, and_true] at e1
      obtain ⟨e10, e11, e12, e13⟩ := e1
      rw [row, row, list4_lt_iff]
      simp only [M_00, M_01, M_02, M_03, M_10, M_11, M_12, M_13, M_20, M_21, M_22, M_23, M_30, M_31, M_32, M_33] at e10 e11 e12 e13 ⊢
      simp only [M_eq_Mv] at e00 e01 e02 e03 e10 e11 e12 e13 ⊢
      have hs01 : (s 0).val ≠ (s 1).val := Fin.val_ne_of_ne (s.injective.ne (by decide))
      have hs02 : (s 0).val ≠ (s 2).val := Fin.val_ne_of_ne (s.injective.ne (by decide))
      have hs12 : (s 1).val ≠ (s 2).val := Fin.val_ne_of_ne (s.injective.ne (by decide))
      have ht01 : (t 0).val ≠ (t 1).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht02 : (t 0).val ≠ (t 2).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht03 : (t 0).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht12 : (t 1).val ≠ (t 2).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht13 : (t 1).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have ht23 : (t 2).val ≠ (t 3).val := Fin.val_ne_of_ne (t.injective.ne (by decide))
      have hr0lt : (s 0).val < 4 := (s 0).isLt
      have hr1lt : (s 1).val < 4 := (s 1).isLt
      have hr2lt : (s 2).val < 4 := (s 2).isLt
      have hc0lt : (t 0).val < 4 := (t 0).isLt
      have hc1lt : (t 1).val < 4 := (t 1).isLt
      have hc2lt : (t 2).val < 4 := (t 2).isLt
      have hc3lt : (t 3).val < 4 := (t 3).isLt
      rcases (⟨_, rfl⟩ : ∃ r0, (s 0).val = r0) with ⟨r0, hr0e⟩
      rcases (⟨_, rfl⟩ : ∃ r1, (s 1).val = r1) with ⟨r1, hr1e⟩
      rcases (⟨_, rfl⟩ : ∃ r2, (s 2).val = r2) with ⟨r2, hr2e⟩
      rcases (⟨_, rfl⟩ : ∃ c0, (t 0).val = c0) with ⟨c0, hc0e⟩
      rcases (⟨_, rfl⟩ : ∃ c1, (t 1).val = c1) with ⟨c1, hc1e⟩
      rcases (⟨_, rfl⟩ : ∃ c2, (t 2).val = c2) with ⟨c2, hc2e⟩
      rcases (⟨_, rfl⟩ : ∃ c3, (t 3).val = c3) with ⟨c3, hc3e⟩
      rw [hr0e] at hr0lt hs01 hs02 e00 e01 e02 e03
      rw [hr1e] at hr1lt hs01 hs12 e10 e11 e12 e13
      rw [hr2e] at hr2lt hs02 hs12 ⊢
      rw [hc0e] at hc0lt ht01 ht02 ht03 e00 e10 ⊢
      rw [hc1e] at hc1lt ht01 ht12 ht13 e01 e11 ⊢
      rw [hc2e] at hc2lt ht02 ht12 ht23 e02 e12 ⊢
      rw [hc3e] at hc3lt ht03 ht13 ht23 e03 e13 ⊢
      clear hr0e hr1e hr2e hc0e hc1e hc2e hc3e e0
      interval_cases r0 <;>
        (interval_cases c0 <;> simp only [Mv] at e00 <;> (try omega)) <;>
        (interval_cases c1 <;> (try exact absurd rfl ht01) <;> simp only [Mv] at e01 <;> (try omega)) <;>
        (interval_cases c2 <;> (try exact absurd rfl ht02) <;> (try exact absurd rfl ht12) <;> simp only [Mv] at e02 <;> (try omega)) <;>
        (interval_cases c3 <;> (try exact absurd rfl ht03) <;> (try exact absurd rfl ht13) <;> (try exact absurd rfl ht23) <;> simp only [Mv] at e03 <;> (try omega)) <;>
        (interval_cases r1 <;> (try exact absurd rfl hs01) <;> simp only [Mv] at e10 e11 e12 e13 <;> (try omega)) <;>
        (interval_cases r2 <;> (try exact absurd rfl hs02) <;> (try exact absurd rfl hs12) <;> simp only [Mv] <;> omega)
    · exact not_row3_lt (by omega) (by omega) (by omega) s t

def Fiber2 (a b : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((range (a + b + 1)) ×ˢ (range (a + b + 1)) ×ˢ (range (a + b + 1))).filter
    (fun t => Elem2 a b t.1 t.2.1 t.2.2)

lemma sum_Ieq_four (a : ℕ) : ∀ b : ℕ, 1 ≤ b →
    4 * (∑ x3 ∈ (range b).filter (fun x3 => 1 ≤ x3), (((a + b - x3) / 2 : ℕ) : ℤ)) =
      2 * (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2 - 2 * (a : ℤ) - 2 * (b : ℤ) +
      (if b % 2 = 1 then 1 else if a % 2 = 1 then 2 else 0) := by
  intro b hb
  induction b with
  | zero => omega
  | succ b ih =>
    rcases b with _ | b
    · have hemp : (range 1).filter (fun x3 => 1 ≤ x3) = ∅ := by ext x; simp
      rw [hemp]; simp
    · have ih' := ih (by omega)
      have hshift : (∑ x3 ∈ (range (b + 1 + 1)).filter (fun x3 => 1 ≤ x3), (((a + (b + 1 + 1) - x3) / 2 : ℕ) : ℤ)) =
          (((a + b + 1) / 2 : ℕ) : ℤ) + ∑ x3 ∈ (range (b + 1)).filter (fun x3 => 1 ≤ x3), (((a + (b + 1) - x3) / 2 : ℕ) : ℤ) := by
        have hf : (range (b + 1 + 1)).filter (fun x3 => 1 ≤ x3) =
            insert 1 (((range (b + 1)).filter (fun x3 => 1 ≤ x3)).image (fun u => u + 1)) := by
          ext x; simp only [mem_insert, mem_filter, mem_range, mem_image]
          constructor
          · intro ⟨hx1, hx2⟩
            by_cases h1 : x = 1
            · left; exact h1
            · right; exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
          · rintro (rfl | ⟨u, ⟨hu1, hu2⟩, rfl⟩) <;> omega
        rw [hf, Finset.sum_insert]
        · rw [Finset.sum_image (fun u _ v _ h => by omega)]
          congr 1
          apply Finset.sum_congr rfl; intro u _
          have : a + (b + 1 + 1) - (u + 1) = a + (b + 1) - u := by omega
          rw [this]
        · simp only [mem_image, mem_filter, mem_range]; rintro ⟨u, ⟨_, hu⟩, h⟩; omega
      rw [hshift, mul_add, ih']
      have hdiv : 4 * (((a + b + 1) / 2 : ℕ) : ℤ) =
          if (a + b + 1) % 2 = 0 then 2 * ((a : ℤ) + (b : ℤ) + 1) else 2 * ((a : ℤ) + (b : ℤ)) := by
        have hnat : 2 * ((a + b + 1) / 2) = if (a + b + 1) % 2 = 0 then a + b + 1 else a + b := by split_ifs <;> omega
        split_ifs at hnat ⊢ <;> omega
      rw [hdiv]
      by_cases hbp : (b + 1) % 2 = 1 <;> by_cases hap : a % 2 = 1
      · have h1 : (b + 1 + 1) % 2 ≠ 1 := by omega
        have h2 : (a + b + 1) % 2 = 0 := by omega
        simp only [hbp, h1, hap, h2, ↓reduceIte]; push_cast; ring
      · have h1 : (b + 1 + 1) % 2 ≠ 1 := by omega
        have h2 : (a + b + 1) % 2 ≠ 0 := by omega
        simp only [hbp, h1, hap, h2, ↓reduceIte]; push_cast; ring
      · have h1 : (b + 1 + 1) % 2 = 1 := by omega
        have h2 : (a + b + 1) % 2 ≠ 0 := by omega
        simp only [hbp, h1, hap, h2, ↓reduceIte]; push_cast; ring
      · have h1 : (b + 1 + 1) % 2 = 1 := by omega
        have h2 : (a + b + 1) % 2 = 0 := by omega
        simp only [hbp, h1, hap, h2, ↓reduceIte]; push_cast; ring

lemma Fiber2_card {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    (Fiber2 a b).card =
      (∑ x4 ∈ (range (a + b - 1)).filter (fun x4 => 2 ≤ x4), min (x4 - 1) (2 * b - 1 - x4) * (a + b - 1 - x4)) +
      (∑ x3 ∈ (range b).filter (fun x3 => 1 ≤ x3), (a + b - x3) / 2) +
      (a / 2 + 1) + 1 + ((b - a + 1) * (b - a) / 2) +
      ((b - 1) + ∑ x4 ∈ (range b).filter (fun x4 => a ≤ x4), x4) := by
  let W_d1 := (Fiber2 a b).filter (fun t => t.1 + t.2.1 = 2 * b)
  let W_x3 := (Fiber2 a b).filter (fun t => t.1 + t.2.1 < 2 * b ∧ t.1 = 0)
  let W_x5 := (Fiber2 a b).filter (fun t => t.1 + t.2.1 < 2 * b ∧ 1 ≤ t.1 ∧ t.2.2 = 0)
  let W_d3 := (Fiber2 a b).filter (fun t => t.1 + t.2.1 < 2 * b ∧ 1 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ t.2.1 + t.2.2 = a + b)
  let I_lt := (Fiber2 a b).filter (fun t => t.1 + t.2.1 < 2 * b ∧ 1 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ t.2.1 + t.2.2 < a + b ∧ t.1 < t.2.1)
  let I_eq := (Fiber2 a b).filter (fun t => t.1 + t.2.1 < 2 * b ∧ 1 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ t.2.1 + t.2.2 < a + b ∧ t.1 = t.2.1)
  have hpart : Fiber2 a b = I_lt ∪ I_eq ∪ W_d1 ∪ W_x3 ∪ W_x5 ∪ W_d3 := by
    ext ⟨x3, x4, x5⟩
    simp only [I_lt, I_eq, W_d1, W_x3, W_x5, W_d3, mem_union, mem_filter]
    constructor
    · intro h
      dsimp only [Fiber2] at h
      have he := (mem_filter.mp h).2; dsimp only [Elem2] at he
      obtain ⟨h1, h2, h3, h34, _⟩ := he
      by_cases ed1 : x3 + x4 = 2 * b
      · left; left; left; right; exact ⟨h, ed1⟩
      · by_cases ex3 : x3 = 0
        · left; left; right; exact ⟨h, by omega, ex3⟩
        · by_cases ex5 : x5 = 0
          · left; right; exact ⟨h, by omega, by omega, ex5⟩
          · by_cases ed3 : x4 + x5 = a + b
            · right; exact ⟨h, by omega, by omega, by omega, ed3⟩
            · by_cases hlt : x3 < x4
              · left; left; left; left; left; exact ⟨h, by omega, by omega, by omega, by omega, hlt⟩
              · left; left; left; left; right; exact ⟨h, by omega, by omega, by omega, by omega, by omega⟩
    · rintro (((((h | h) | h) | h) | h) | h) <;> exact h.1
  have d1 : Disjoint I_lt I_eq := by rw [Finset.disjoint_left]; intro t h1 h2; simp only [I_lt, I_eq, mem_filter] at h1 h2; omega
  have d2 : Disjoint (I_lt ∪ I_eq) W_d1 := by rw [Finset.disjoint_left]; intro t h1 h2; simp only [I_lt, I_eq, W_d1, mem_union, mem_filter] at h1 h2; rcases h1 with h1 | h1 <;> omega
  have d3 : Disjoint (I_lt ∪ I_eq ∪ W_d1) W_x3 := by rw [Finset.disjoint_left]; intro t h1 h2; simp only [I_lt, I_eq, W_d1, W_x3, mem_union, mem_filter] at h1 h2; rcases h1 with (h1 | h1) | h1 <;> omega
  have d4 : Disjoint (I_lt ∪ I_eq ∪ W_d1 ∪ W_x3) W_x5 := by rw [Finset.disjoint_left]; intro t h1 h2; simp only [I_lt, I_eq, W_d1, W_x3, W_x5, mem_union, mem_filter] at h1 h2; rcases h1 with ((h1 | h1) | h1) | h1 <;> omega
  have d5 : Disjoint (I_lt ∪ I_eq ∪ W_d1 ∪ W_x3 ∪ W_x5) W_d3 := by rw [Finset.disjoint_left]; intro t h1 h2; simp only [I_lt, I_eq, W_d1, W_x3, W_x5, W_d3, mem_union, mem_filter] at h1 h2; rcases h1 with (((h1 | h1) | h1) | h1) | h1 <;> omega
  rw [hpart, card_union_of_disjoint d5, card_union_of_disjoint d4, card_union_of_disjoint d3,
      card_union_of_disjoint d2, card_union_of_disjoint d1]
  -- W_d1: x3=b, x4=b, (a+1)/2 <= x5 <= a (count a/2 + 1)
  have hcWd1 : W_d1.card = a / 2 + 1 := by
    let G := (range (a / 2 + 1)).image (fun t => (b, b, (a + 1) / 2 + t))
    have hEq : W_d1 = G := by
      ext ⟨x3, x4, x5⟩
      simp only [W_d1, Fiber2, G, mem_filter, mem_product, mem_range, mem_image, Prod.mk.injEq, Elem2]
      constructor
      · rintro ⟨⟨_, ⟨h1, h2, h3, h34, h34eq, wd1, _, _, _, _, _⟩⟩, hd1⟩
        have := wd1 hd1; have := h34eq (by omega)
        exact ⟨x5 - (a + 1) / 2, by omega, by omega, by omega, by omega⟩
      · rintro ⟨t, ht, rfl, rfl, rfl⟩
        refine ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega, le_refl _, fun _ => by omega,
          ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
        all_goals (intro; (repeat apply And.intro) <;> omega)
    rw [hEq, card_image_of_injective _ (fun p q h => by simp only [Prod.mk.injEq] at h; omega), card_range]
  -- W_x3: single point (0, b, a)
  have hcWx3 : W_x3.card = 1 := by
    have hEq : W_x3 = {(0, b, a)} := by
      ext ⟨x3, x4, x5⟩
      simp only [W_x3, Fiber2, mem_filter, mem_product, mem_range, mem_singleton, Prod.mk.injEq, Elem2]
      constructor
      · rintro ⟨⟨_, ⟨h1, h2, h3, _, _, _, wx3, _, _, _, _⟩⟩, hd1, hx3⟩
        have := wx3 hx3; exact ⟨hx3, by omega, by omega⟩
      · rintro ⟨rfl, rfl, rfl⟩
        refine ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega, by omega, fun h => by omega,
          ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega, rfl⟩
        all_goals (intro; (repeat apply And.intro) <;> omega)
    rw [hEq, card_singleton]
  -- W_x5: a <= x3 < x4 <= b, x5 = 0 -> (b - a + 1)*(b - a)/2
  have hcWx5 : W_x5.card = (b - a + 1) * (b - a) / 2 := by
    let G := (range (b - a)).biUnion (fun u =>
      mkMap (range (u + 1)) (fun v => (a + v, a + u + 1, 0)) (fun p q h => by simp only [Prod.mk.injEq] at h; omega))
    have hEq : W_x5 = G := by
      ext ⟨x3, x4, x5⟩
      simp only [W_x5, Fiber2, G, mem_filter, mem_product, mem_range, mem_biUnion, mem_mkMap, Prod.mk.injEq, Elem2]
      constructor
      · rintro ⟨⟨_, ⟨h1, h2, h3, h34, h34eq, _, _, _, _, wx5, _⟩⟩, hd1, hx3, hx5⟩
        have := wx5 hx5
        have hlt : x3 < x4 := by by_contra hge; have := h34eq (by omega); omega
        exact ⟨x4 - a - 1, by omega, x3 - a, by omega, by omega, by omega, hx5.symm⟩
      · rintro ⟨u, hu, v, hv, rfl, rfl, rfl⟩
        refine ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega, by omega, fun h => by omega,
          ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega, by omega, rfl⟩
        all_goals (intro; (repeat apply And.intro) <;> omega)
    rw [hEq, Finset.card_biUnion]
    · simp only [card_mkMap, Finset.card_range, Finset.sum_add_distrib, sum_tri_nat, Finset.sum_const, smul_eq_mul, mul_one]
      rw [tri_add_self (b - a), mul_comm]
    · intro u1 _ u2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; rintro x h1 h2
      simp only [mem_mkMap] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2
      have := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) h2; try dsimp only at this; omega
  -- W_d3: a <= x4 <= b, x5 = a+b-x4, 1 <= x3 <= min x4 (b-1)
  have hcWd3 : W_d3.card = (b - 1) + ∑ x4 ∈ (range b).filter (fun x4 => a ≤ x4), x4 := by
    let Ga := (range (b - 1)).image (fun t => (t + 1, b, a))
    let Gb := ((range b).filter (fun x4 => a ≤ x4)).biUnion (fun x4 =>
      mkMap (range x4) (fun t => (t + 1, x4, a + b - x4)) (fun p q h => by simp only [Prod.mk.injEq] at h; omega))
    have hEq : W_d3 = Ga ∪ Gb := by
      ext ⟨x3, x4, x5⟩
      simp only [W_d3, Fiber2, Ga, Gb, mem_union, mem_filter, mem_product, mem_range, mem_image,
        mem_biUnion, mem_mkMap, Prod.mk.injEq, Elem2]
      constructor
      · rintro ⟨⟨_, ⟨h1, h2, h3, h34, _, _, _, _, _, _, wd3⟩⟩, hd1, hx3, hx5, hd3⟩
        have := wd3 hd3
        by_cases h4b : x4 = b
        · left; exact ⟨x3 - 1, by omega, by omega, h4b.symm, by omega⟩
        · right; exact ⟨x4, ⟨by omega, by omega⟩, x3 - 1, by omega, by omega, rfl, by omega⟩
      · rintro (⟨t, ht, rfl, rfl, rfl⟩ | ⟨y4, ⟨hy4a, hy4b⟩, t, ht, rfl, rfl, rfl⟩)
        · refine ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega, by omega, fun h => by omega,
            ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega, by omega, by omega, by omega⟩
          all_goals (intro; (repeat apply And.intro) <;> omega)
        · refine ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega, by omega, fun h => by omega,
            ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega, by omega, by omega, by omega⟩
          all_goals (intro; (repeat apply And.intro) <;> omega)
    have hdis : Disjoint Ga Gb := by
      rw [Finset.disjoint_left]; rintro x ha hb
      simp only [Ga, Gb, mem_image, mem_biUnion, mem_filter, mem_range, mem_mkMap] at ha hb
      obtain ⟨_, _, rfl⟩ := ha; obtain ⟨y4, ⟨hy4, _⟩, _, _, h⟩ := hb
      have := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) h; try dsimp only at this; omega
    rw [hEq, card_union_of_disjoint hdis,
      card_image_of_injective _ (fun p q h => by simp only [Prod.mk.injEq] at h; omega), card_range,
      Finset.card_biUnion]
    · simp only [card_mkMap, Finset.card_range]
    · intro u1 _ u2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; rintro x h1 h2
      simp only [mem_mkMap] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2
      have := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) h2; try dsimp only at this; omega
  -- I_lt: 2 <= x4 <= a+b-2, 1 <= x3 <= min(x4-1, 2b-1-x4), 1 <= x5 <= a+b-1-x4
  have hcIlt : I_lt.card = ∑ x4 ∈ (range (a + b - 1)).filter (fun x4 => 2 ≤ x4),
      min (x4 - 1) (2 * b - 1 - x4) * (a + b - 1 - x4) := by
    let G := ((range (a + b - 1)).filter (fun x4 => 2 ≤ x4)).biUnion (fun x4 =>
      mkMap ((range (min (x4 - 1) (2 * b - 1 - x4))) ×ˢ (range (a + b - 1 - x4)))
        (fun t => (t.1 + 1, x4, t.2 + 1)) (fun p q h => by
          simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)))
    have hEq : I_lt = G := by
      ext ⟨x3, x4, x5⟩
      simp only [I_lt, Fiber2, G, mem_filter, mem_product, mem_range, mem_biUnion, mem_mkMap, Prod.mk.injEq, Elem2]
      constructor
      · rintro ⟨⟨_, ⟨h1, h2, h3, h34, _, _, _, _, _, _, _⟩⟩, hd1, hx3, hx5, hd3, hlt⟩
        exact ⟨x4, ⟨by omega, by omega⟩, (x3 - 1, x5 - 1), ⟨by omega, by omega⟩, by omega, rfl, by omega⟩
      · rintro ⟨y4, ⟨hy4a, hy4b⟩, ⟨t1, t2⟩, ⟨ht1, ht2⟩, rfl, rfl, rfl⟩
        refine ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega, by omega, fun h => by omega,
          ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega, by omega, by omega, by omega, by omega⟩
        all_goals (intro; (repeat apply And.intro) <;> omega)
    rw [hEq, Finset.card_biUnion]
    · simp only [card_mkMap, Finset.card_product, Finset.card_range]
    · intro u1 _ u2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; rintro x h1 h2
      simp only [mem_mkMap] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2
      have := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) h2; try dsimp only at this; omega
  -- I_eq: 1 <= x3 <= b-1, x4 = x3, (a+b-x3+1)/2 <= x5 <= a+b-1-x3 (count (a+b-x3)/2)
  have hcIeq : I_eq.card = ∑ x3 ∈ (range b).filter (fun x3 => 1 ≤ x3), (a + b - x3) / 2 := by
    let G := ((range b).filter (fun x3 => 1 ≤ x3)).biUnion (fun x3 =>
      mkMap (range ((a + b - x3) / 2))
        (fun t => (x3, x3, (a + b - x3 + 1) / 2 + t)) (fun p q h => by simp only [Prod.mk.injEq] at h; omega))
    have hEq : I_eq = G := by
      ext ⟨x3, x4, x5⟩
      simp only [I_eq, Fiber2, G, mem_filter, mem_product, mem_range, mem_biUnion, mem_mkMap, Prod.mk.injEq, Elem2]
      constructor
      · rintro ⟨⟨_, ⟨h1, h2, h3, h34, h34eq, _, _, _, _, _, _⟩⟩, hd1, hx3, hx5, hd3, heq⟩
        have := h34eq heq
        exact ⟨x3, ⟨by omega, by omega⟩, x5 - (a + b - x3 + 1) / 2, by omega, rfl, heq, by omega⟩
      · rintro ⟨y3, ⟨hy3a, hy3b⟩, t, ht, rfl, rfl, rfl⟩
        refine ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega, le_refl _, fun _ => by omega,
          ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega, by omega, by omega, by omega, rfl⟩
        all_goals (intro; (repeat apply And.intro) <;> omega)
    rw [hEq, Finset.card_biUnion]
    · simp only [card_mkMap, Finset.card_range]
    · intro u1 _ u2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; rintro x h1 h2
      simp only [mem_mkMap] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2
      have := congrArg Prod.fst h2; try dsimp only at this; omega
  rw [hcIlt, hcIeq, hcWd1, hcWx3, hcWx5, hcWd3]

noncomputable def GF2 : PowerSeries ℤ := PowerSeries.mk fun n => ((P2 n).ncard : ℤ)

noncomputable def GF2_4_expr : PowerSeries ℤ :=
  4 * (2 * (Xz ^ 5 * G0 3 * G0 2) +
    Xz ^ 8 * G0 6 * G0 3 * G0 2 +
    Xz ^ 5 * G0 3 * G2 2 +
    Xz ^ 5 * Gk 3 * G0 2 +
    Xz ^ 5 * G0 3 * Gk 2 +
    Xz ^ 5 * G0 3 * G0 2 +
    Xz ^ 5 * Gk 3 * G0 2 * G0 2 +
    Xz ^ 5 * G0 3 * Gk 2 * G0 2 +
    Xz ^ 5 * G0 3 * G0 2 * G0 2 +
    -- I_lt 5a
    Xz ^ 5 * Gk2 3 * G0 2 * G0 2 +
    2 * (Xz ^ 5 * Gk 3 * Gk 2 * G0 2) +
    Xz ^ 5 * G0 3 * Gk 2 * Gk 2 +
    Xz ^ 5 * Gk 3 * G0 2 * G0 2 +
    Xz ^ 5 * G0 3 * Gk 2 * G0 2 +
    -- I_lt 5b
    Xz ^ 11 * Gk2 3 * G0 3 * G0 2 +
    2 * (Xz ^ 11 * Gk 3 * Gk 3 * G0 2) +
    Xz ^ 11 * Gk 3 * G0 3 * Gk 2 +
    7 * (Xz ^ 11 * Gk 3 * G0 3 * G0 2) +
    Xz ^ 11 * G0 3 * G0 3 * Gk 2 +
    4 * (Xz ^ 11 * G0 3 * G0 3 * G0 2) +
    -- I_lt 5c
    Xz ^ 8 * G0 3 * Gk2 3 * G0 2 +
    Xz ^ 8 * G0 3 * Gk 3 * Gk 2 +
    3 * (Xz ^ 8 * G0 3 * Gk 3 * G0 2) +
    Xz ^ 8 * G0 3 * G0 3 * Gk 2 +
    2 * (Xz ^ 8 * G0 3 * G0 3 * G0 2)) +
  -- 4 * I_eq
  3 * (Xz ^ 5 * Gk2 3 * G0 2) +
  4 * (Xz ^ 5 * Gk 3 * Gk 2) +
  Xz ^ 5 * G0 3 * Gk2 2 +
  6 * (Xz ^ 5 * Gk 3 * G0 2) +
  4 * (Xz ^ 5 * G0 3 * Gk 2) +
  2 * (Xz ^ 5 * G0 3 * G0 2) +
  2 * (Xz ^ 5 * G0 6 * G0 4) +
  Xz ^ 7 * G0 6 * G0 4 +
  Xz ^ 8 * G0 6 * G0 4

lemma P2_ncard_4 (n : ℕ) : 4 * ((P2 n).ncard : ℤ) = coeff n GF2_4_expr := by
  let Big : Finset ((ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
    (((range (n + 1)) ×ˢ (range (n + 1))).filter (fun p => 0 < p.1 ∧ p.1 < p.2 ∧ p.1 + 2 * p.2 = n)).biUnion
      (fun p => mkMap (Fiber2 p.1 p.2) (fun t => (p, t)) (fun a b h => by simpa using h))
  have hP2 : P2 n = (fun q : (ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
      ![q.1.1, q.1.2, q.1.2, q.2.1, q.2.2.1, q.2.2.2]) '' (Big : Set _) := by
    ext x
    simp only [mem_P2_iff, Big, Fiber2, Set.mem_image, Finset.mem_coe, Finset.mem_biUnion,
      mem_filter, mem_product, mem_range, mem_mkMap, Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, ha, hab, hn, hx0, hx1, hx2, he⟩
      refine ⟨((a, b), (x 3, x 4, x 5)), ⟨(a, b), ⟨⟨by dsimp; omega, by dsimp; omega⟩, ha, hab, hn⟩,
        (x 3, x 4, x 5), ⟨⟨by dsimp only; have := he.2.1; omega, by dsimp only; have := he.2.2.1; omega, by dsimp only; have := he.2.2.1; omega⟩, he⟩, rfl⟩, ?_⟩
      funext i; fin_cases i <;> simp [hx0, hx1, hx2]
    · rintro ⟨⟨⟨a, b⟩, ⟨x3, x4, x5⟩⟩, ⟨⟨a', b'⟩, ⟨_, ha, hab, hn⟩, ⟨y3, y4, y5⟩, ⟨_, he⟩, heq⟩, rfl⟩
      cases heq
      exact ⟨a, b, ha, hab, hn, rfl, rfl, rfl, he⟩
  have hinj : Function.Injective (fun q : (ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
      (![q.1.1, q.1.2, q.1.2, q.2.1, q.2.2.1, q.2.2.2] : Six)) := by
    rintro ⟨⟨a1, b1⟩, ⟨x3, x4, x5⟩⟩ ⟨⟨a2, b2⟩, ⟨y3, y4, y5⟩⟩ h
    have e0 := congrFun h 0; have e1 := congrFun h 1; have e3 := congrFun h 3; have e4 := congrFun h 4; have e5 := congrFun h 5
    simp at e0 e1 e3 e4 e5; simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
  let AB := ((range (n + 1)) ×ˢ (range (n + 1))).filter (fun p => 0 < p.1 ∧ p.1 < p.2 ∧ p.1 + 2 * p.2 = n)
  have hcard : ((P2 n).ncard : ℤ) = ∑ ab ∈ AB, ((Fiber2 ab.1 ab.2).card : ℤ) := by
    rw [hP2, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
    dsimp only [Big]; rw [Finset.card_biUnion]
    · simp only [card_mkMap, Nat.cast_sum]; rfl
    · intro x _ y _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; rintro z h1 h2
      simp only [mem_mkMap] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2; exact hne (congrArg Prod.fst h2).symm
  -- Split 4 * (P2 n).ncard into: 4*(W_d1 + W_x3 + W_x5 + W_d3 + I_lt) + 4*I_eq
  have hS_basic : (∑ ab ∈ AB, (2 + (((ab.2 - ab.1 + 1) * (ab.2 - ab.1) / 2 : ℕ) : ℤ) + ((ab.2 - 1 : ℕ) : ℤ))) =
      coeff n (2 * (Xz ^ 5 * G0 3 * G0 2) + Xz ^ 5 * G0 3 * G2 2 +
        Xz ^ 5 * Gk 3 * G0 2 + Xz ^ 5 * G0 3 * Gk 2 + Xz ^ 5 * G0 3 * G0 2) := by
    simp only [map_add]; repeat rw [coeff_ofNat_mul]
    simp only [G0, G2, Gk, coeff_S2 (by decide : 0 < 3) (by decide : 0 < 2)]
    have hR : (∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1),
        if 3 * u + 2 * v + 5 = n then
          2 + (((v + 1) * (v + 2) / 2 : ℕ) : ℤ) + (u : ℤ) + (v : ℤ) + 1
        else 0) =
        ∑ q ∈ (range (n + 1) ×ˢ range (n + 1)).filter (fun q => 3 * q.1 + 2 * q.2 + 5 = n),
          (2 + (((q.2 + 1) * (q.2 + 2) / 2 : ℕ) : ℤ) + (q.1 : ℤ) + (q.2 : ℤ) + 1) := by
      rw [Finset.sum_filter, Finset.sum_product]
    have hR2 : 2 * (∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1), if 3 * u + 2 * v + 5 = n then (1 : ℤ) * 1 else 0) +
        (∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1), if 3 * u + 2 * v + 5 = n then (1 : ℤ) * (((v + 1) * (v + 2) / 2 : ℕ) : ℤ) else 0) +
        (∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1), if 3 * u + 2 * v + 5 = n then (u : ℤ) * 1 else 0) +
        (∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1), if 3 * u + 2 * v + 5 = n then (1 : ℤ) * (v : ℤ) else 0) +
        (∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1), if 3 * u + 2 * v + 5 = n then (1 : ℤ) * 1 else 0) =
        ∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1),
          if 3 * u + 2 * v + 5 = n then 2 + (((v + 1) * (v + 2) / 2 : ℕ) : ℤ) + (u : ℤ) + (v : ℤ) + 1 else 0 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _; split_ifs <;> first | (exfalso; omega) | ring
    rw [hR2, hR]
    refine Finset.sum_nbij' (fun ab => (ab.1 - 1, ab.2 - ab.1 - 1)) (fun q => (q.1 + 1, q.1 + q.2 + 2)) ?_ ?_ ?_ ?_ ?_
    · intro ⟨a, b⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
    · intro ⟨u, v⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
    · intro ⟨a, b⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h; simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
    · intro ⟨u, v⟩ h; simp only [mem_filter, mem_product, mem_range] at h; simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
    · intro ⟨a, b⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h
      have e1 : b - a = b - a - 1 + 1 := by omega
      have e2 : b - a + 1 = b - a - 1 + 2 := by omega
      have hmul : (b - a + 1) * (b - a) = (b - a - 1 + 1) * (b - a - 1 + 2) := by
        rw [mul_comm]; exact congrArg₂ (· * ·) e1 e2
      dsimp only; rw [hmul]; omega
  have hS_a2 : (∑ ab ∈ AB, ((ab.1 / 2 : ℕ) : ℤ)) = coeff n (Xz ^ 8 * G0 6 * G0 3 * G0 2) := by
    simp only [G0, G1, G2, Gk, Gk2, Gfl2]
    rw [coeff_S3 (by decide : 0 < 6) (by decide : 0 < 3) (by decide : 0 < 2)]
    have hL : (∑ ab ∈ AB, ((ab.1 / 2 : ℕ) : ℤ)) =
        ∑ x ∈ (AB ×ˢ range (n + 1)).filter (fun x => 1 ≤ x.2 ∧ 2 * x.2 ≤ x.1.1), (1 : ℤ) := by
      conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl; intro ab hab
      simp only [AB, mem_filter, mem_product, mem_range] at hab
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hf : (range (n + 1)).filter (fun k => 1 ≤ k ∧ 2 * k ≤ ab.1) = (range (ab.1 / 2)).image (fun u => u + 1) := by
        ext k; simp only [mem_filter, mem_range, mem_image]; constructor
        · rintro ⟨_, _, _⟩; exact ⟨k - 1, by omega, by omega⟩
        · rintro ⟨u, hu, rfl⟩; exact ⟨by omega, by omega, by omega⟩
      rw [hf, card_image_of_injective _ (fun u v h => by omega), card_range]
    have hR : (∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1), ∑ w ∈ range (n + 1),
        if 6 * u + 3 * v + 2 * w + 8 = n then (1 : ℤ) * 1 * 1 else 0) =
        ∑ q ∈ (range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)).filter (fun q => 6 * q.1 + 3 * q.2.1 + 2 * q.2.2 + 8 = n), (1 : ℤ) := by
      simp only [Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro w _
      split_ifs <;> first | (exfalso; omega) | ring
    rw [hL, hR]
    refine Finset.sum_nbij' (fun x => (x.2 - 1, x.1.1 - 2 * x.2, x.1.2 - x.1.1 - 1))
      (fun q => ((2 * q.1 + q.2.1 + 2, 2 * q.1 + q.2.1 + q.2.2 + 3), q.1 + 1)) ?_ ?_ ?_ ?_ ?_
    · intro ⟨⟨a, b⟩, k⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
    · intro ⟨u, v, w⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
    · intro ⟨⟨a, b⟩, k⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h; simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
    · intro ⟨u, v, w⟩ h; simp only [mem_filter, mem_product, mem_range] at h; simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
    · intro _ _; rfl
  have hS_Wd3 : (∑ ab ∈ AB, ∑ x4 ∈ (range ab.2).filter (fun x4 => ab.1 ≤ x4), (x4 : ℤ)) =
      coeff n (Xz ^ 5 * Gk 3 * G0 2 * G0 2 + Xz ^ 5 * G0 3 * Gk 2 * G0 2 + Xz ^ 5 * G0 3 * G0 2 * G0 2) := by
    have hL : (∑ ab ∈ AB, ∑ x4 ∈ (range ab.2).filter (fun x4 => ab.1 ≤ x4), (x4 : ℤ)) =
        ∑ x ∈ (AB ×ˢ range (n + 1)).filter (fun x => x.1.1 ≤ x.2 ∧ x.2 < x.1.2), (x.2 : ℤ) := by
      conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl; intro ab hab; simp only [AB, mem_filter, mem_product, mem_range] at hab
      rw [← Finset.sum_filter]; congr 1; ext x4; simp only [mem_filter, mem_range]; omega
    have hR : coeff n (Xz ^ 5 * Gk 3 * G0 2 * G0 2 + Xz ^ 5 * G0 3 * Gk 2 * G0 2 + Xz ^ 5 * G0 3 * G0 2 * G0 2) =
        ∑ q ∈ (range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)).filter (fun q => 3 * q.1 + 2 * q.2.1 + 2 * q.2.2 + 5 = n),
          ((q.1 : ℤ) + (q.2.1 : ℤ) + 1) := by
      simp only [map_add, G0, Gk, coeff_S3 (by decide : 0 < 3) (by decide : 0 < 2) (by decide : 0 < 2)]
      simp only [Finset.sum_filter, Finset.sum_product]
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro w _
      split_ifs <;> first | (exfalso; omega) | ring
    rw [hL, hR]
    refine Finset.sum_nbij' (fun x => (x.1.1 - 1, x.2 - x.1.1, x.1.2 - 1 - x.2))
      (fun q => ((q.1 + 1, q.1 + q.2.1 + q.2.2 + 2), q.1 + q.2.1 + 1)) ?_ ?_ ?_ ?_ ?_
    · intro ⟨⟨a, b⟩, x4⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
    · intro ⟨u, v, w⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
    · intro ⟨⟨a, b⟩, x4⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h; simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
    · intro ⟨u, v, w⟩ h; simp only [mem_filter, mem_product, mem_range] at h; simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
    · intro ⟨⟨a, b⟩, x4⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h; dsimp; omega
  have hS_Ilt : (∑ ab ∈ AB, ∑ x4 ∈ (range (ab.1 + ab.2 - 1)).filter (fun x4 => 2 ≤ x4),
        ((min (x4 - 1) (2 * ab.2 - 1 - x4) * (ab.1 + ab.2 - 1 - x4) : ℕ) : ℤ)) =
      coeff n (Xz ^ 5 * Gk2 3 * G0 2 * G0 2 + 2 * (Xz ^ 5 * Gk 3 * Gk 2 * G0 2) +
        Xz ^ 5 * G0 3 * Gk 2 * Gk 2 + Xz ^ 5 * Gk 3 * G0 2 * G0 2 + Xz ^ 5 * G0 3 * Gk 2 * G0 2 +
        Xz ^ 11 * Gk2 3 * G0 3 * G0 2 + 2 * (Xz ^ 11 * Gk 3 * Gk 3 * G0 2) +
        Xz ^ 11 * Gk 3 * G0 3 * Gk 2 + 7 * (Xz ^ 11 * Gk 3 * G0 3 * G0 2) +
        Xz ^ 11 * G0 3 * G0 3 * Gk 2 + 4 * (Xz ^ 11 * G0 3 * G0 3 * G0 2) +
        Xz ^ 8 * G0 3 * Gk2 3 * G0 2 + Xz ^ 8 * G0 3 * Gk 3 * Gk 2 +
        3 * (Xz ^ 8 * G0 3 * Gk 3 * G0 2) + Xz ^ 8 * G0 3 * G0 3 * Gk 2 +
        2 * (Xz ^ 8 * G0 3 * G0 3 * G0 2)) := by
    let T5a := (AB ×ˢ range (n + 1)).filter (fun x => x.1.1 ≤ x.2 ∧ x.2 < x.1.2)
    let T5b := (AB ×ˢ range (n + 1)).filter (fun x => 2 ≤ x.2 ∧ x.2 < x.1.1)
    let T5c := (AB ×ˢ range (n + 1)).filter (fun x => x.1.2 ≤ x.2 ∧ x.2 + 2 ≤ x.1.1 + x.1.2)
    have hsplit3 : (∑ ab ∈ AB, ∑ x4 ∈ (range (ab.1 + ab.2 - 1)).filter (fun x4 => 2 ≤ x4),
          ((min (x4 - 1) (2 * ab.2 - 1 - x4) * (ab.1 + ab.2 - 1 - x4) : ℕ) : ℤ)) =
        (∑ x ∈ T5a, (((x.2 - 1) * (x.1.1 + x.1.2 - 1 - x.2) : ℕ) : ℤ)) +
        (∑ x ∈ T5b, (((x.2 - 1) * (x.1.1 + x.1.2 - 1 - x.2) : ℕ) : ℤ)) +
        (∑ x ∈ T5c, (((2 * x.1.2 - 1 - x.2) * (x.1.1 + x.1.2 - 1 - x.2) : ℕ) : ℤ)) := by
      have htot : (∑ ab ∈ AB, ∑ x4 ∈ (range (ab.1 + ab.2 - 1)).filter (fun x4 => 2 ≤ x4),
            ((min (x4 - 1) (2 * ab.2 - 1 - x4) * (ab.1 + ab.2 - 1 - x4) : ℕ) : ℤ)) =
          ∑ x ∈ (AB ×ˢ range (n + 1)).filter (fun x => (2 ≤ x.2 ∨ (x.1.1 = 1 ∧ x.2 = 1)) ∧ x.2 + 2 ≤ x.1.1 + x.1.2),
            ((min (x.2 - 1) (2 * x.1.2 - 1 - x.2) * (x.1.1 + x.1.2 - 1 - x.2) : ℕ) : ℤ) := by
        conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
        apply Finset.sum_congr rfl; intro ab hab; simp only [AB, mem_filter, mem_product, mem_range] at hab
        rw [← Finset.sum_filter]
        have hsub : (range (ab.1 + ab.2 - 1)).filter (fun x4 => 2 ≤ x4) ⊆ (range (n + 1)).filter (fun x4 => (2 ≤ x4 ∨ (ab.1 = 1 ∧ x4 = 1)) ∧ x4 + 2 ≤ ab.1 + ab.2) := by
          intro x4 hx; simp only [mem_filter, mem_range] at hx ⊢; exact ⟨by omega, Or.inl (by omega), by omega⟩
        rw [Finset.sum_subset hsub]
        intro x4 hx hnx; simp only [mem_filter, mem_range] at hx hnx
        have : x4 = 1 := by omega
        subst this; simp
      rw [htot]
      have hu : (AB ×ˢ range (n + 1)).filter (fun x => (2 ≤ x.2 ∨ (x.1.1 = 1 ∧ x.2 = 1)) ∧ x.2 + 2 ≤ x.1.1 + x.1.2) = T5a ∪ T5b ∪ T5c := by
        ext ⟨⟨a, b⟩, x4⟩; simp only [T5a, T5b, T5c, AB, mem_union, mem_filter, mem_product, mem_range]
        constructor
        · intro ⟨hmem, h1, h2⟩
          by_cases hlt1 : x4 < a
          · left; right; exact ⟨hmem, by omega, hlt1⟩
          · by_cases hlt2 : x4 < b
            · left; left; exact ⟨hmem, by omega, hlt2⟩
            · right; exact ⟨hmem, by omega, h2⟩
        · rintro ((⟨hmem, h1, h2⟩ | ⟨hmem, h1, h2⟩) | ⟨hmem, h1, h2⟩)
          · exact ⟨hmem, by omega, by omega⟩
          · exact ⟨hmem, Or.inl h1, by omega⟩
          · exact ⟨hmem, Or.inl (by omega), h2⟩
      have hd1 : Disjoint T5a T5b := by rw [Finset.disjoint_left]; intro x h1 h2; simp only [T5a, T5b, mem_filter] at h1 h2; omega
      have hd2 : Disjoint (T5a ∪ T5b) T5c := by rw [Finset.disjoint_left]; intro x h1 h2; simp only [T5a, T5b, T5c, AB, mem_union, mem_filter, mem_product] at h1 h2; rcases h1 with h1 | h1 <;> omega
      rw [hu, Finset.sum_union hd2, Finset.sum_union hd1]
      congr 1; congr 1
      · apply Finset.sum_congr rfl; intro x hx; simp only [T5a, AB, mem_filter, mem_product] at hx
        have : min (x.2 - 1) (2 * x.1.2 - 1 - x.2) = x.2 - 1 := by omega
        rw [this]
      · apply Finset.sum_congr rfl; intro x hx; simp only [T5b, AB, mem_filter, mem_product] at hx
        have : min (x.2 - 1) (2 * x.1.2 - 1 - x.2) = x.2 - 1 := by omega
        rw [this]
      · apply Finset.sum_congr rfl; intro x hx; simp only [T5c, AB, mem_filter, mem_product] at hx
        have : min (x.2 - 1) (2 * x.1.2 - 1 - x.2) = 2 * x.1.2 - 1 - x.2 := by omega
        rw [this]
    -- Match T5a, T5b, T5c to their Cauchy products!
    have h5a : (∑ x ∈ T5a, (((x.2 - 1) * (x.1.1 + x.1.2 - 1 - x.2) : ℕ) : ℤ)) =
        coeff n (Xz ^ 5 * Gk2 3 * G0 2 * G0 2 + 2 * (Xz ^ 5 * Gk 3 * Gk 2 * G0 2) +
          Xz ^ 5 * G0 3 * Gk 2 * Gk 2 + Xz ^ 5 * Gk 3 * G0 2 * G0 2 + Xz ^ 5 * G0 3 * Gk 2 * G0 2) := by
      have hsym : coeff n (Xz ^ 5 * Gk 3 * Gk 2 * G0 2) = coeff n (Xz ^ 5 * Gk 3 * G0 2 * Gk 2) := by
        congr 1; ring
      have h2eq : coeff n (2 * (Xz ^ 5 * Gk 3 * Gk 2 * G0 2)) =
          coeff n (Xz ^ 5 * Gk 3 * Gk 2 * G0 2) + coeff n (Xz ^ 5 * Gk 3 * G0 2 * Gk 2) := by
        rw [coeff_ofNat_mul, ← hsym]; ring
      have hR : coeff n (Xz ^ 5 * Gk2 3 * G0 2 * G0 2 + 2 * (Xz ^ 5 * Gk 3 * Gk 2 * G0 2) +
            Xz ^ 5 * G0 3 * Gk 2 * Gk 2 + Xz ^ 5 * Gk 3 * G0 2 * G0 2 + Xz ^ 5 * G0 3 * Gk 2 * G0 2) =
          ∑ q ∈ (range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)).filter (fun q => 3 * q.1 + 2 * q.2.1 + 2 * q.2.2 + 5 = n),
            (((q.1 : ℤ) + (q.2.1 : ℤ)) * ((q.1 : ℤ) + (q.2.2 : ℤ) + 1)) := by
        simp only [map_add]
        rw [h2eq]
        simp only [G0, Gk, Gk2, coeff_S3 (by decide : 0 < 3) (by decide : 0 < 2) (by decide : 0 < 2)]
        simp only [Finset.sum_filter, Finset.sum_product]
        simp only [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro a' _; apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _
        split_ifs <;> first | (exfalso; omega) | ring
      rw [hR]
      refine Finset.sum_nbij' (fun x => (x.1.1 - 1, x.2 - x.1.1, x.1.2 - 1 - x.2))
        (fun q => ((q.1 + 1, q.1 + q.2.1 + q.2.2 + 2), q.1 + q.2.1 + 1)) ?_ ?_ ?_ ?_ ?_
      · intro ⟨⟨a, b⟩, x4⟩ h; simp only [T5a, AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
      · intro ⟨a', u, v⟩ h; simp only [T5a, AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
      · intro ⟨⟨a, b⟩, x4⟩ h; simp only [T5a, AB, mem_filter, mem_product, mem_range] at h; simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
      · intro ⟨a', u, v⟩ h; simp only [mem_filter, mem_product, mem_range] at h; simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
      · intro ⟨⟨a, b⟩, x4⟩ h; simp only [T5a, AB, mem_filter, mem_product, mem_range] at h
        have e1 : ((x4 - 1 : ℕ) : ℤ) = ((a - 1 : ℕ) : ℤ) + ((x4 - a : ℕ) : ℤ) := by omega
        have e2 : ((a + b - 1 - x4 : ℕ) : ℤ) = ((a - 1 : ℕ) : ℤ) + ((b - 1 - x4 : ℕ) : ℤ) + 1 := by omega
        dsimp only; rw [Nat.cast_mul, e1, e2]
    have h5b : (∑ x ∈ T5b, (((x.2 - 1) * (x.1.1 + x.1.2 - 1 - x.2) : ℕ) : ℤ)) =
        coeff n (Xz ^ 11 * Gk2 3 * G0 3 * G0 2 + 2 * (Xz ^ 11 * Gk 3 * Gk 3 * G0 2) +
          Xz ^ 11 * Gk 3 * G0 3 * Gk 2 + 7 * (Xz ^ 11 * Gk 3 * G0 3 * G0 2) +
          Xz ^ 11 * G0 3 * G0 3 * Gk 2 + 4 * (Xz ^ 11 * G0 3 * G0 3 * G0 2)) := by
      have hsym : coeff n (Xz ^ 11 * Gk 3 * G0 3 * G0 2) = coeff n (Xz ^ 11 * G0 3 * Gk 3 * G0 2) := by
        congr 1; ring
      have h7eq : coeff n (7 * (Xz ^ 11 * Gk 3 * G0 3 * G0 2)) =
          5 * coeff n (Xz ^ 11 * Gk 3 * G0 3 * G0 2) + 2 * coeff n (Xz ^ 11 * G0 3 * Gk 3 * G0 2) := by
        rw [coeff_ofNat_mul, ← hsym]; ring
      have hR : coeff n (Xz ^ 11 * Gk2 3 * G0 3 * G0 2 + 2 * (Xz ^ 11 * Gk 3 * Gk 3 * G0 2) +
            Xz ^ 11 * Gk 3 * G0 3 * Gk 2 + 7 * (Xz ^ 11 * Gk 3 * G0 3 * G0 2) +
            Xz ^ 11 * G0 3 * G0 3 * Gk 2 + 4 * (Xz ^ 11 * G0 3 * G0 3 * G0 2)) =
          ∑ q ∈ (range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)).filter (fun q => 3 * q.1 + 3 * q.2.1 + 2 * q.2.2 + 11 = n),
            (((q.1 : ℤ) + 1) * ((q.1 : ℤ) + 2 * (q.2.1 : ℤ) + (q.2.2 : ℤ) + 4)) := by
        simp only [map_add]
        rw [h7eq]
        repeat rw [coeff_ofNat_mul]
        simp only [G0, Gk, Gk2, coeff_S3 (by decide : 0 < 3) (by decide : 0 < 3) (by decide : 0 < 2)]
        simp only [Finset.sum_filter, Finset.sum_product]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro p' _; apply Finset.sum_congr rfl; intro q' _
        split_ifs <;> first | (exfalso; omega) | ring
      rw [hR]
      refine Finset.sum_nbij' (fun x => (x.2 - 2, x.1.1 - x.2 - 1, x.1.2 - x.1.1 - 1))
        (fun q => ((q.1 + q.2.1 + 3, q.1 + q.2.1 + q.2.2 + 4), q.1 + 2)) ?_ ?_ ?_ ?_ ?_
      · intro ⟨⟨a, b⟩, x4⟩ h; simp only [T5b, AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
      · intro ⟨u, p', q'⟩ h; simp only [T5b, AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
      · intro ⟨⟨a, b⟩, x4⟩ h; simp only [T5b, AB, mem_filter, mem_product, mem_range] at h; simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
      · intro ⟨u, p', q'⟩ h; simp only [mem_filter, mem_product, mem_range] at h; simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
      · intro ⟨⟨a, b⟩, x4⟩ h; simp only [T5b, AB, mem_filter, mem_product, mem_range] at h
        have e1 : ((x4 - 1 : ℕ) : ℤ) = ((x4 - 2 : ℕ) : ℤ) + 1 := by omega
        have e2 : ((a + b - 1 - x4 : ℕ) : ℤ) = ((x4 - 2 : ℕ) : ℤ) + 2 * ((a - x4 - 1 : ℕ) : ℤ) + ((b - a - 1 : ℕ) : ℤ) + 4 := by omega
        dsimp only; rw [Nat.cast_mul, e1, e2]
    have h5c : (∑ x ∈ T5c, (((2 * x.1.2 - 1 - x.2) * (x.1.1 + x.1.2 - 1 - x.2) : ℕ) : ℤ)) =
        coeff n (Xz ^ 8 * G0 3 * Gk2 3 * G0 2 + Xz ^ 8 * G0 3 * Gk 3 * Gk 2 +
          3 * (Xz ^ 8 * G0 3 * Gk 3 * G0 2) + Xz ^ 8 * G0 3 * G0 3 * Gk 2 +
          2 * (Xz ^ 8 * G0 3 * G0 3 * G0 2)) := by
      have hR : coeff n (Xz ^ 8 * G0 3 * Gk2 3 * G0 2 + Xz ^ 8 * G0 3 * Gk 3 * Gk 2 +
            3 * (Xz ^ 8 * G0 3 * Gk 3 * G0 2) + Xz ^ 8 * G0 3 * G0 3 * Gk 2 +
            2 * (Xz ^ 8 * G0 3 * G0 3 * G0 2)) =
          ∑ q ∈ (range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1)).filter (fun q => 3 * q.1 + 3 * q.2.1 + 2 * q.2.2 + 8 = n),
            (((q.2.1 : ℤ) + (q.2.2 : ℤ) + 2) * ((q.2.1 : ℤ) + 1)) := by
        simp only [map_add]; repeat rw [coeff_ofNat_mul]
        simp only [G0, Gk, Gk2, coeff_S3 (by decide : 0 < 3) (by decide : 0 < 3) (by decide : 0 < 2)]
        simp only [Finset.sum_filter, Finset.sum_product]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro d' _
        split_ifs <;> first | (exfalso; omega) | ring
      rw [hR]
      refine Finset.sum_nbij' (fun x => (x.2 - x.1.2, x.1.1 + x.1.2 - 2 - x.2, x.1.2 - x.1.1 - 1))
        (fun q => ((q.1 + q.2.1 + 2, q.1 + q.2.1 + q.2.2 + 3), 2 * q.1 + q.2.1 + q.2.2 + 3)) ?_ ?_ ?_ ?_ ?_
      · intro ⟨⟨a, b⟩, x4⟩ h; simp only [T5c, AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
      · intro ⟨u, v, d'⟩ h; simp only [T5c, AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
      · intro ⟨⟨a, b⟩, x4⟩ h; simp only [T5c, AB, mem_filter, mem_product, mem_range] at h; simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
      · intro ⟨u, v, d'⟩ h; simp only [mem_filter, mem_product, mem_range] at h; simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
      · intro ⟨⟨a, b⟩, x4⟩ h; simp only [T5c, AB, mem_filter, mem_product, mem_range] at h
        have e1 : ((2 * b - 1 - x4 : ℕ) : ℤ) = ((a + b - 2 - x4 : ℕ) : ℤ) + ((b - a - 1 : ℕ) : ℤ) + 2 := by omega
        have e2 : ((a + b - 1 - x4 : ℕ) : ℤ) = ((a + b - 2 - x4 : ℕ) : ℤ) + 1 := by omega
        dsimp only; rw [Nat.cast_mul, e1, e2]
    rw [hsplit3, h5a, h5b, h5c]; simp only [map_add]; ring
  have hS_Ieq4 : 4 * (∑ ab ∈ AB, ∑ x3 ∈ (range ab.2).filter (fun x3 => 1 ≤ x3), (((ab.1 + ab.2 - x3) / 2 : ℕ) : ℤ)) =
      coeff n (3 * (Xz ^ 5 * Gk2 3 * G0 2) + 4 * (Xz ^ 5 * Gk 3 * Gk 2) + Xz ^ 5 * G0 3 * Gk2 2 +
        6 * (Xz ^ 5 * Gk 3 * G0 2) + 4 * (Xz ^ 5 * G0 3 * Gk 2) + 2 * (Xz ^ 5 * G0 3 * G0 2) +
        2 * (Xz ^ 5 * G0 6 * G0 4) + Xz ^ 7 * G0 6 * G0 4 + Xz ^ 8 * G0 6 * G0 4) := by
    rw [Finset.mul_sum]
    have hcongr : ∀ ab ∈ AB,
        4 * (∑ x3 ∈ (range ab.2).filter (fun x3 => 1 ≤ x3), (((ab.1 + ab.2 - x3) / 2 : ℕ) : ℤ)) =
        (3 * ((ab.1 - 1 : ℕ) : ℤ) ^ 2 + 4 * ((ab.1 - 1 : ℕ) : ℤ) * ((ab.2 - ab.1 - 1 : ℕ) : ℤ) +
          ((ab.2 - ab.1 - 1 : ℕ) : ℤ) ^ 2 + 6 * ((ab.1 - 1 : ℕ) : ℤ) + 4 * ((ab.2 - ab.1 - 1 : ℕ) : ℤ) + 2) +
        (if (ab.1 - 1) % 2 = 0 ∧ (ab.2 - ab.1 - 1) % 2 = 0 then (2 : ℤ) else 0) +
        (if (ab.1 - 1) % 2 = 0 ∧ (ab.2 - ab.1 - 1) % 2 = 1 then (1 : ℤ) else 0) +
        (if (ab.1 - 1) % 2 = 1 ∧ (ab.2 - ab.1 - 1) % 2 = 0 then (1 : ℤ) else 0) := by
      intro ab hab; simp only [AB, mem_filter, mem_product, mem_range] at hab
      have h4 := sum_Ieq_four ab.1 ab.2 (by omega)
      rw [h4]
      have ea : (ab.1 : ℤ) = ((ab.1 - 1 : ℕ) : ℤ) + 1 := by omega
      have eb : (ab.2 : ℤ) = ((ab.1 - 1 : ℕ) : ℤ) + ((ab.2 - ab.1 - 1 : ℕ) : ℤ) + 2 := by omega
      have hpar : (if ab.2 % 2 = 1 then (1 : ℤ) else if ab.1 % 2 = 1 then 2 else 0) =
          (if (ab.1 - 1) % 2 = 0 ∧ (ab.2 - ab.1 - 1) % 2 = 0 then (2 : ℤ) else 0) +
          (if (ab.1 - 1) % 2 = 0 ∧ (ab.2 - ab.1 - 1) % 2 = 1 then (1 : ℤ) else 0) +
          (if (ab.1 - 1) % 2 = 1 ∧ (ab.2 - ab.1 - 1) % 2 = 0 then (1 : ℤ) else 0) := by
        split_ifs <;> omega
      rw [hpar, ea, eb]; ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hp1 : (∑ ab ∈ AB, (3 * ((ab.1 - 1 : ℕ) : ℤ) ^ 2 + 4 * ((ab.1 - 1 : ℕ) : ℤ) * ((ab.2 - ab.1 - 1 : ℕ) : ℤ) +
          ((ab.2 - ab.1 - 1 : ℕ) : ℤ) ^ 2 + 6 * ((ab.1 - 1 : ℕ) : ℤ) + 4 * ((ab.2 - ab.1 - 1 : ℕ) : ℤ) + 2)) =
        coeff n (3 * (Xz ^ 5 * Gk2 3 * G0 2) + 4 * (Xz ^ 5 * Gk 3 * Gk 2) + Xz ^ 5 * G0 3 * Gk2 2 +
          6 * (Xz ^ 5 * Gk 3 * G0 2) + 4 * (Xz ^ 5 * G0 3 * Gk 2) + 2 * (Xz ^ 5 * G0 3 * G0 2)) := by
      simp only [map_add]; repeat rw [coeff_ofNat_mul]
      simp only [G0, Gk, Gk2, coeff_S2 (by decide : 0 < 3) (by decide : 0 < 2)]
      have hR : (∑ q ∈ (range (n + 1) ×ˢ range (n + 1)).filter (fun q => 3 * q.1 + 2 * q.2 + 5 = n),
            (3 * (q.1 : ℤ) ^ 2 + 4 * (q.1 : ℤ) * (q.2 : ℤ) + (q.2 : ℤ) ^ 2 + 6 * (q.1 : ℤ) + 4 * (q.2 : ℤ) + 2)) =
          3 * (∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1), if 3 * u + 2 * v + 5 = n then (u : ℤ) ^ 2 * 1 else 0) +
          4 * (∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1), if 3 * u + 2 * v + 5 = n then (u : ℤ) * (v : ℤ) else 0) +
          (∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1), if 3 * u + 2 * v + 5 = n then (1 : ℤ) * (v : ℤ) ^ 2 else 0) +
          6 * (∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1), if 3 * u + 2 * v + 5 = n then (u : ℤ) * 1 else 0) +
          4 * (∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1), if 3 * u + 2 * v + 5 = n then (1 : ℤ) * (v : ℤ) else 0) +
          2 * (∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1), if 3 * u + 2 * v + 5 = n then (1 : ℤ) * 1 else 0) := by
        rw [Finset.sum_filter, Finset.sum_product]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _; split_ifs <;> first | (exfalso; omega) | ring
      rw [← hR]
      refine Finset.sum_nbij' (fun ab => (ab.1 - 1, ab.2 - ab.1 - 1)) (fun q => (q.1 + 1, q.1 + q.2 + 2)) ?_ ?_ ?_ ?_ ?_
      · intro ⟨a, b⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
      · intro ⟨u, v⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
      · intro ⟨a, b⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h; simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
      · intro ⟨u, v⟩ h; simp only [mem_filter, mem_product, mem_range] at h; simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
      · intro _ _; rfl
    have hp00 : (∑ ab ∈ AB, if (ab.1 - 1) % 2 = 0 ∧ (ab.2 - ab.1 - 1) % 2 = 0 then (2 : ℤ) else 0) =
        coeff n (2 * (Xz ^ 5 * G0 6 * G0 4)) := by
      rw [coeff_ofNat_mul]
      simp only [G0, G1, G2, Gk, Gk2, Gfl2]
      rw [coeff_S2 (by decide : 0 < 6) (by decide : 0 < 4), ← Finset.sum_filter]
      have hR : 2 * (∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1), if 6 * u + 4 * v + 5 = n then (1 : ℤ) * 1 else 0) =
          ∑ q ∈ (range (n + 1) ×ˢ range (n + 1)).filter (fun q => 6 * q.1 + 4 * q.2 + 5 = n), (2 : ℤ) := by
        rw [Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro u _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> first | (exfalso; omega) | ring
      rw [hR]
      refine Finset.sum_nbij' (fun ab => ((ab.1 - 1) / 2, (ab.2 - ab.1 - 1) / 2))
        (fun q => (2 * q.1 + 1, 2 * q.1 + 2 * q.2 + 2)) ?_ ?_ ?_ ?_ ?_
      · intro ⟨a, b⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
      · intro ⟨p, s⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
      · intro ⟨a, b⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h; simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
      · intro ⟨p, s⟩ h; simp only [mem_filter, mem_product, mem_range] at h; simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
      · intro _ _; rfl
    have hp01 : (∑ ab ∈ AB, if (ab.1 - 1) % 2 = 0 ∧ (ab.2 - ab.1 - 1) % 2 = 1 then (1 : ℤ) else 0) =
        coeff n (Xz ^ 7 * G0 6 * G0 4) := by
      simp only [G0, G1, G2, Gk, Gk2, Gfl2]
      rw [coeff_S2 (by decide : 0 < 6) (by decide : 0 < 4), ← Finset.sum_filter]
      have hR : (∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1), if 6 * u + 4 * v + 7 = n then (1 : ℤ) * 1 else 0) =
          ∑ q ∈ (range (n + 1) ×ˢ range (n + 1)).filter (fun q => 6 * q.1 + 4 * q.2 + 7 = n), (1 : ℤ) := by
        rw [Finset.sum_filter, Finset.sum_product]
        apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _; split_ifs <;> first | (exfalso; omega) | ring
      rw [hR]
      refine Finset.sum_nbij' (fun ab => ((ab.1 - 1) / 2, (ab.2 - ab.1 - 1) / 2))
        (fun q => (2 * q.1 + 1, 2 * q.1 + 2 * q.2 + 3)) ?_ ?_ ?_ ?_ ?_
      · intro ⟨a, b⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
      · intro ⟨p, s⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
      · intro ⟨a, b⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h; simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
      · intro ⟨p, s⟩ h; simp only [mem_filter, mem_product, mem_range] at h; simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
      · intro _ _; rfl
    have hp10 : (∑ ab ∈ AB, if (ab.1 - 1) % 2 = 1 ∧ (ab.2 - ab.1 - 1) % 2 = 0 then (1 : ℤ) else 0) =
        coeff n (Xz ^ 8 * G0 6 * G0 4) := by
      simp only [G0, G1, G2, Gk, Gk2, Gfl2]
      rw [coeff_S2 (by decide : 0 < 6) (by decide : 0 < 4), ← Finset.sum_filter]
      have hR : (∑ u ∈ range (n + 1), ∑ v ∈ range (n + 1), if 6 * u + 4 * v + 8 = n then (1 : ℤ) * 1 else 0) =
          ∑ q ∈ (range (n + 1) ×ˢ range (n + 1)).filter (fun q => 6 * q.1 + 4 * q.2 + 8 = n), (1 : ℤ) := by
        rw [Finset.sum_filter, Finset.sum_product]
        apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _; split_ifs <;> first | (exfalso; omega) | ring
      rw [hR]
      refine Finset.sum_nbij' (fun ab => ((ab.1 - 1) / 2, (ab.2 - ab.1 - 1) / 2))
        (fun q => (2 * q.1 + 2, 2 * q.1 + 2 * q.2 + 3)) ?_ ?_ ?_ ?_ ?_
      · intro ⟨a, b⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
      · intro ⟨p, s⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h ⊢; (repeat apply And.intro) <;> omega
      · intro ⟨a, b⟩ h; simp only [AB, mem_filter, mem_product, mem_range] at h; simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
      · intro ⟨p, s⟩ h; simp only [mem_filter, mem_product, mem_range] at h; simp only [Prod.mk.injEq]; (repeat apply And.intro) <;> omega
      · intro _ _; rfl
    rw [hp1, hp00, hp01, hp10]; simp only [map_add]
  -- Combine all 5 sums!
  have hmain : ((P2 n).ncard : ℤ) =
      (∑ ab ∈ AB, (2 + (((ab.2 - ab.1 + 1) * (ab.2 - ab.1) / 2 : ℕ) : ℤ) + ((ab.2 - 1 : ℕ) : ℤ))) +
      (∑ ab ∈ AB, ((ab.1 / 2 : ℕ) : ℤ)) +
      (∑ ab ∈ AB, ∑ x4 ∈ (range ab.2).filter (fun x4 => ab.1 ≤ x4), (x4 : ℤ)) +
      (∑ ab ∈ AB, ∑ x4 ∈ (range (ab.1 + ab.2 - 1)).filter (fun x4 => 2 ≤ x4),
        ((min (x4 - 1) (2 * ab.2 - 1 - x4) * (ab.1 + ab.2 - 1 - x4) : ℕ) : ℤ)) +
      (∑ ab ∈ AB, ∑ x3 ∈ (range ab.2).filter (fun x3 => 1 ≤ x3), (((ab.1 + ab.2 - x3) / 2 : ℕ) : ℤ)) := by
    rw [hcard]
    have hc : ∀ ab ∈ AB, ((Fiber2 ab.1 ab.2).card : ℤ) =
        (2 + (((ab.2 - ab.1 + 1) * (ab.2 - ab.1) / 2 : ℕ) : ℤ) + ((ab.2 - 1 : ℕ) : ℤ)) +
        ((ab.1 / 2 : ℕ) : ℤ) +
        (∑ x4 ∈ (range ab.2).filter (fun x4 => ab.1 ≤ x4), (x4 : ℤ)) +
        (∑ x4 ∈ (range (ab.1 + ab.2 - 1)).filter (fun x4 => 2 ≤ x4),
          ((min (x4 - 1) (2 * ab.2 - 1 - x4) * (ab.1 + ab.2 - 1 - x4) : ℕ) : ℤ)) +
        (∑ x3 ∈ (range ab.2).filter (fun x3 => 1 ≤ x3), (((ab.1 + ab.2 - x3) / 2 : ℕ) : ℤ)) := by
      intro ab hab; simp only [AB, mem_filter, mem_product, mem_range] at hab
      rw [Fiber2_card hab.2.1 hab.2.2.1]; simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_one]; ring
    rw [Finset.sum_congr rfl hc]
    simp only [Finset.sum_add_distrib]
  rw [hmain]
  have h4 : 4 * ((∑ ab ∈ AB, (2 + (((ab.2 - ab.1 + 1) * (ab.2 - ab.1) / 2 : ℕ) : ℤ) + ((ab.2 - 1 : ℕ) : ℤ))) +
      (∑ ab ∈ AB, ((ab.1 / 2 : ℕ) : ℤ)) +
      (∑ ab ∈ AB, ∑ x4 ∈ (range ab.2).filter (fun x4 => ab.1 ≤ x4), (x4 : ℤ)) +
      (∑ ab ∈ AB, ∑ x4 ∈ (range (ab.1 + ab.2 - 1)).filter (fun x4 => 2 ≤ x4),
        ((min (x4 - 1) (2 * ab.2 - 1 - x4) * (ab.1 + ab.2 - 1 - x4) : ℕ) : ℤ)) +
      (∑ ab ∈ AB, ∑ x3 ∈ (range ab.2).filter (fun x3 => 1 ≤ x3), (((ab.1 + ab.2 - x3) / 2 : ℕ) : ℤ))) =
      4 * (∑ ab ∈ AB, (2 + (((ab.2 - ab.1 + 1) * (ab.2 - ab.1) / 2 : ℕ) : ℤ) + ((ab.2 - 1 : ℕ) : ℤ))) +
      4 * (∑ ab ∈ AB, ((ab.1 / 2 : ℕ) : ℤ)) +
      4 * (∑ ab ∈ AB, ∑ x4 ∈ (range ab.2).filter (fun x4 => ab.1 ≤ x4), (x4 : ℤ)) +
      4 * (∑ ab ∈ AB, ∑ x4 ∈ (range (ab.1 + ab.2 - 1)).filter (fun x4 => 2 ≤ x4),
        ((min (x4 - 1) (2 * ab.2 - 1 - x4) * (ab.1 + ab.2 - 1 - x4) : ℕ) : ℤ)) +
      4 * (∑ ab ∈ AB, ∑ x3 ∈ (range ab.2).filter (fun x3 => 1 ≤ x3), (((ab.1 + ab.2 - x3) / 2 : ℕ) : ℤ)) := by ring
  rw [h4, hS_basic, hS_a2, hS_Wd3, hS_Ilt, hS_Ieq4]
  repeat rw [← coeff_ofNat_mul]
  simp only [← map_add]
  congr 1; unfold GF2_4_expr; ring

lemma GF2_4_eq : 4 * GF2 = GF2_4_expr := by
  ext n; rw [coeff_ofNat_mul]; simp only [GF2, coeff_mk]; exact P2_ncard_4 n

set_option maxHeartbeats 800000 in
lemma GF2_mul_Q : GF2 * Qpoly =
    6 * Xz ^ 5 + 12 * Xz ^ 6 + 19 * Xz ^ 7 + 29 * Xz ^ 8 + 38 * Xz ^ 9 + 44 * Xz ^ 10 +
    59 * Xz ^ 11 + 68 * Xz ^ 12 + 71 * Xz ^ 13 + 83 * Xz ^ 14 + 87 * Xz ^ 15 + 77 * Xz ^ 16 +
    81 * Xz ^ 17 + 72 * Xz ^ 18 + 54 * Xz ^ 19 + 51 * Xz ^ 20 + 42 * Xz ^ 21 + 27 * Xz ^ 22 +
    21 * Xz ^ 23 + 11 * Xz ^ 24 + 2 * Xz ^ 25 := by
  have h4ne : (4 : PowerSeries ℤ) ≠ 0 := by
    intro h; have := congrArg (PowerSeries.constantCoeff (R := ℤ)) h; rw [map_ofNat] at this; norm_num at this
  apply mul_left_cancel₀ h4ne
  rw [← mul_assoc, GF2_4_eq]; unfold GF2_4_expr
  have h2 := hG0 (by decide : 0 < 2)
  have h3 := hG0 (by decide : 0 < 3)
  have h4 := hG0 (by decide : 0 < 4)
  have h6 := hG0 (by decide : 0 < 6)
  have hk2 := hGk (by decide : 0 < 2)
  have hk3 := hGk (by decide : 0 < 3)
  have hk22 := hGk2 (by decide : 0 < 2)
  have hk23 := hGk2 (by decide : 0 < 3)
  have h22 := hG2 (by decide : 0 < 2)
  -- Helper Q-products for each distinct denominator structure occurring in GF2_4_expr!
  have q_3_2 : G0 3 * G0 2 * Qpoly =
      (1 - Xz) ^ 3 * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6) := by
    calc _ = (G0 3 * (1 - Xz ^ 3)) * (G0 2 * (1 - Xz ^ 2)) *
            ((1 - Xz) ^ 3 * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6)) := by unfold Qpoly; ring
      _ = _ := by rw [h3, h2]; ring
  have q_6_3_2 : G0 6 * G0 3 * G0 2 * Qpoly =
      (1 - Xz) ^ 2 * (1 + Xz) ^ 2 * (1 + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 2 * (1 + Xz ^ 3 + Xz ^ 6) := by
    calc _ = (G0 6 * (1 - Xz ^ 6)) * (G0 3 * (1 - Xz ^ 3)) * (G0 2 * (1 - Xz ^ 2)) *
            ((1 - Xz) ^ 2 * (1 + Xz) ^ 2 * (1 + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 2 * (1 + Xz ^ 3 + Xz ^ 6)) := by unfold Qpoly; ring
      _ = _ := by rw [h6, h3, h2]; ring
  have q_3_g22 : G0 3 * G2 2 * Qpoly =
      (1 - Xz) * (1 + Xz) * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6) := by
    calc _ = (G0 3 * (1 - Xz ^ 3)) * (G2 2 * (1 - Xz ^ 2) ^ 3) *
            ((1 - Xz) * (1 + Xz) * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6)) := by unfold Qpoly; ring
      _ = _ := by rw [h3, h22]; ring
  have q_k3_2 : Gk 3 * G0 2 * Qpoly =
      Xz ^ 3 * ((1 - Xz) ^ 2 * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 2 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (Gk 3 * (1 - Xz ^ 3) ^ 2) * (G0 2 * (1 - Xz ^ 2)) *
            ((1 - Xz) ^ 2 * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 2 * (1 + Xz ^ 3 + Xz ^ 6)) := by unfold Qpoly; ring
      _ = _ := by rw [hk3, h2]; ring
  have q_3_k2 : G0 3 * Gk 2 * Qpoly =
      Xz ^ 2 * ((1 - Xz) ^ 2 * (1 + Xz) ^ 2 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (G0 3 * (1 - Xz ^ 3)) * (Gk 2 * (1 - Xz ^ 2) ^ 2) *
            ((1 - Xz) ^ 2 * (1 + Xz) ^ 2 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6)) := by unfold Qpoly; ring
      _ = _ := by rw [h3, hk2]; ring
  have q_k3_2_2 : Gk 3 * G0 2 * G0 2 * Qpoly =
      Xz ^ 3 * ((1 - Xz) * (1 + Xz) ^ 2 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 2 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (Gk 3 * (1 - Xz ^ 3) ^ 2) * (G0 2 * (1 - Xz ^ 2)) * (G0 2 * (1 - Xz ^ 2)) *
            ((1 - Xz) * (1 + Xz) ^ 2 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 2 * (1 + Xz ^ 3 + Xz ^ 6)) := by unfold Qpoly; ring
      _ = _ := by rw [hk3, h2]; ring
  have q_3_k2_2 : G0 3 * Gk 2 * G0 2 * Qpoly =
      Xz ^ 2 * ((1 - Xz) * (1 + Xz) * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (G0 3 * (1 - Xz ^ 3)) * (Gk 2 * (1 - Xz ^ 2) ^ 2) * (G0 2 * (1 - Xz ^ 2)) *
            ((1 - Xz) * (1 + Xz) * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6)) := by unfold Qpoly; ring
      _ = _ := by rw [h3, hk2, h2]; ring
  have q_3_2_2 : G0 3 * G0 2 * G0 2 * Qpoly =
      (1 - Xz) ^ 2 * (1 + Xz) ^ 2 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6) := by
    calc _ = (G0 3 * (1 - Xz ^ 3)) * (G0 2 * (1 - Xz ^ 2)) * (G0 2 * (1 - Xz ^ 2)) *
            ((1 - Xz) ^ 2 * (1 + Xz) ^ 2 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6)) := by unfold Qpoly; ring
      _ = _ := by rw [h3, h2]; ring
  have q_k23_2_2 : Gk2 3 * G0 2 * G0 2 * Qpoly =
      Xz ^ 3 * (1 + Xz ^ 3) * ((1 + Xz) ^ 2 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (Gk2 3 * (1 - Xz ^ 3) ^ 3) * (G0 2 * (1 - Xz ^ 2)) * (G0 2 * (1 - Xz ^ 2)) *
            ((1 + Xz) ^ 2 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) * (1 + Xz ^ 3 + Xz ^ 6)) := by unfold Qpoly; ring
      _ = _ := by rw [hk23, h2]; ring
  have q_k3_k2_2 : Gk 3 * Gk 2 * G0 2 * Qpoly =
      Xz ^ 5 * ((1 + Xz) * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 2 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (Gk 3 * (1 - Xz ^ 3) ^ 2) * (Gk 2 * (1 - Xz ^ 2) ^ 2) * (G0 2 * (1 - Xz ^ 2)) *
            ((1 + Xz) * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 2 * (1 + Xz ^ 3 + Xz ^ 6)) := by unfold Qpoly; ring
      _ = _ := by rw [hk3, hk2, h2]; ring
  have q_3_k2_k2 : G0 3 * Gk 2 * Gk 2 * Qpoly =
      Xz ^ 4 * ((1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (G0 3 * (1 - Xz ^ 3)) * (Gk 2 * (1 - Xz ^ 2) ^ 2) * (Gk 2 * (1 - Xz ^ 2) ^ 2) *
            ((1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6)) := by unfold Qpoly; ring
      _ = _ := by rw [h3, hk2]; ring
  have q_k23_3_2 : Gk2 3 * G0 3 * G0 2 * Qpoly =
      Xz ^ 3 * (1 + Xz ^ 3) * ((1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (Gk2 3 * (1 - Xz ^ 3) ^ 3) * (G0 3 * (1 - Xz ^ 3)) * (G0 2 * (1 - Xz ^ 2)) *
            ((1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz ^ 3 + Xz ^ 6)) := by unfold Qpoly; ring
      _ = _ := by rw [hk23, h3, h2]; ring
  have q_k3_k3_2 : Gk 3 * Gk 3 * G0 2 * Qpoly =
      Xz ^ 6 * ((1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (Gk 3 * (1 - Xz ^ 3) ^ 2) * (Gk 3 * (1 - Xz ^ 3) ^ 2) * (G0 2 * (1 - Xz ^ 2)) *
            ((1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz ^ 3 + Xz ^ 6)) := by unfold Qpoly; ring
      _ = _ := by rw [hk3, h2]; ring
  have q_k3_3_k2 : Gk 3 * G0 3 * Gk 2 * Qpoly =
      Xz ^ 5 * ((1 + Xz) ^ 2 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (Gk 3 * (1 - Xz ^ 3) ^ 2) * (G0 3 * (1 - Xz ^ 3)) * (Gk 2 * (1 - Xz ^ 2) ^ 2) *
            ((1 + Xz) ^ 2 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) * (1 + Xz ^ 3 + Xz ^ 6)) := by unfold Qpoly; ring
      _ = _ := by rw [hk3, h3, hk2]; ring
  have q_k3_3_2 : Gk 3 * G0 3 * G0 2 * Qpoly =
      Xz ^ 3 * ((1 - Xz) * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (Gk 3 * (1 - Xz ^ 3) ^ 2) * (G0 3 * (1 - Xz ^ 3)) * (G0 2 * (1 - Xz ^ 2)) *
            ((1 - Xz) * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) * (1 + Xz ^ 3 + Xz ^ 6)) := by unfold Qpoly; ring
      _ = _ := by rw [hk3, h3, h2]; ring
  have q_3_3_k2 : G0 3 * G0 3 * Gk 2 * Qpoly =
      Xz ^ 2 * ((1 - Xz) * (1 + Xz) ^ 2 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 2 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (G0 3 * (1 - Xz ^ 3)) * (G0 3 * (1 - Xz ^ 3)) * (Gk 2 * (1 - Xz ^ 2) ^ 2) *
            ((1 - Xz) * (1 + Xz) ^ 2 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 2 * (1 + Xz ^ 3 + Xz ^ 6)) := by unfold Qpoly; ring
      _ = _ := by rw [h3, hk2]; ring
  have q_3_3_2 : G0 3 * G0 3 * G0 2 * Qpoly =
      (1 - Xz) ^ 2 * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 2 * (1 + Xz ^ 3 + Xz ^ 6) := by
    calc _ = (G0 3 * (1 - Xz ^ 3)) * (G0 3 * (1 - Xz ^ 3)) * (G0 2 * (1 - Xz ^ 2)) *
            ((1 - Xz) ^ 2 * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 2 * (1 + Xz ^ 3 + Xz ^ 6)) := by unfold Qpoly; ring
      _ = _ := by rw [h3, h2]; ring
  have q_k23_2 : Gk2 3 * G0 2 * Qpoly =
      Xz ^ 3 * (1 + Xz ^ 3) * ((1 - Xz) * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (Gk2 3 * (1 - Xz ^ 3) ^ 3) * (G0 2 * (1 - Xz ^ 2)) *
            ((1 - Xz) * (1 + Xz) ^ 3 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) * (1 + Xz ^ 3 + Xz ^ 6)) := by unfold Qpoly; ring
      _ = _ := by rw [hk23, h2]; ring
  have q_k3_k2 : Gk 3 * Gk 2 * Qpoly =
      Xz ^ 5 * ((1 - Xz) * (1 + Xz) ^ 2 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 2 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (Gk 3 * (1 - Xz ^ 3) ^ 2) * (Gk 2 * (1 - Xz ^ 2) ^ 2) *
            ((1 - Xz) * (1 + Xz) ^ 2 * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 2 * (1 + Xz ^ 3 + Xz ^ 6)) := by unfold Qpoly; ring
      _ = _ := by rw [hk3, hk2]; ring
  have q_3_k22 : G0 3 * Gk2 2 * Qpoly =
      Xz ^ 2 * (1 + Xz ^ 2) * ((1 - Xz) * (1 + Xz) * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6)) := by
    calc _ = (G0 3 * (1 - Xz ^ 3)) * (Gk2 2 * (1 - Xz ^ 2) ^ 3) *
            ((1 - Xz) * (1 + Xz) * (1 + Xz ^ 2) * (1 - Xz + Xz ^ 2) * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6)) := by unfold Qpoly; ring
      _ = _ := by rw [h3, hk22]; ring
  have q_6_4 : G0 6 * G0 4 * Qpoly =
      (1 - Xz) ^ 3 * (1 + Xz) ^ 2 * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6) := by
    calc _ = (G0 6 * (1 - Xz ^ 6)) * (G0 4 * (1 - Xz ^ 4)) *
            ((1 - Xz) ^ 3 * (1 + Xz) ^ 2 * (1 + Xz + Xz ^ 2) ^ 3 * (1 + Xz ^ 3 + Xz ^ 6)) := by unfold Qpoly; ring
      _ = _ := by rw [h6, h4]; ring
  calc _ = 14 * Xz ^ 5 * (G0 3 * G0 2 * Qpoly) +
        4 * Xz ^ 8 * (G0 6 * G0 3 * G0 2 * Qpoly) +
        4 * Xz ^ 5 * (G0 3 * G2 2 * Qpoly) +
        10 * Xz ^ 5 * (Gk 3 * G0 2 * Qpoly) +
        8 * Xz ^ 5 * (G0 3 * Gk 2 * Qpoly) +
        8 * Xz ^ 5 * (Gk 3 * G0 2 * G0 2 * Qpoly) +
        8 * Xz ^ 5 * (G0 3 * Gk 2 * G0 2 * Qpoly) +
        4 * Xz ^ 5 * (G0 3 * G0 2 * G0 2 * Qpoly) +
        4 * Xz ^ 5 * (Gk2 3 * G0 2 * G0 2 * Qpoly) +
        8 * Xz ^ 5 * (Gk 3 * Gk 2 * G0 2 * Qpoly) +
        4 * Xz ^ 5 * (G0 3 * Gk 2 * Gk 2 * Qpoly) +
        (4 * Xz ^ 11 + 4 * Xz ^ 8) * (Gk2 3 * G0 3 * G0 2 * Qpoly) +
        8 * Xz ^ 11 * (Gk 3 * Gk 3 * G0 2 * Qpoly) +
        (4 * Xz ^ 11 + 4 * Xz ^ 8) * (Gk 3 * G0 3 * Gk 2 * Qpoly) +
        (28 * Xz ^ 11 + 12 * Xz ^ 8) * (Gk 3 * G0 3 * G0 2 * Qpoly) +
        (4 * Xz ^ 11 + 4 * Xz ^ 8) * (G0 3 * G0 3 * Gk 2 * Qpoly) +
        (16 * Xz ^ 11 + 8 * Xz ^ 8) * (G0 3 * G0 3 * G0 2 * Qpoly) +
        3 * Xz ^ 5 * (Gk2 3 * G0 2 * Qpoly) +
        4 * Xz ^ 5 * (Gk 3 * Gk 2 * Qpoly) +
        Xz ^ 5 * (G0 3 * Gk2 2 * Qpoly) +
        (2 * Xz ^ 5 + Xz ^ 7 + Xz ^ 8) * (G0 6 * G0 4 * Qpoly) := by ring
    _ = _ := by
      rw [q_3_2, q_6_3_2, q_3_g22, q_k3_2, q_3_k2, q_k3_2_2, q_3_k2_2, q_3_2_2, q_k23_2_2, q_k3_k2_2]
      rw [q_3_k2_k2, q_k23_3_2, q_k3_k3_2, q_k3_3_k2, q_k3_3_2, q_3_3_k2, q_3_3_2, q_k23_2, q_k3_k2, q_3_k22, q_6_4]
      ring

/-! ### Section 10: Final Assembly -/

set_option maxHeartbeats 800000 in
theorem final :
    (PowerSeries.mk fun n : ℕ => ((Bset n).ncard : ℤ)) * Qpoly =
      (1 + 3 * Xz + 6 * Xz ^ 2 + 11 * Xz ^ 3 + 23 * Xz ^ 4 + 49 * Xz ^ 5 + 96 * Xz ^ 6 +
        169 * Xz ^ 7 + 268 * Xz ^ 8 + 381 * Xz ^ 9 + 495 * Xz ^ 10 + 609 * Xz ^ 11 +
        685 * Xz ^ 12 + 724 * Xz ^ 13 + 741 * Xz ^ 14 + 704 * Xz ^ 15 + 625 * Xz ^ 16 +
        538 * Xz ^ 17 + 416 * Xz ^ 18 + 288 * Xz ^ 19 + 185 * Xz ^ 20 + 98 * Xz ^ 21 +
        35 * Xz ^ 22 + 8 * Xz ^ 23 - 4 * Xz ^ 24 - 6 * Xz ^ 25 - 2 * Xz ^ 26) := by
  have hsum : (PowerSeries.mk fun n : ℕ => ((Bset n).ncard : ℤ)) =
      GF6 + GF5 + GF4 + GF3 + GF1 + GF2 + GF0 := by
    ext n
    simp only [GF6, GF5, GF4, GF3, GF1, GF2, GF0, map_add, coeff_mk]
    exact_mod_cast Bset_ncard_split n
  rw [hsum]
  calc (GF6 + GF5 + GF4 + GF3 + GF1 + GF2 + GF0) * Qpoly
      = GF6 * Qpoly + GF5 * Qpoly + GF4 * Qpoly + GF3 * Qpoly + GF1 * Qpoly + GF2 * Qpoly + GF0 * Qpoly := by ring
    _ = _ := by
      rw [GF6_mul_Q, GF5_mul_Q, GF4_mul_Q, GF3_mul_Q, GF1_mul_Q, GF2_mul_Q, GF0_mul_Q]
      ring

end A52H2

theorem OMA.solution : OMA.R_oeis_a052281_R1.H2 := by
  unfold OMA.R_oeis_a052281_R1.H2
  exact A52H2.final
