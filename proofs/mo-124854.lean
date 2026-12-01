import OMAStatements.S_mo_124854
import Mathlib

open MeasureTheory

/-- A zigzag ladder: `m = 2`, `n = 12`, rails with steps `(4/5, ±3/5)`, rungs `(0, 1)`. Its convex hull contains the
rectangle `[4/5, 8] × [0, 8/5]` of area `288/25 > 11`, while the hull of the straight grid lies in `[0, 1] × [0, 11]`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_124854.main) := by
  intro h
  let f : Fin 2 × Fin 12 → ℝ × ℝ := fun p =>
    (((p.2 : ℕ) : ℝ) * (4 / 5), (if (p.2 : ℕ) % 2 = 1 then (3 / 5 : ℝ) else 0) + ((p.1 : ℕ) : ℝ))
  have hf : OMA.S_mo_124854.IsUnitEmbedding f := by
    intro p q hadj
    dsimp only [f]
    rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · have e1 : ((q.2 : ℕ) : ℝ) = ((p.2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2.symm
      rw [h1, e1]
      rcases Nat.mod_two_eq_zero_or_one (p.2 : ℕ) with hp | hp
      · rw [if_neg (by omega), if_pos (by omega)]
        ring
      · rw [if_pos hp, if_neg (by omega)]
        ring
    · have e1 : ((p.2 : ℕ) : ℝ) = ((q.2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2.symm
      rw [h1, e1]
      rcases Nat.mod_two_eq_zero_or_one (q.2 : ℕ) with hq | hq
      · rw [if_pos (by omega), if_neg (by omega)]
        ring
      · rw [if_neg (by omega), if_pos hq]
        ring
    · have e1 : ((q.1 : ℕ) : ℝ) = ((p.1 : ℕ) : ℝ) + 1 := by exact_mod_cast h2.symm
      rw [h1, e1]
      ring
    · have e1 : ((p.1 : ℕ) : ℝ) = ((q.1 : ℕ) : ℝ) + 1 := by exact_mod_cast h2.symm
      rw [h1, e1]
      ring
  have hmain := h 2 12 (by norm_num) (by norm_num) f hf
  have hcan : convexHull ℝ (Set.range (OMA.S_mo_124854.canonical 2 12)) ⊆
      Set.Icc ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (11 : ℝ)) := by
    apply convexHull_min _ (convex_Icc _ _)
    rintro _ ⟨p, rfl⟩
    simp only [OMA.S_mo_124854.canonical, Set.mem_Icc, Prod.mk_le_mk]
    have h1 : (p.1 : ℕ) ≤ 1 := by have := p.1.isLt; omega
    have h2 : (p.2 : ℕ) ≤ 11 := by have := p.2.isLt; omega
    refine ⟨⟨by positivity, by positivity⟩, ?_, ?_⟩
    · exact_mod_cast h1
    · exact_mod_cast h2
  have pt : ∀ (i j : ℕ) (hi : i < 2) (hj : j < 12),
      (((j : ℝ) * (4 / 5), (if j % 2 = 1 then (3 / 5 : ℝ) else 0) + (i : ℝ)) : ℝ × ℝ) ∈
        convexHull ℝ (Set.range f) :=
    fun i j hi hj => subset_convexHull ℝ _ ⟨(⟨i, hi⟩, ⟨j, hj⟩), rfl⟩
  have p00 : ((0 : ℝ), (0 : ℝ)) ∈ convexHull ℝ (Set.range f) := by
    have e : ((0 : ℝ), (0 : ℝ)) =
        (((0 : ℕ) : ℝ) * (4 / 5), (if 0 % 2 = 1 then (3 / 5 : ℝ) else 0) + ((0 : ℕ) : ℝ)) := by norm_num
    rw [e]; exact pt 0 0 (by norm_num) (by norm_num)
  have p02 : ((8 / 5 : ℝ), (0 : ℝ)) ∈ convexHull ℝ (Set.range f) := by
    have e : ((8 / 5 : ℝ), (0 : ℝ)) =
        (((2 : ℕ) : ℝ) * (4 / 5), (if 2 % 2 = 1 then (3 / 5 : ℝ) else 0) + ((0 : ℕ) : ℝ)) := by norm_num
    rw [e]; exact pt 0 2 (by norm_num) (by norm_num)
  have p010 : ((8 : ℝ), (0 : ℝ)) ∈ convexHull ℝ (Set.range f) := by
    have e : ((8 : ℝ), (0 : ℝ)) =
        (((10 : ℕ) : ℝ) * (4 / 5), (if 10 % 2 = 1 then (3 / 5 : ℝ) else 0) + ((0 : ℕ) : ℝ)) := by norm_num
    rw [e]; exact pt 0 10 (by norm_num) (by norm_num)
  have p11 : ((4 / 5 : ℝ), (8 / 5 : ℝ)) ∈ convexHull ℝ (Set.range f) := by
    have e : ((4 / 5 : ℝ), (8 / 5 : ℝ)) =
        (((1 : ℕ) : ℝ) * (4 / 5), (if 1 % 2 = 1 then (3 / 5 : ℝ) else 0) + ((1 : ℕ) : ℝ)) := by norm_num
    rw [e]; exact pt 1 1 (by norm_num) (by norm_num)
  have p19 : ((36 / 5 : ℝ), (8 / 5 : ℝ)) ∈ convexHull ℝ (Set.range f) := by
    have e : ((36 / 5 : ℝ), (8 / 5 : ℝ)) =
        (((9 : ℕ) : ℝ) * (4 / 5), (if 9 % 2 = 1 then (3 / 5 : ℝ) else 0) + ((1 : ℕ) : ℝ)) := by norm_num
    rw [e]; exact pt 1 9 (by norm_num) (by norm_num)
  have p111 : ((44 / 5 : ℝ), (8 / 5 : ℝ)) ∈ convexHull ℝ (Set.range f) := by
    have e : ((44 / 5 : ℝ), (8 / 5 : ℝ)) =
        (((11 : ℕ) : ℝ) * (4 / 5), (if 11 % 2 = 1 then (3 / 5 : ℝ) else 0) + ((1 : ℕ) : ℝ)) := by norm_num
    rw [e]; exact pt 1 11 (by norm_num) (by norm_num)
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have c1 : ((4 / 5 : ℝ), (0 : ℝ)) ∈ convexHull ℝ (Set.range f) := by
    have hmid := (convex_convexHull ℝ (Set.range f)) p00 p02 hhalf hhalf hsum
    have e : ((4 / 5 : ℝ), (0 : ℝ)) = (1 / 2 : ℝ) • ((0 : ℝ), (0 : ℝ)) + (1 / 2 : ℝ) • ((8 / 5 : ℝ), (0 : ℝ)) := by
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
      constructor <;> norm_num
    rw [e]; exact hmid
  have c4 : ((8 : ℝ), (8 / 5 : ℝ)) ∈ convexHull ℝ (Set.range f) := by
    have hmid := (convex_convexHull ℝ (Set.range f)) p19 p111 hhalf hhalf hsum
    have e : ((8 : ℝ), (8 / 5 : ℝ)) =
        (1 / 2 : ℝ) • ((36 / 5 : ℝ), (8 / 5 : ℝ)) + (1 / 2 : ℝ) • ((44 / 5 : ℝ), (8 / 5 : ℝ)) := by
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
      constructor <;> norm_num
    rw [e]; exact hmid
  have hrect : Set.Icc ((4 / 5 : ℝ), (0 : ℝ)) ((8 : ℝ), (8 / 5 : ℝ)) ⊆ convexHull ℝ (Set.range f) := by
    have hprod : Set.Icc ((4 / 5 : ℝ), (0 : ℝ)) ((8 : ℝ), (8 / 5 : ℝ)) =
        convexHull ℝ (({4 / 5, 8} : Set ℝ) ×ˢ ({0, 8 / 5} : Set ℝ)) := by
      rw [convexHull_prod, convexHull_pair, convexHull_pair, segment_eq_Icc (by norm_num),
        segment_eq_Icc (by norm_num), Set.Icc_prod_Icc]
    rw [hprod]
    apply convexHull_min _ (convex_convexHull ℝ _)
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact c1
    · exact p11
    · exact p010
    · exact c4
  have hchain : volume (Set.Icc ((4 / 5 : ℝ), (0 : ℝ)) ((8 : ℝ), (8 / 5 : ℝ))) ≤
      volume (Set.Icc ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (11 : ℝ))) :=
    (measure_mono hrect).trans (hmain.trans (measure_mono hcan))
  rw [← Set.Icc_prod_Icc, ← Set.Icc_prod_Icc, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hchain
  norm_num at hchain
