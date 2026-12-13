import OMAStatements.S_mo_32857

open Set Filter Topology Manifold MeasureTheory OMA.S_mo_32857
open scoped Manifold ContDiff RealInnerProductSpace ENNReal MeasureTheory

noncomputable section

/- The two pieces lie in perpendicular coordinate planes. Their normal disks
stay on their respective sides of the plane x = 0, while the pieces approach
each other at the origin. -/
namespace Patches

def a (j : Fin 3) : E 2 →L[ℝ] E 3 :=
  (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single j 1)

def take : E 3 →L[ℝ] E 2 :=
  (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 0 1) +
    ((EuclideanSpace.proj 1 + EuclideanSpace.proj 2 : E 3 →L[ℝ] ℝ)).smulRight
      (EuclideanSpace.single 1 1)

theorem a_apply (j : Fin 3) (x : E 2) (i : Fin 3) :
    a j x i = (if i = 0 then x 0 else 0) + (if i = j then x 1 else 0) := by
  change x 0 * _ + x 1 * _ = _
  simp [PiLp.single_apply, mul_ite]

theorem take_a {j : Fin 3} (hj : j ≠ 0) (x : E 2) : take (a j x) = x := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change a j x 0 * _ + (a j x 1 + a j x 2) * _ = x 0
    simp [a_apply, Ne.symm hj]
  · change a j x 0 * _ + (a j x 1 + a j x 2) * _ = x 1
    fin_cases j <;> simp_all [a_apply]

def U : TopologicalSpace.Opens (E 2) := ⟨
  {x | x 0 ≠ 0} ∩ ({x | ‖x‖ < 2} : Set (E 2)),
  (isOpen_ne_fun (EuclideanSpace.proj 0).continuous continuous_const).inter
    (isOpen_lt continuous_norm continuous_const)⟩

def side (x : E 2) : Fin 3 := if x 0 < 0 then 1 else 2
def missing (x : E 2) : Fin 3 := if side x = 1 then 2 else 1
def F (x : E 2) : E 3 := a (side x) x
def f (x : U) : E 3 := F x

theorem near_side (p : U) : ∀ᶠ x in 𝓝 (p : E 2), side x = side p := by
  have hp : (p : E 2) 0 ≠ 0 := p.prop.1
  rcases lt_or_gt_of_ne hp with h | h
  · filter_upwards [IsOpen.mem_nhds (isOpen_lt (EuclideanSpace.proj 0).continuous
      continuous_const) h] with x hx
    change x 0 < 0 at hx
    simp [side, hx, h]
  · filter_upwards [IsOpen.mem_nhds (isOpen_lt continuous_const
      (EuclideanSpace.proj 0).continuous) h] with x hx
    change 0 < x 0 at hx
    simp [side, not_lt_of_gt hx, not_lt_of_gt h]

theorem F_near (p : U) : F =ᶠ[𝓝 (p : E 2)] a (side p) := by
  filter_upwards [near_side p] with x hx
  simp [F, hx]

theorem f_smooth : ContMDiff (I 2) (I 3) ∞ f := by
  intro p
  change ContMDiffAt (I 2) (I 3) ∞ (fun x : U => F x) p
  rw [contMDiffAt_subtype_iff]
  exact (a (side p)).contMDiff.contMDiffAt.congr_of_eventuallyEq (F_near p)

theorem derivative (p : U) : mfderiv (I 2) (I 3) f p = a (side p) := by
  apply HasMFDerivAt.mfderiv
  refine ⟨f_smooth.continuous.continuousAt, ?_⟩
  simp only [I, ModelWithCorners.range_eq_univ]
  have h : ((extChartAt (I 2) p) p) = (p : E 2) := by rfl
  rw [h]
  apply HasFDerivAt.hasFDerivWithinAt
  apply (a (side p)).hasFDerivAt.congr_of_eventuallyEq
  have he := U.chartAt_subtype_val_symm_eventuallyEq (H := E 2) (x := p)
  filter_upwards [F_near p, he] with x hx hU
  change F (↑((chartAt (E 2) p).symm x) : E 2) = _
  change x = (↑((chartAt (E 2) p).symm x) : E 2) at hU
  rw [← hU, hx]

theorem side_ne_zero (x : E 2) : side x ≠ 0 := by
  unfold side
  split <;> decide

theorem f_embedding : IsEmbedding f := by
  have hcomp : take ∘ f = (Subtype.val : U → E 2) := by
    funext x
    exact take_a (side_ne_zero x) x
  have hembed : IsEmbedding (take ∘ f) := hcomp ▸ IsEmbedding.subtypeVal
  exact IsEmbedding.of_comp f_smooth.continuous take.continuous hembed

theorem f_injective_derivative (p : U) :
    Function.Injective (mfderiv (I 2) (I 3) f p) := by
  rw [derivative]
  exact (show Function.LeftInverse take (a (side p)) from take_a (side_ne_zero p)).injective

theorem side_cases (x : E 2) : side x = 1 ∨ side x = 2 := by
  unfold side
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem f_zero (p : U) : f p 0 = (p : E 2) 0 := by
  simp [f, F, a_apply, Ne.symm (side_ne_zero p)]

theorem normal_coords (p : U) (v : E 3) :
    v ∈ normal (d := 2) f p ↔ v 0 = 0 ∧ v (side p) = 0 := by
  rw [normal, derivative, Submodule.mem_orthogonal']
  have h0 : a (side p) (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
    apply PiLp.ext
    intro i
    simp [a_apply, PiLp.single_apply]
  have h1 : a (side p) (EuclideanSpace.single 1 1) = EuclideanSpace.single (side p) 1 := by
    apply PiLp.ext
    intro i
    simp [a_apply, PiLp.single_apply]
  constructor
  · intro hn
    refine ⟨?_, ?_⟩
    · simpa [EuclideanSpace.inner_single_right] using hn _ ⟨_, h0⟩
    · simpa [EuclideanSpace.inner_single_right] using hn _ ⟨_, h1⟩
  · rintro ⟨hz, hs⟩ w ⟨u, rfl⟩
    change E 2 at u
    change inner ℝ v (a (side p) u) = 0
    rcases side_cases p with h | h
    · have ha : a 1 u 2 = 0 := by simp [a_apply]
      simp_all [PiLp.inner_apply, Fin.sum_univ_three]
    · have ha : a 2 u 1 = 0 := by simp [a_apply]
      simp_all [PiLp.inner_apply, Fin.sum_univ_three]

theorem f_tubular (r : ℝ) : Tubular (d := 2) f r := by
  rintro ⟨p, v⟩ ⟨hv, _⟩ ⟨q, w⟩ ⟨hw, _⟩ he
  obtain ⟨hv0, hvj⟩ := (normal_coords p v).1 hv
  obtain ⟨hw0, hwj⟩ := (normal_coords q w).1 hw
  change f p + v = f q + w at he
  have hx := congrArg (fun x : E 3 => x 0) he
  change f p 0 + v 0 = f q 0 + w 0 at hx
  rw [hv0, hw0, add_zero, add_zero, f_zero, f_zero] at hx
  have hs : side (p : E 2) = side q := by simp [side, hx]
  have hy := congrArg (fun x : E 3 => x (side p)) he
  change f p (side p) + v (side p) = f q (side p) + w (side p) at hy
  have f_side (u : U) : f u (side u) = (u : E 2) 1 := by
    simp [f, F, a_apply, side_ne_zero]
  rw [hvj, add_zero, f_side, hs, hwj, add_zero, f_side] at hy
  have hpq : p = q := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    fin_cases i
    · exact hx
    · exact hy
  subst q
  exact Prod.ext rfl (add_left_cancel he)

theorem f_finite : μH[2] (Set.range f) ≠ (⊤ : ℝ≥0∞) := by
  let K : Set (E 2) := Metric.closedBall 0 2
  have hK : μH[2] K < (⊤ : ℝ≥0∞) := by
    have hcard : (Module.finrank ℝ (E 2) : ℝ) = 2 := by
      simp [E]
    rw [← hcard]
    exact (isCompact_closedBall _ _).measure_lt_top
  have hfinite (j : Fin 3) : μH[2] (a j '' K) < (⊤ : ℝ≥0∞) := by
    refine lt_of_le_of_lt ((a j).lipschitz.hausdorffMeasure_image_le (by norm_num) K) ?_
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.coe_ne_top) hK
  have hsub : Set.range f ⊆ a 1 '' K ∪ a 2 '' K := by
    rintro _ ⟨p, rfl⟩
    have hp : (p : E 2) ∈ K := by simpa [K, Metric.mem_closedBall, dist_zero_right] using p.prop.2.le
    rcases side_cases p with h | h
    · exact Or.inl ⟨p, hp, by simp [f, F, h]⟩
    · exact Or.inr ⟨p, hp, by simp [f, F, h]⟩
  exact ne_of_lt (calc
    μH[2] (Set.range f) ≤ μH[2] (a 1 '' K ∪ a 2 '' K) := measure_mono hsub
    _ ≤ μH[2] (a 1 '' K) + μH[2] (a 2 '' K) := measure_union_le _ _
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨hfinite 1, hfinite 2⟩)

def B₀ (p : U) (_ : Fin 1) : E 3 := EuclideanSpace.single (missing p) 1

theorem B₀_continuous : Continuous B₀ := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hnear : ∀ᶠ q : U in 𝓝 p, side (q : E 2) = side p :=
    continuous_subtype_val.continuousAt.eventually (near_side p)
  refine (show ContinuousAt (fun _ : U => B₀ p) p from continuousAt_const).congr ?_
  filter_upwards [hnear] with q hq
  have hk : missing (q : E 2) = missing p := by simp only [missing, hq]
  funext i
  change EuclideanSpace.single (missing (p : E 2)) (1 : ℝ) =
    EuclideanSpace.single (missing (q : E 2)) 1
  rw [hk]

theorem B₀_frame : Frame (d := 2) f B₀ := by
  intro p
  have hmiss : missing (p : E 2) ≠ 0 ∧ missing (p : E 2) ≠ side p := by
    rcases side_cases p with h | h <;> simp [missing, h]
  refine ⟨?_, ?_⟩
  · change Orthonormal ℝ (B₀ p : Fin 1 → E 3)
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim _ _
    simp [B₀, hij]
  · have hrange : Set.range (B₀ p) = {EuclideanSpace.single (missing (p : E 2)) 1} := by
      simp [B₀]
    rw [hrange]
    ext v
    rw [Submodule.mem_span_singleton, normal_coords]
    constructor
    · rintro ⟨c, rfl⟩
      simp [Ne.symm hmiss.1, Ne.symm hmiss.2]
    · rintro ⟨h0, hj⟩
      refine ⟨v (missing p), ?_⟩
      apply PiLp.ext
      intro i
      by_cases hp : (p : E 2) 0 < 0
      · simp [side, hp] at hj
        simp [missing, side, hp]
        fin_cases i <;> simp [h0, hj]
      · simp [side, hp] at hj
        simp [missing, side, hp]
        fin_cases i <;> simp [h0, hj]

theorem a_single_zero (j : Fin 3) (t : ℝ) :
    a j (EuclideanSpace.single 0 t) = EuclideanSpace.single 0 t := by
  apply PiLp.ext
  intro i
  simp [a_apply, PiLp.single_apply]

theorem frame_dist_sq {B : U → Fin 1 → E 3} (hB : Frame (d := 2) f B)
    {p q : U} (hp : side (p : E 2) = 1) (hq : side (q : E 2) = 2) :
    (∑ i, ‖B p i - B q i‖ ^ 2) = 2 := by
  rw [Fin.sum_univ_one, norm_sub_sq_real]
  have hmem (x : U) : B x 0 ∈ normal (d := 2) f x := by
    rw [← (hB x).2]
    exact Submodule.subset_span (Set.mem_range_self 0)
  obtain ⟨hp0, hp1⟩ := (normal_coords p (B p 0)).1 (hmem p)
  obtain ⟨hq0, hq2⟩ := (normal_coords q (B q 0)).1 (hmem q)
  rw [hp] at hp1
  rw [hq] at hq2
  have horth : inner ℝ (B p 0) (B q 0) = 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three, hp0, hp1, hq2]
  rw [(hB p).1.norm_eq_one 0, (hB q).1.norm_eq_one 0, horth]
  norm_num

theorem no_frame {B : U → Fin 1 → E 3} (hB : Frame (d := 2) f B)
    {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ p q, (∑ i, ‖B p i - B q i‖ ^ 2) ≤ L ^ 2 * ‖f p - f q‖ ^ 2) : False := by
  let δ : ℝ := 1 / (4 * (L + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδeq : 4 * δ * (L + 1) = 1 := by
    have hl : L + 1 ≠ 0 := by linarith
    dsimp [δ]
    field_simp
  have hδsmall : δ < 2 := by nlinarith [mul_nonneg hδ.le hL]
  let p : U := ⟨EuclideanSpace.single 0 (-δ),
    ⟨by simpa using (neg_ne_zero.mpr hδ.ne'), by simpa [abs_of_pos hδ] using hδsmall⟩⟩
  let q : U := ⟨EuclideanSpace.single 0 δ,
    ⟨by simpa using hδ.ne', by simpa [abs_of_pos hδ] using hδsmall⟩⟩
  have hp : side (p : E 2) = 1 := by simp [p, side, hδ]
  have hq : side (q : E 2) = 2 := by simp [q, side, hδ.le]
  have hdist : ‖f p - f q‖ = 2 * δ := by
    change ‖a (side p) (EuclideanSpace.single 0 (-δ)) -
      a (side q) (EuclideanSpace.single 0 δ)‖ = _
    rw [a_single_zero, a_single_zero, ← PiLp.single_sub]
    simp [Real.norm_eq_abs, abs_of_nonpos (by linarith : -δ - δ ≤ 0)]
    ring
  have h := hLip p q
  rw [frame_dist_sq hB hp hq, hdist, ← mul_pow] at h
  have hx : L * (2 * δ) < 1 := by nlinarith
  have hy : 0 ≤ L * (2 * δ) := by positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr hx.le) (show 0 ≤ 1 + L * (2 * δ) by positivity)]

end Patches

open Patches

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_32857.main) := by
  intro h
  obtain ⟨L, hL, bound⟩ := h 2 3 (euclideanVolume 2 (Set.range f)) 1 (by norm_num)
  obtain ⟨B, hB, hLip⟩ := bound U f f_embedding f_smooth f_injective_derivative
    f_finite rfl (f_tubular 1) ⟨B₀, B₀_continuous, B₀_frame⟩
  exact no_frame hB hL hLip

end
