import OMAStatements.S_mo_419047

/- The side normals lie halfway between consecutive vertex directions. A ray meets the polygon where its nearest side inequality first becomes an equality. -/
namespace PolygonGeometry
open Complex

noncomputable def rot (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * I)

lemma rot_re (t : ℝ) : (rot t).re = Real.cos t := by
  simp [rot, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
lemma rot_im (t : ℝ) : (rot t).im = Real.sin t := by
  simp [rot, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
lemma rot_zero : rot 0 = 1 := by simp [rot]
lemma norm_rot (t : ℝ) : ‖rot t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma rot_add (t u : ℝ) : rot (t + u) = rot t * rot u := by
  simp only [rot, Complex.ofReal_add, add_mul, Complex.exp_add]
lemma rot_conj (t : ℝ) : star (rot t) = rot (-t) := by
  apply Complex.ext <;> simp [rot_re, rot_im]
lemma rot_sub (t u : ℝ) : rot (t - u) = rot t * star (rot u) := by
  rw [sub_eq_add_neg, rot_add, rot_conj]
lemma rot_pow (t : ℝ) (j : ℕ) : rot (t * j) = rot t ^ j := by
  induction j with
  | zero => simp [rot_zero]
  | succ j ih =>
    rw [Nat.cast_succ, mul_add, mul_one, rot_add, ih, pow_succ]
lemma rot_add_period (t : ℝ) (m : ℤ) : rot (t + m * (2*Real.pi)) = rot t := by
  apply Complex.ext
  · simp [rot_re, Real.cos_add_int_mul_two_pi]
  · simp [rot_im, Real.sin_add_int_mul_two_pi]

noncomputable def dot (x u : ℂ) : ℝ := (x * star u).re

lemma dot_ray (ρ t u : ℝ) : dot ((ρ : ℂ) * rot t) (rot u) = ρ * Real.cos (t-u) := by
  rw [dot, mul_assoc, ← rot_sub, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, rot_re]

lemma cos_antitone {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ Real.pi) (hab : a ≤ b) :
    Real.cos b ≤ Real.cos a :=
  Real.strictAntiOn_cos.antitoneOn ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab

lemma cos_abs (t : ℝ) : Real.cos |t| = Real.cos t := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
  · rw [abs_of_neg (lt_of_not_ge ht), Real.cos_neg]

lemma nearest (α t : ℝ) (hα : 0 < α) :
    ∃ j : ℤ, |t-2*α*j| ≤ α := by
  let j : ℤ := ⌊(t+α)/(2*α)⌋
  have hd : 0 < 2*α := by positivity
  have h₁ := Int.sub_floor_div_mul_nonneg (t+α) hd
  have h₂ := Int.sub_floor_div_mul_lt (t+α) hd
  use j
  apply abs_le.mpr
  change 0 ≤ t+α-(j:ℝ)*(2*α) at h₁
  change t+α-(j:ℝ)*(2*α) < 2*α at h₂
  constructor <;> linarith

lemma distance_grid {α t : ℝ} (hα : 0 < α) (ht : |t| ≤ α) (j : ℤ) :
    |t| ≤ |t-2*α*j| := by
  have ht' := abs_le.mp ht
  obtain hj | rfl | hj := lt_trichotomy j 0
  · have hj' : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    have hprod := mul_le_mul_of_nonneg_left hj' (show 0 ≤ 2*α by positivity)
    rw [abs_le]
    constructor <;> have h := le_abs_self (t-2*α*j) <;> linarith
  · simp
  · have hj' : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    have hprod := mul_le_mul_of_nonneg_left hj' (show 0 ≤ 2*α by positivity)
    rw [abs_le]
    constructor <;> have h := neg_le_abs (t-2*α*j) <;> linarith

lemma cos_grid {k : ℕ} {α t : ℝ} (hα : 0 < α) (hk : 2*α*k = 2*Real.pi)
    (ht : |t| ≤ α) (j : ℤ) : Real.cos (t-2*α*j) ≤ Real.cos t := by
  obtain ⟨m, hm⟩ := nearest Real.pi (t-2*α*j) Real.pi_pos
  let b := t-2*α*j-2*Real.pi*m
  have hb : |b| ≤ Real.pi := hm
  have hform : b = t - 2*α*(j+(k:ℤ)*m : ℤ) := by
    push_cast
    dsimp [b]
    linear_combination (m:ℝ) * hk
  have hdist := distance_grid hα ht (j+(k:ℤ)*m)
  rw [← hform] at hdist
  have hcos : Real.cos b = Real.cos (t-2*α*j) := by
    dsimp [b]
    rw [show 2*Real.pi*(m:ℝ) = (m:ℝ)*(2*Real.pi) by ring,
      Real.cos_sub_int_mul_two_pi]
  rw [← hcos, ← cos_abs b, ← cos_abs t]
  exact cos_antitone (abs_nonneg _) hb hdist

lemma vertex_mod {k : ℕ} {α : ℝ} (hk : 0 < k) (hp : 2*α*k = 2*Real.pi)
    (θ : ℝ) (j : ℤ) : ∃ i : Fin k, rot (θ+2*α*j) = rot (θ+2*α*(i:ℕ)) := by
  have hk' : (0:ℤ) < k := by exact_mod_cast hk
  let z := j % (k:ℤ)
  have hz₀ : 0 ≤ z := Int.emod_nonneg _ hk'.ne'
  have hz₁ : z < k := Int.emod_lt_of_pos _ hk'
  have hc : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz₀
  have hlt : z.toNat < k := by exact_mod_cast (hc ▸ hz₁)
  use ⟨z.toNat, hlt⟩
  have hsplit : z + (k:ℤ)*(j/(k:ℤ)) = j := Int.emod_add_mul_ediv _ _
  have hsplit' : (z:ℝ) + (k:ℝ)*((j/(k:ℤ) : ℤ):ℝ) = (j:ℝ) := by
    exact_mod_cast hsplit
  have hcast : (z.toNat : ℝ) = (z:ℝ) := by exact_mod_cast hc
  change rot (θ+2*α*j) = rot (θ+2*α*z.toNat)
  rw [hcast, ← hsplit']
  rw [show θ+2*α*((z:ℝ)+k*((j/(k:ℤ) : ℤ):ℝ)) =
      (θ+2*α*z)+((j/(k:ℤ) : ℤ):ℝ)*(2*Real.pi) by
    linear_combination ((j/(k:ℤ) : ℤ):ℝ) * hp]
  exact rot_add_period _ _

lemma ray_combo {α t ρ : ℝ} (hα : 0 < α) (hα' : α ≤ Real.pi / 3)
    (ht : |t| ≤ α) (hρ : 0 ≤ ρ) (β : ℝ) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      a+b = ρ*Real.cos t/Real.cos α ∧
      (ρ : ℂ)*rot (β+t) = a • rot (β-α) + b • rot (β+α) := by
  obtain ⟨ht₀, ht₁⟩ := abs_le.mp ht
  have hs : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  let a := ρ * Real.sin (α-t) / (2*Real.cos α*Real.sin α)
  let b := ρ * Real.sin (α+t) / (2*Real.cos α*Real.sin α)
  have ha : 0 ≤ a := by
    dsimp [a]
    exact div_nonneg (mul_nonneg hρ (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [Real.pi_pos]))) (by positivity)
  have hb : 0 ≤ b := by
    dsimp [b]
    exact div_nonneg (mul_nonneg hρ (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [Real.pi_pos]))) (by positivity)
  have hab : a+b = ρ*Real.cos t/Real.cos α := by
    dsimp [a, b]
    rw [Real.sin_sub, Real.sin_add]
    field_simp
    <;> ring
  have hdiff : (b-a)*Real.sin α = ρ*Real.sin t := by
    dsimp [a, b]
    rw [Real.sin_sub, Real.sin_add]
    field_simp
    <;> ring
  have hsum : (a+b)*Real.cos α = ρ*Real.cos t := by
    rw [hab, div_mul_cancel₀ _ hc.ne']
  refine ⟨a,b,ha,hb,hab,?_⟩
  have hbase : (ρ:ℂ)*rot t = a • rot (-α) + b • rot α := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, rot_re,
        Complex.add_re, Complex.smul_re, smul_eq_mul, Real.cos_neg, zero_mul, sub_zero]
      linear_combination -hsum
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, rot_im,
        Complex.add_im, Complex.smul_im, smul_eq_mul, Real.sin_neg, zero_mul, add_zero]
      linear_combination -hdiff
  rw [rot_add, sub_eq_add_neg, rot_add, rot_add]
  simp only [Algebra.smul_def]
  simp only [Algebra.smul_def] at hbase
  linear_combination rot β * hbase


open scoped BigOperators
open Finset

noncomputable def polygon (k : ℕ) (α : ℝ) (c : ℂ) (r θ : ℝ) : Set ℂ :=
  convexHull ℝ (Set.range fun j : Fin k => c+(r:ℂ)*rot (θ+2*α*(j:ℕ)))

noncomputable def linear_dot (u : ℂ) : ℂ →ₗ[ℝ] ℝ where
  toFun x := dot x u
  map_add' x y := by simp [dot, add_mul]
  map_smul' a x := by simp [dot, Algebra.smul_def, mul_assoc, Complex.mul_re]

lemma dot_self (x : ℂ) : dot x x = ‖x‖ ^ 2 := by
  rw [dot, Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re]

lemma dot_re_im (x u : ℂ) : dot x u = x.re*u.re+x.im*u.im := by
  simp [dot, Complex.mul_re]

lemma vertex_mem {k : ℕ} {α : ℝ} (hk : 0 < k) (hp : 2*α*k = 2*Real.pi)
    (c : ℂ) (r θ : ℝ) (j : ℤ) : c+(r:ℂ)*rot (θ+2*α*j) ∈ polygon k α c r θ := by
  obtain ⟨i,hi⟩ := vertex_mod hk hp θ j
  rw [hi]
  exact subset_convexHull ℝ _ ⟨i,rfl⟩

lemma center_mem {k : ℕ} {α : ℝ} (hk : 0 < k) (hp : 2*α*k = 2*Real.pi)
    (hα : 0 < α) (hα' : α ≤ Real.pi/3) (c : ℂ) (r θ : ℝ) :
    c ∈ polygon k α c r θ := by
  have ha1 : rot (2*α) ≠ 1 := by
    intro h
    have hcontra := congrArg Complex.re h
    rw [rot_re, Complex.one_re, ← Real.cos_zero] at hcontra
    have hc := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by positivity, show 2*α ≤ Real.pi by linarith [Real.pi_pos]⟩
      (show 0 < 2*α by positivity)
    linarith
  have hsum : ∑ j : Fin k, rot (θ+2*α*(j:ℕ)) = 0 := by
    simp only [show ∀ j : Fin k, θ+2*α*(j:ℕ)=θ+(2*α)*(j:ℕ) from fun _ => rfl,
      rot_add, rot_pow, ← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq ha1, ← rot_pow, hp]
    have hperiod : rot (2*Real.pi) = 1 := by
      simpa [rot_zero] using rot_add_period 0 1
    rw [hperiod, sub_self, zero_div, mul_zero]
  let w : ℝ := (k:ℝ)⁻¹
  have hw : (k:ℝ)*w = 1 := by
    apply mul_inv_cancel₀
    exact_mod_cast hk.ne'
  have h₀ := (convex_convexHull ℝ
    (Set.range fun j : Fin k => c+(r:ℂ)*rot (θ+2*α*(j:ℕ)))).sum_mem
    (t := Finset.univ) (w := fun _ : Fin k => w)
    (z := fun j => c+(r:ℂ)*rot (θ+2*α*(j:ℕ)))
    (fun _ _ => by dsimp [w]; positivity)
    (by simpa [Finset.sum_const, nsmul_eq_mul] using hw)
    (fun i _ => subset_convexHull ℝ _ ⟨i,rfl⟩)
  have hprod : ∑ j : Fin k, w • (c+(r:ℂ)*rot (θ+2*α*(j:ℕ))) = c := by
    simp only [smul_add, Finset.sum_add_distrib, Finset.sum_const, Fintype.card_fin,
      Algebra.smul_def, nsmul_eq_mul, ← mul_assoc, ← Finset.mul_sum, hsum, mul_zero, add_zero]
    change (w:ℂ) * ((Finset.univ : Finset (Fin k)).card:ℂ) * c = c
    rw [Finset.card_univ, Fintype.card_fin, mul_comm (w:ℂ) (k:ℂ),
      show (k:ℂ)*(w:ℂ) = 1 by exact_mod_cast hw, one_mul]
  rw [hprod] at h₀
  exact h₀

lemma side_le_of_mem {k : ℕ} {α : ℝ} (hp : 2*α*k = 2*Real.pi)
    (hα : 0 < α) (c : ℂ) (r θ : ℝ) (hr : 0 ≤ r) {x : ℂ}
    (hx : x ∈ polygon k α c r θ) (j : ℤ) :
    dot (x-c) (rot (θ+2*α*j+α)) ≤ r*Real.cos α := by
  let L := linear_dot (rot (θ+2*α*j+α))
  have hcv : Convex ℝ {z : ℂ | L z ≤ r*Real.cos α + L c} := by
    intro x hx y hy a b ha hb hab
    change L x ≤ _ at hx
    change L y ≤ _ at hy
    change L (a • x + b • y) ≤ _
    simp only [map_add, map_smul, smul_eq_mul]
    calc
      _ ≤ a*(r*Real.cos α+L c)+b*(r*Real.cos α+L c) :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = _ := by rw [← add_mul, hab, one_mul]
  have hsub : Set.range (fun i : Fin k => c+(r:ℂ)*rot (θ+2*α*(i:ℕ))) ⊆
      {z : ℂ | L z ≤ r*Real.cos α + L c} := by
    rintro _ ⟨i,rfl⟩
    change L (c+(r:ℂ)*rot (θ+2*α*(i:ℕ))) ≤ _
    rw [map_add]
    apply add_le_of_le_sub_left
    rw [add_sub_cancel_right]
    change dot ((r:ℂ)*rot (θ+2*α*(i:ℕ))) _ ≤ _
    rw [dot_ray, show θ+2*α*(i:ℕ)-(θ+2*α*j+α) =
      -α-2*α*(j-(i:ℕ) : ℤ) by push_cast; ring]
    apply mul_le_mul_of_nonneg_left _ hr
    simpa [Real.cos_neg, abs_of_pos hα] using
      cos_grid hα hp (show |-α| ≤ α by simpa [abs_of_pos hα]) (j-(i:ℕ))
  have h := convexHull_min hsub hcv hx
  change L (x-c) ≤ _
  rw [map_sub]
  change L x ≤ r*Real.cos α + L c at h
  linarith

lemma mem_of_nearest_side {k : ℕ} {α : ℝ} (hk : 0 < k) (hp : 2*α*k = 2*Real.pi)
    (hα : 0 < α) (hα' : α ≤ Real.pi/3) (c : ℂ) (r θ : ℝ) (hr : 0 < r) (x : ℂ)
    (j : ℤ) (hj : |(x-c).arg-(θ+2*α*j+α)| ≤ α)
    (hx : dot (x-c) (rot (θ+2*α*j+α)) ≤ r*Real.cos α) :
    x ∈ polygon k α c r θ := by
  let β := θ+2*α*j+α
  let t := (x-c).arg-β
  have harg : β+t = (x-c).arg := by dsimp [t]; ring
  have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hrep : (‖x-c‖:ℂ)*rot (β+t) = x-c := by
    rw [harg]
    exact norm_mul_exp_arg_mul_I _
  have hdot : dot (x-c) (rot β) = ‖x-c‖*Real.cos t := by
    calc
      _ = dot ((‖x-c‖:ℂ)*rot (β+t)) (rot β) := by rw [hrep]
      _ = _ := by rw [dot_ray, show β+t-β=t by ring]
  change dot (x-c) (rot β) ≤ _ at hx
  rw [hdot] at hx
  obtain ⟨a,b,ha,hb,hab,hcomb⟩ := ray_combo hα hα' hj (norm_nonneg (x-c)) β
  rw [hrep] at hcomb
  have hab' : a+b ≤ r := by rwa [hab, div_le_iff₀ hc]
  have hcs : Convex ℝ (polygon k α c r θ) := convex_convexHull _ _
  let u := c+(r:ℂ)*rot (β-α)
  let v := c+(r:ℂ)*rot (β+α)
  have hu : u ∈ polygon k α c r θ := by
    dsimp [u, β]
    rw [show θ+2*α*j+α-α=θ+2*α*j by ring]
    exact vertex_mem hk hp c r θ j
  have hv : v ∈ polygon k α c r θ := by
    dsimp [v, β]
    rw [show θ+2*α*j+α+α=θ+2*α*(j+1 : ℤ) by push_cast; ring]
    exact vertex_mem hk hp c r θ (j+1)
  have hcenter := center_mem hk hp hα hα' c r θ
  let weights : Fin 3 → ℝ := ![1-(a+b)/r,a/r,b/r]
  let verts : Fin 3 → ℂ := ![c,u,v]
  have hm : (∑ i, weights i • verts i) ∈ polygon k α c r θ := by
    apply hcs.sum_mem
    · intro i _
      fin_cases i
      · simpa [weights] using sub_nonneg.mpr ((div_le_one hr).mpr hab')
      · simp [weights, div_nonneg ha hr.le]
      · simp [weights, div_nonneg hb hr.le]
    · simp [Fin.sum_univ_three, weights, add_div]
      ring
    · intro i _
      fin_cases i <;> simpa [verts] using ‹_›
  have eqx : (∑ i, weights i • verts i) = x := by
    simp [Fin.sum_univ_three, weights, verts, u, v, Algebra.smul_def]
    simp only [Algebra.smul_def] at hcomb
    push_cast
    have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp [hr']
    linear_combination -(r:ℂ)*hcomb
  rwa [← eqx]


lemma norm_le_of_mem {k : ℕ} {α : ℝ} (c : ℂ) (r θ : ℝ) (hr : 0 ≤ r)
    {x : ℂ} (hx : x ∈ polygon k α c r θ) : ‖x-c‖ ≤ r := by
  let D := Metric.closedBall c r
  have hD : Convex ℝ D := convex_closedBall c r
  have hV : Set.range (fun j : Fin k => c+(r:ℂ)*rot (θ+2*α*(j:ℕ))) ⊆ D := by
    rintro _ ⟨i,rfl⟩
    change dist (c+(r:ℂ)*rot (θ+2*α*(i:ℕ))) c ≤ r
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_rot, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  rw [← dist_eq_norm]; exact convexHull_min hV hD hx

lemma mem_of_norm_le {k : ℕ} {α : ℝ} (hk : 0 < k) (hp : 2*α*k = 2*Real.pi)
    (hα : 0 < α) (hα' : α ≤ Real.pi/3) (c : ℂ) (r θ : ℝ) (hr : 0 < r)
    {x : ℂ} (hx : ‖x-c‖ ≤ r*Real.cos α) : x ∈ polygon k α c r θ := by
  obtain ⟨j,hj⟩ := nearest α ((x-c).arg-(θ+α)) hα
  have hj' : |(x-c).arg-(θ+2*α*j+α)| ≤ α := by
    rw [show (x-c).arg-(θ+2*α*j+α) = (x-c).arg-(θ+α)-2*α*j by ring]
    exact hj
  apply mem_of_nearest_side hk hp hα hα' c r θ hr x j hj'
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (x-c)]
  change dot ((‖x-c‖:ℂ)*rot (x-c).arg) _ ≤ _
  rw [dot_ray]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Real.cos_le_one _)).trans hx

lemma rot_sub_norm_sq (a b : ℝ) :
    ‖rot a - rot b‖ ^ 2 = 4 * Real.sin ((a-b)/2)^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    rot_re, rot_re, rot_im, rot_im]
  have h₁ := Real.sin_sq_add_cos_sq a
  have h₂ := Real.sin_sq_add_cos_sq b
  have h₃ := Real.cos_two_mul ((a-b)/2)
  rw [show 2*((a-b)/2) = a-b by ring, Real.cos_sub] at h₃
  have h₄ := Real.sin_sq_add_cos_sq ((a-b)/2)
  nlinarith only [h₁,h₂,h₃,h₄]

lemma rot_sub_norm_upper (a b : ℝ) : ‖rot a-rot b‖ ≤ |a-b| := by
  have hid := rot_sub_norm_sq a b
  have hsq : ‖rot a-rot b‖ = 2*|Real.sin ((a-b)/2)| := by
    have h₀ := norm_nonneg (rot a-rot b)
    have h₁ := abs_nonneg (Real.sin ((a-b)/2))
    have h₂ : (2*|Real.sin ((a-b)/2)|)^2 = ‖rot a-rot b‖^2 := by
      rw [mul_pow, sq_abs, hid]
      norm_num
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp h₂).elim Eq.symm (by intro h; linarith)
  rw [hsq]
  have h : |Real.sin ((a-b)/2)| ≤ |(a-b)/2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  linarith

lemma rot_sub_norm_lower {a b : ℝ} (hab : |a-b| ≤ Real.pi) :
    2*|a-b|/Real.pi ≤ ‖rot a-rot b‖ := by
  have ht := abs_nonneg (a-b)
  have hπ := Real.pi_pos
  have h := Real.le_sin_mul (x := |a-b|/Real.pi) (by positivity)
    ((div_le_one hπ).2 hab)
  rw [show Real.pi/2*(|a-b|/Real.pi) = |a-b|/2 by field_simp] at h
  have hs : 0 ≤ Real.sin (|a-b|/2) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by linarith)
  have hsq : Real.sin (|a-b|/2)^2 = Real.sin ((a-b)/2)^2 := by
    by_cases hh : 0 ≤ a-b
    · rw [abs_of_nonneg hh]
    · rw [abs_of_neg (lt_of_not_ge hh), neg_div, Real.sin_neg, neg_sq]
  have H : (2*Real.sin (|a-b|/2))^2 = ‖rot a-rot b‖^2 := by
    rw [mul_pow, hsq, rot_sub_norm_sq]
    norm_num
  have hnorm : 2*Real.sin (|a-b|/2) = ‖rot a-rot b‖ :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp H).elim id (by
      intro hh
      linarith [norm_nonneg (rot a-rot b)])
  rw [← hnorm, mul_div_assoc]; linarith

end PolygonGeometry

/- Two unit vectors in the same closed semicircle are close if their real parts are close. The two estimates below control those real parts by the relative annulus thickness. -/
namespace PolygonAnnulus
open Complex

lemma norm_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

lemma unit_re {z : ℂ} (hz : ‖z‖ = 1) : |z.re| ≤ 1 := by
  have h := norm_sq z
  rw [hz] at h
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg z.im, sq_nonneg (z.re - 1), sq_nonneg (z.re + 1)]

lemma norm_sub_sq (u v : ℂ) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (u * star v).re := by
  simp only [norm_sq, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

lemma same_half {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hhalf : 0 ≤ u.im * v.im) :
    ‖u - v‖ ^ 2 ≤ 4 * |u.re - v.re| := by
  have hu' := norm_sq u
  have hv' := norm_sq v
  rw [hu] at hu'
  rw [hv] at hv'
  have hre := abs_sub_le (u.re) 0 (v.re)
  simp only [sub_zero, zero_sub, abs_neg] at hre
  have hle : |u.re - v.re| ≤ 2 := by linarith [unit_re hu, unit_re hv]
  have hnonneg := abs_nonneg (u.re - v.re)
  have hre2 : (u.re - v.re) ^ 2 ≤ 2 * |u.re - v.re| := by
    rw [← sq_abs]
    nlinarith [mul_nonneg hnonneg (sub_nonneg.mpr hle)]
  have h1 : (u.im - v.im) ^ 2 ≤ |u.im ^ 2 - v.im ^ 2| := by
    by_cases h : v.im ^ 2 ≤ u.im ^ 2
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      have h' : v.im ^ 2 ≤ u.im * v.im := by
        by_contra! h'
        have hn := mul_nonneg (sub_nonneg.mpr h) (sq_nonneg v.im)
        have hp := mul_pos (sub_pos.mpr h') (show 0 < v.im ^ 2 + u.im * v.im by
          linarith)
        nlinarith only [hn, hp]
      nlinarith
    · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
      have h' : u.im ^ 2 ≤ u.im * v.im := by
        by_contra! h'
        have hn := mul_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h))) (sq_nonneg u.im)
        have hp := mul_pos (sub_pos.mpr h') (show 0 < u.im ^ 2 + u.im * v.im by
          linarith)
        nlinarith only [hn, hp]
      nlinarith
  have hid : u.im ^ 2 - v.im ^ 2 = -(u.re - v.re) * (u.re + v.re) := by
    nlinarith only [hu', hv']
  rw [hid, abs_mul, abs_neg] at h1
  have hsum : |u.re + v.re| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith [unit_re hu, unit_re hv])
  have h2 := mul_le_mul_of_nonneg_left hsum hnonneg
  rw [norm_sq, Complex.sub_re, Complex.sub_im]
  linarith

lemma annular_comparable {e r s a b w L : ℝ}
    (he : 0 ≤ e) (he' : e ≤ 1)
    (hr : 0 < r) (hs : 0 < s) (hcomp : r ≤ 4*s ∧ s ≤ 4*r)
    (ha : (1-e)*r ≤ a ∧ a ≤ r) (hb : (1-e)*s ≤ b ∧ b ≤ s)
    (hw : |w| ≤ 1) (hL : L ^ 2 = a ^ 2 + b ^ 2 - 2*a*b*w) :
    |r ^ 2 + s ^ 2 - L ^ 2 - 2*r*s*w| ≤ 20*e*r*s := by
  obtain ⟨har, har'⟩ := ha
  obtain ⟨hbs, hbs'⟩ := hb
  have har0 : 0 ≤ a := (mul_nonneg (by linarith) hr.le).trans har
  have hbs0 : 0 ≤ b := (mul_nonneg (by linarith) hs.le).trans hbs
  have ha' : r ^ 2 - a ^ 2 ≤ 8*e*r*s := by
    have h₁ : 0 ≤ r-a := by linarith
    have h₂ : r-a ≤ e*r := by linarith
    have h₃ : 0 ≤ r+a := by positivity
    have h₄ : r+a ≤ 8*s := by linarith [hcomp.1]
    nlinarith only [mul_le_mul h₂ h₄ h₃ (by positivity : 0 ≤ e*r)]
  have hb' : s ^ 2 - b ^ 2 ≤ 8*e*r*s := by
    have h₁ : 0 ≤ s-b := by linarith
    have h₂ : s-b ≤ e*s := by linarith
    have h₃ : 0 ≤ s+b := by positivity
    have h₄ : s+b ≤ 8*r := by linarith [hcomp.2]
    nlinarith only [mul_le_mul h₂ h₄ h₃ (by positivity : 0 ≤ e*s)]
  have hab₀ : 0 ≤ r*s-a*b := by
    linarith only [mul_le_mul har' hbs' hbs0 hr.le]
  have hab₁ : r*s-a*b ≤ 2*e*r*s := by
    have ha₁ : r-a ≤ e*r := by linarith
    have hb₁ : s-b ≤ e*s := by linarith
    have hb₀ : 0 ≤ s-b := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right ha₁ hs.le,
      mul_le_mul hb₁ har' har0 (by positivity : 0 ≤ e*s)]
  have hw' := mul_le_mul_of_nonneg_left hw hab₀
  have hsum0 : 0 ≤ r ^ 2 - a ^ 2 + (s ^ 2 - b ^ 2) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr har') (show 0 ≤ r+a by positivity),
      mul_nonneg (sub_nonneg.mpr hbs') (show 0 ≤ s+b by positivity)]
  rw [hL, show r^2+s^2-(a^2+b^2-2*a*b*w)-2*r*s*w =
    (r^2-a^2+(s^2-b^2))-2*((r*s-a*b)*w) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hsum0, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_mul, abs_of_nonneg hab₀]
  linarith

lemma annular_far {e r s a b w L : ℝ}
    (he : 0 ≤ e) (he' : e ≤ 1)
    (hr : 0 < r) (hs : 0 < s) (hLr : r ≤ 4*L) (hsr : s ≤ r)
    (ha : (1-e)*r ≤ a ∧ a ≤ r) (hb : (1-e)*s ≤ b ∧ b ≤ s)
    (hw : |w| ≤ 1) (hL : b ^ 2 = a ^ 2 + L ^ 2 + 2*a*L*w) :
    |s ^ 2 - r ^ 2 - L ^ 2 - 2*r*L*w| ≤ 18*e*r*L := by
  obtain ⟨har, har'⟩ := ha
  obtain ⟨hbs, hbs'⟩ := hb
  have hL0 : 0 ≤ L := by linarith
  have har0 : 0 ≤ a := (mul_nonneg (by linarith) hr.le).trans har
  have hbs0 : 0 ≤ b := (mul_nonneg (by linarith) hs.le).trans hbs
  have ha₀ : 0 ≤ r-a := by linarith
  have ha₁ : r-a ≤ e*r := by linarith
  have hb₁ : s-b ≤ e*r := by
    have := mul_le_mul_of_nonneg_left hsr he
    linarith
  have hasq : |r ^ 2 - a ^ 2| ≤ 8*e*r*L := by
    have h₀ : 0 ≤ r+a := by positivity
    have h₁ : r+a ≤ 8*L := by linarith
    rw [abs_of_nonneg (by nlinarith only [mul_nonneg ha₀ h₀])]
    nlinarith only [mul_le_mul ha₁ h₁ h₀ (by positivity : 0 ≤ e*r)]
  have hbsq : |s ^ 2 - b ^ 2| ≤ 8*e*r*L := by
    have h₀ : 0 ≤ s+b := by positivity
    have h₁ : s+b ≤ 8*L := by linarith
    rw [abs_of_nonneg (by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hbs') h₀])]
    nlinarith only [mul_le_mul hb₁ h₁ h₀ (by positivity : 0 ≤ e*r)]
  have herr : |(r-a)*L*w| ≤ e*r*L := by
    rw [abs_mul, abs_mul, abs_of_nonneg ha₀, abs_of_nonneg hL0]
    have h₀ := mul_le_mul_of_nonneg_left hw (mul_nonneg ha₀ hL0)
    have h₁ := mul_le_mul_of_nonneg_right ha₁ hL0
    linarith
  rw [show s^2-r^2-L^2-2*r*L*w =
    (s^2-b^2) - (r^2-a^2) - 2*((r-a)*L*w) by linarith only [hL]]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith [abs_sub (s^2-b^2) (r^2-a^2)]

end PolygonAnnulus

/- Compare the direction at the current center with a direction at the reference center when their radii are comparable. For a much larger radius, compare with the line of centers. In either case this line partitions the annulus into two groups. -/
namespace PolygonCluster
open Complex PolygonGeometry PolygonAnnulus

noncomputable def dir (x : ℂ) : ℂ := rot x.arg

lemma ray (x : ℂ) : (‖x‖:ℂ)*dir x = x :=
  norm_mul_exp_arg_mul_I x
lemma unit (x : ℂ) : ‖dir x‖ = 1 := norm_rot x.arg
lemma dir_re (x : ℂ) : ‖x‖ * (dir x).re = x.re := by
  simpa [Complex.mul_re] using congrArg Complex.re (ray x)
lemma dir_im (x : ℂ) : ‖x‖ * (dir x).im = x.im := by
  simpa [Complex.mul_im] using congrArg Complex.im (ray x)
lemma norm_conj' (x : ℂ) : ‖star x‖ = ‖x‖ := by simp

noncomputable def cross (x d : ℂ) : ℝ := x.im*d.re-x.re*d.im
lemma im_relative (x y : ℂ) :
    (‖x‖*‖y‖)*(dir x*star (dir y)).im = cross x y := by
  rw [cross, ← dir_re y, ← dir_im y, ← dir_re x, ← dir_im x]
  simp [Complex.mul_im]
  ring

lemma re_relative_ratio (x y : ℂ) :
    ‖x-y‖^2 = ‖x‖^2 + ‖y‖^2 - 2*‖x‖*‖y‖*(dir x*star (dir y)).re := by
  rw [norm_sub_sq, ← dot, dot_re_im, ← dir_re x, ← dir_re y, ← dir_im x, ← dir_im y]
  simp [Complex.mul_re]
  ring

lemma re_far_ratio (x d : ℂ) :
    ‖x+d‖^2 = ‖x‖^2 + ‖d‖^2 + 2*‖x‖*‖d‖*(dir x*star (dir d)).re := by
  rw [show x+d=x-(-d) by simp, norm_sub_sq, norm_neg, ← dot, dot_re_im]
  rw [Complex.neg_re, Complex.neg_im, ← dir_re x, ← dir_re d, ← dir_im x, ← dir_im d]
  simp [Complex.mul_re]
  ring

lemma product_im_nonneg {P Q a b X Y : ℝ} (hP : 0 < P) (hQ : 0 < Q)
    (hX : P*a = X) (hY : Q*b = Y) (h : (0 ≤ X) ↔ (0 ≤ Y)) : 0 ≤ a*b := by
  have e := (mul_nonneg_iff_of_pos_left hP).symm.trans
    ((show 0 ≤ P*a ↔ 0 ≤ Q*b from hX ▸ hY ▸ h).trans (mul_nonneg_iff_of_pos_left hQ))
  by_cases ha : 0 ≤ a
  · exact mul_nonneg ha (e.mp ha)
  · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge ha) (le_of_not_ge (mt e.mpr ha))

lemma re_diff {u v e B C : ℝ} (hB : 0 < B)
    (hu : |C-B*u| ≤ e*B) (hv : |C-B*v| ≤ e*B) :
    |u-v| ≤ 2*e := by
  have hh := (abs_sub (C-B*v) (C-B*u)).trans (add_le_add hv hu)
  rw [show C-B*v-(C-B*u)=B*(u-v) by ring, abs_mul, abs_of_pos hB] at hh
  apply le_of_mul_le_mul_left _ hB
  linarith

lemma epsilon_le {α : ℝ} : 1-Real.cos α ≤ α^2/2 := by
  have h₁ := Real.cos_two_mul (α/2)
  rw [show 2*(α/2)=α by ring] at h₁
  have h₂ := Real.sin_sq_add_cos_sq (α/2)
  have hs : |Real.sin (α/2)| ≤ |α/2| := Real.abs_sin_le_abs
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs, sq_abs] at hsq
  nlinarith only [h₁,h₂,hsq]

lemma half_width {α : ℝ} (hα : 0 < α) (hα' : α ≤ Real.pi/3) :
    1/2 ≤ Real.cos α ∧ Real.cos α ≤ 1 := by
  constructor
  · rw [← Real.cos_pi_div_three]
    exact cos_antitone hα.le (by linarith [Real.pi_pos]) hα'
  · exact Real.cos_le_one _

lemma ratio_near {α r s : ℝ} (hα : 0 < α) (hα' : α ≤ Real.pi/3)
    (hr : 0 < r) (hs : 0 < s) (hc : r ≤ 4*s ∧ s ≤ 4*r)
    {x y d : ℂ}
    (hx : r*Real.cos α ≤ ‖x‖ ∧ ‖x‖ ≤ r)
    (hy : r*Real.cos α ≤ ‖y‖ ∧ ‖y‖ ≤ r)
    (hxd : s*Real.cos α ≤ ‖x+d‖ ∧ ‖x+d‖ ≤ s)
    (hyd : s*Real.cos α ≤ ‖y+d‖ ∧ ‖y+d‖ ≤ s)
    (hh : (0 ≤ cross x d) ↔ (0 ≤ cross y d)) :
    ‖dir x*star (dir (x+d)) - dir y*star (dir (y+d))‖ ≤ 8*α := by
  let ε := 1-Real.cos α
  have ⟨hcos₀,hcos₁⟩ := half_width hα hα'
  have hε : 0 ≤ ε := by dsimp [ε]; linarith
  have hε' : ε ≤ 1 := by dsimp [ε]; linarith
  have hann : ∀ z : ℂ, (r*Real.cos α ≤ ‖z‖ ∧ ‖z‖ ≤ r) →
      (s*Real.cos α ≤ ‖z+d‖ ∧ ‖z+d‖ ≤ s) →
      |r^2+s^2-‖d‖^2-(2*r*s)*(dir z*star (dir (z+d))).re| ≤ (10*ε)*(2*r*s) := by
    intro z hz hzd
    have hu : ‖dir z*star (dir (z+d))‖ = 1 := by simp [unit]
    have hL := re_relative_ratio z (z+d)
    rw [show z-(z+d) = -d by abel, norm_neg] at hL
    have hz' : (1-ε)*r ≤ ‖z‖ := by dsimp [ε]; linarith only [hz.1]
    have hzd' : (1-ε)*s ≤ ‖z+d‖ := by dsimp [ε]; linarith only [hzd.1]
    calc
      _ ≤ 20*ε*r*s := annular_comparable hε hε' hr hs hc ⟨hz',hz.2⟩
        ⟨hzd',hzd.2⟩ (unit_re hu) hL
      _ = _ := by ring
  have hreal := re_diff (show 0 < 2*r*s by positivity) (hann x hx hxd) (hann y hy hyd)
  have him : ∀ z : ℂ, (‖z‖*‖z+d‖)*(dir z*star (dir (z+d))).im = cross z d := by
    intro z
    rw [im_relative]
    simp [cross, Complex.add_im, Complex.add_re]
    ring
  have hcp : 0 < Real.cos α := by linarith
  have hip := product_im_nonneg
    (mul_pos ((mul_pos hr hcp).trans_le hx.1) ((mul_pos hs hcp).trans_le hxd.1))
    (mul_pos ((mul_pos hr hcp).trans_le hy.1) ((mul_pos hs hcp).trans_le hyd.1))
    (him x) (him y) hh
  have hnorm := same_half (show ‖dir x*star (dir (x+d))‖ = 1 by simp [unit])
    (show ‖dir y*star (dir (y+d))‖ = 1 by simp [unit]) hip
  have hεsq : ε ≤ α^2/2 := epsilon_le
  have hresult := mul_le_mul_of_nonneg_left hreal (by norm_num : (0:ℝ) ≤ 4)
  have hnon := norm_nonneg (dir x*star (dir (x+d))-dir y*star (dir (y+d)))
  by_contra! h
  nlinarith only [hnorm, hresult, hεsq, hnon,
    mul_pos (sub_pos.mpr h) (show 0 < ‖dir x*star (dir (x+d))-dir y*star (dir (y+d))‖+8*α by positivity),
    sq_nonneg α]

lemma ratio_far {α r s : ℝ} (hα : 0 < α) (hα' : α ≤ Real.pi/3)
    (hs : 0 < s) (hfar : 4*s < r)
    {x y d : ℂ}
    (hx : r*Real.cos α ≤ ‖x‖ ∧ ‖x‖ ≤ r)
    (hy : r*Real.cos α ≤ ‖y‖ ∧ ‖y‖ ≤ r)
    (hxd : s*Real.cos α ≤ ‖x+d‖ ∧ ‖x+d‖ ≤ s)
    (hyd : s*Real.cos α ≤ ‖y+d‖ ∧ ‖y+d‖ ≤ s)
    (hh : (0 ≤ cross x d) ↔ (0 ≤ cross y d)) :
    ‖dir x*star (dir d) - dir y*star (dir d)‖ ≤ 8*α := by
  let ε := 1-Real.cos α
  have hr : 0 < r := by linarith
  have ⟨hcos₀,hcos₁⟩ := half_width hα hα'
  have hε : 0 ≤ ε := by dsimp [ε]; linarith
  have hε' : ε ≤ 1 := by dsimp [ε]; linarith
  have hL : r ≤ 4*‖d‖ := by
    have h := norm_sub_le (x+d) d
    rw [add_sub_cancel_right] at h
    have h' := mul_le_mul_of_nonneg_left hcos₀ hr.le
    linarith [hx.1,hxd.2]
  have hL0 : 0 < ‖d‖ := by linarith
  have hann : ∀ z : ℂ, (r*Real.cos α ≤ ‖z‖ ∧ ‖z‖ ≤ r) →
      (s*Real.cos α ≤ ‖z+d‖ ∧ ‖z+d‖ ≤ s) →
      |s^2-r^2-‖d‖^2-(2*r*‖d‖)*(dir z*star (dir d)).re| ≤ (9*ε)*(2*r*‖d‖) := by
    intro z hz hzd
    have hu : ‖dir z*star (dir d)‖ = 1 := by simp [unit]
    have hz' : (1-ε)*r ≤ ‖z‖ := by dsimp [ε]; linarith only [hz.1]
    have hzd' : (1-ε)*s ≤ ‖z+d‖ := by dsimp [ε]; linarith only [hzd.1]
    calc
      _ ≤ 18*ε*r*‖d‖ := annular_far hε hε' hr hs hL (by linarith) ⟨hz',hz.2⟩
        ⟨hzd',hzd.2⟩ (unit_re hu) (re_far_ratio z d)
      _ = _ := by ring
  have hreal := re_diff (show 0 < 2*r*‖d‖ by positivity) (hann x hx hxd) (hann y hy hyd)
  have hcp : 0 < Real.cos α := by linarith
  have hip := product_im_nonneg (mul_pos ((mul_pos hr hcp).trans_le hx.1) hL0)
    (mul_pos ((mul_pos hr hcp).trans_le hy.1) hL0)
    (im_relative x d) (im_relative y d) hh
  have hnorm := same_half (show ‖dir x*star (dir d)‖ = 1 by simp [unit])
    (show ‖dir y*star (dir d)‖ = 1 by simp [unit]) hip
  have hεsq : ε ≤ α^2/2 := epsilon_le
  have hresult := mul_le_mul_of_nonneg_left hreal (by norm_num : (0:ℝ) ≤ 4)
  have hnon := norm_nonneg (dir x*star (dir d)-dir y*star (dir d))
  by_contra! h
  nlinarith only [hnorm, hresult, hεsq, hnon,
    mul_pos (sub_pos.mpr h) (show 0 < ‖dir x*star (dir d)-dir y*star (dir d)‖+8*α by positivity),
    sq_nonneg α]

end PolygonCluster

/- A shattered family of homogeneous sign tests gives a linearly independent set of coefficient vectors. Sauer–Shelah then bounds the number of sign patterns. -/
namespace PolygonCounting
open scoped BigOperators
open Finset

variable {ι : Type*} [Fintype ι]

noncomputable def signs {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a : ι → V) : Finset (Finset ι) := by
  classical
  exact univ.powerset.filter (fun s => ∃ l : V →ₗ[ℝ] ℝ, ∀ i, i ∈ s ↔ 0 ≤ l (a i))

lemma sign_mem {V : Type*} [AddCommGroup V] [Module ℝ V] (a : ι → V)
    (l : V →ₗ[ℝ] ℝ) :
    (univ.filter (fun i => 0 ≤ l (a i))) ∈ signs a := by
  classical
  simp only [signs, mem_filter, mem_powerset, subset_univ, true_and]
  exact ⟨l, fun i => by simp⟩

lemma independent_of_shatters {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a : ι → V) (s : Finset ι) (h : @Finset.Shatters ι (Classical.decEq ι) (signs a) s) :
    LinearIndependent ℝ (fun i : s => a i.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hsum i
  by_contra hi
  have hex : ∃ j, g j < 0 ∨ 0 < g j := ⟨i, lt_or_gt_of_ne hi⟩
  have aux : ∀ b : s → ℝ, (∑ j, b j • a j.1) = 0 → (∃ j, b j < 0) → False := by
    intro b hb hsneg
    let t := (univ.filter (fun j : s => 0 ≤ b j)).image Subtype.val
    have ht : t ⊆ s := by
      intro j hj
      obtain ⟨p, _, rfl⟩ := mem_image.mp hj
      exact p.property
    obtain ⟨f,hf,heq⟩ := h ht
    simp only [signs, mem_filter] at hf
    obtain ⟨l,hl⟩ := hf.2
    have hsign (j : s) : 0 ≤ l (a j.1) ↔ 0 ≤ b j := by
      rw [← hl]
      have hh (hj : j.1 ∈ s) : j.1 ∈ s ∩ f ↔ j.1 ∈ f := by
        simp [hj]
      rw [← hh j.property, heq]
      simp [t]
    have hnon (j : s) : 0 ≤ b j * l (a j.1) := by
      by_cases hj : 0 ≤ b j
      · exact mul_nonneg hj ((hsign j).2 hj)
      · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hj)
          (le_of_not_ge (mt (hsign j).1 hj))
    obtain ⟨j,hj⟩ := hsneg
    have hj' : 0 < b j * l (a j.1) :=
      mul_pos_of_neg_of_neg hj (lt_of_not_ge (mt (hsign j).1 hj.not_ge))
    have hpos : 0 < ∑ j, b j * l (a j.1) :=
      Finset.sum_pos' (by intro j _; exact hnon j) ⟨j, mem_univ _, hj'⟩
    have hz := congrArg l hb
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at hz
    exact hpos.ne' hz
  exfalso
  obtain ⟨j,hj|hj⟩ := hex
  · exact aux g hsum ⟨j,hj⟩
  · apply aux (fun j => -g j) _ ⟨j, neg_neg_of_pos hj⟩
    simpa only [neg_smul, sum_neg_distrib, hsum, neg_zero]

lemma signs_card {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (a : ι → V) {d : ℕ} (hd : Module.finrank ℝ V ≤ d) :
    (signs a).card ≤ (d+1)*(Fintype.card ι+1)^d := by
  classical
  let F := signs a
  have hvc : F.vcDim ≤ d := by
    apply Finset.sup_le
    intro s hs
    have hi := independent_of_shatters a s (Finset.mem_shatterer.mp hs)
    exact (show s.card ≤ Module.finrank ℝ V by simpa using hi.fintype_card_le_finrank).trans hd
  calc
    F.card ≤ F.shatterer.card := Finset.card_le_card_shatterer _
    _ ≤ ∑ j ≤ F.vcDim, (Fintype.card ι).choose j := Finset.card_shatterer_le_sum_vcDim
    _ ≤ ∑ j ≤ F.vcDim, (Fintype.card ι+1)^d := by
      apply sum_le_sum
      intro j hj
      have hjd := (mem_Iic.mp hj).trans hvc
      calc
        _ ≤ Fintype.card ι ^ j := Nat.choose_le_pow _ _
        _ ≤ (Fintype.card ι+1)^j := Nat.pow_le_pow_left (Nat.le_succ _) _
        _ ≤ _ := Nat.pow_le_pow_right (by omega) hjd
    _ = (F.vcDim+1)*(Fintype.card ι+1)^d := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_right hvc 1)

end PolygonCounting

/- A common angular shift on each group leaves only 41 possible offsets from the reference side index of each point. -/
namespace PolygonSector
open Complex PolygonGeometry PolygonCluster

noncomputable def index (α v : ℝ) : ℤ := ⌊(v+α)/(2*α)⌋

lemma index_spec {α : ℝ} (hα : 0 < α) (v : ℝ) :
    |v-2*α*index α v| ≤ α := by
  have hd : 0 < 2*α := by positivity
  have h₁ := Int.sub_floor_div_mul_nonneg (v+α) hd
  have h₂ := Int.sub_floor_div_mul_lt (v+α) hd
  dsimp [index]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def offset (i : Fin 41) : ℤ := (i:ℕ)-20

lemma finite_offset {k : ℕ} {α β : ℝ} (hα : 0 < α) (hk : 2*α*k = 2*Real.pi)
    (j l : ℤ) (h : ‖rot (β+2*α*j)-rot (β+2*α*l)‖ ≤ 11*α) :
    ∃ i : Fin 41, rot (β+2*α*j) = rot (β+2*α*(l+offset i : ℤ)) := by
  obtain ⟨m,hm⟩ := nearest Real.pi (2*α*(j-l : ℤ)) Real.pi_pos
  let q := j-l-(k:ℤ)*m
  have hq : (β+2*α*j) = (β+2*α*(l+q : ℤ))+(m:ℝ)*(2*Real.pi) := by
    dsimp [q]
    push_cast
    linear_combination (m:ℝ)*hk
  have hq' : |β+2*α*(l+q : ℤ)-(β+2*α*l)| = |2*α*q| := by
    push_cast
    congr 1
    ring
  have hm' : |2*α*q| ≤ Real.pi := by
    convert hm using 2
    dsimp [q]
    push_cast
    linear_combination -(m:ℝ)*hk
  have hrot : rot (β+2*α*j) = rot (β+2*α*(l+q : ℤ)) := by
    rw [hq, rot_add_period]
  rw [hrot] at h
  have hlo := rot_sub_norm_lower (a := β+2*α*(l+q : ℤ)) (b := β+2*α*l)
    (hq' ▸ hm')
  rw [hq', abs_mul, abs_of_pos (by positivity : 0 < 2*α)] at hlo
  have hi := (div_le_iff₀ Real.pi_pos).1 (hlo.trans h)
  have hi' : |(q:ℝ)| ≤ 20 := by
    by_contra! hcontra
    have h₁ := mul_pos hα (sub_pos.mpr hcontra)
    have h₂ := mul_pos hα (sub_pos.mpr Real.pi_lt_four)
    nlinarith only [hi,h₁,h₂,hα]
  obtain ⟨hl,hu⟩ := abs_le.mp hi'
  have hl' : (-20:ℤ) ≤ q := by exact_mod_cast hl
  have hu' : q ≤ 20 := by exact_mod_cast hu
  let i : ℕ := (q+20).toNat
  have hi₀ : (i:ℤ)=q+20 := Int.toNat_of_nonneg (by omega)
  have hi₁ : i<41 := by omega
  refine ⟨⟨i,hi₁⟩,?_⟩
  have he : offset ⟨i,hi₁⟩ = q := by
    change (i:ℤ)-20=q
    omega
  rwa [he]

lemma side_tests {k : ℕ} {α : ℝ} (hk : 0 < k) (hp : 2*α*k = 2*Real.pi)
    (hα : 0 < α) (hα' : α ≤ Real.pi/3)
    (c : ℂ) (r θ : ℝ) (hr : 0 < r) (x : ℂ) (a b : ℝ)
    (h : ‖dir (x-c)-rot (a+b)‖ ≤ 8*α) :
    x ∈ polygon k α c r θ ↔
      ∀ i : Fin 41, dot (x-c)
        (rot (θ+α+2*α*index α (b-θ-α)) * rot (2*α*(index α a+offset i : ℤ)))
        ≤ r*Real.cos α := by
  let β := θ+α
  let m := index α (b-θ-α)
  let l := index α a
  let j := index α ((x-c).arg-β)
  have hj : |(x-c).arg-(θ+2*α*j+α)| ≤ α := by
    rw [show (x-c).arg-(θ+2*α*j+α) = (x-c).arg-β-2*α*j by dsimp [β]; ring]
    exact index_spec hα _
  have hmodell : |a+b-(β+2*α*(m+l : ℤ))| ≤ 2*α := by
    have hm := index_spec hα (b-θ-α)
    have hl := index_spec hα a
    have hsplit : a+b-(β+2*α*(m+l : ℤ)) = (a-2*α*l)+(b-θ-α-2*α*m) := by
      push_cast
      dsimp [β]
      ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith)
  have hnorm :
      ‖rot (β+2*α*j)-rot (β+2*α*(m+l : ℤ))‖ ≤ 11*α := by
    have h₁ := rot_sub_norm_upper (β+2*α*j) (x-c).arg
    rw [abs_sub_comm, show β+2*α*j = θ+2*α*j+α by dsimp [β]; ring] at h₁
    have h₂ := rot_sub_norm_upper (a+b) (β+2*α*(m+l : ℤ))
    have h₄ := norm_sub_le_norm_sub_add_norm_sub (rot (β+2*α*j)) (dir (x-c))
      (rot (β+2*α*(m+l : ℤ)))
    have h₅ := norm_sub_le_norm_sub_add_norm_sub (dir (x-c)) (rot (a+b))
      (rot (β+2*α*(m+l : ℤ)))
    rw [show β+2*α*j = θ+2*α*j+α by dsimp [β]; ring] at h₄
    rw [show β+2*α*j = θ+2*α*j+α by dsimp [β]; ring]
    change ‖rot (θ+2*α*j+α)-dir (x-c)‖ ≤ _ at h₁
    linarith only [h₁,h₂,h₄,h₅,hj,hmodell,h]
  have hform (i : Fin 41) :
      rot (β+2*α*m) * rot (2*α*(l+offset i : ℤ)) =
      rot (β+2*α*((m+l)+offset i : ℤ)) := by
    rw [← rot_add]
    push_cast
    congr 1
    ring
  change x ∈ polygon k α c r θ ↔
    ∀ i : Fin 41, dot (x-c) (rot (β+2*α*m)*rot (2*α*(l+offset i : ℤ))) ≤ _
  constructor
  · intro hx i
    rw [hform, show β+2*α*((m+l)+offset i : ℤ) =
      θ+2*α*((m+l)+offset i : ℤ)+α by dsimp [β]; ring]
    exact side_le_of_mem hp hα c r θ hr.le hx _
  · intro hx
    obtain ⟨i,hi⟩ := finite_offset hα hp j (m+l) hnorm
    have hxi := hx i
    rw [hform, ← hi, show β+2*α*j = θ+2*α*j+α by dsimp [β]; ring] at hxi
    exact mem_of_nearest_side hk hp hα hα' c r θ hr x j hj hxi

end PolygonSector

/- The two disk tests, the line test and the side tests are signs of linear forms in fixed dimensions. -/
namespace PolygonTrace
open scoped BigOperators
open Finset Complex PolygonGeometry PolygonAnnulus PolygonCluster PolygonSector PolygonCounting

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def eval {n : ℕ} (w : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ j, w j * v j
  map_add' x y := by simp [mul_add, sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    apply sum_congr rfl
    intro j _
    ring

noncomputable def diskData (x : ι → ℂ) (i : ι) : Fin 4 → ℝ :=
  ![1, (x i).re, (x i).im, -‖x i‖^2]

noncomputable def lineData (x : ι → ℂ) (i : ι) : Fin 3 → ℝ :=
  ![1, (x i).re, (x i).im]

noncomputable def sideData (α : ℝ) (x : ι → ℂ) (a : ι → ℝ) (j : ι × Fin 41) :
    Fin 5 → ℝ :=
  let q := rot (2*α*(index α (a j.1)+offset j.2 : ℤ))
  let z := x j.1 * star q
  ![1, -z.re, -z.im, q.re, q.im]

lemma disk_code (x : ι → ℂ) (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ B ∈ signs (diskData x), ∀ i, i ∈ B ↔ ‖x i-c‖ ≤ r := by
  classical
  let l := eval ![r^2 - ‖c‖^2, 2*c.re, 2*c.im, 1]
  refine ⟨univ.filter (fun i => 0 ≤ l (diskData x i)), sign_mem _ _, fun i => ?_⟩
  simp only [mem_filter, mem_univ, true_and]
  have hl : l (diskData x i) = r^2-‖x i-c‖^2 := by
    change (∑ j : Fin 4, (![r^2-‖c‖^2,2*c.re,2*c.im,1] : Fin 4 → ℝ) j *
      diskData x i j) = _
    simp [Fin.sum_univ_succ, diskData, norm_sub_sq, Complex.mul_re]
    ring
  rw [hl, sub_nonneg]
  exact sq_le_sq₀ (norm_nonneg _) hr

lemma line_code (x : ι → ℂ) (c d : ℂ) :
    ∃ B ∈ signs (lineData x), ∀ i, i ∈ B ↔ 0 ≤ cross (x i-c) d := by
  classical
  let l := eval ![cross (-c) d, -d.im, d.re]
  refine ⟨univ.filter (fun i => 0 ≤ l (lineData x i)), sign_mem _ _, fun i => ?_⟩
  simp only [mem_filter, mem_univ, true_and]
  have hl : l (lineData x i) = cross (x i-c) d := by
    change (∑ j : Fin 3, (![cross (-c) d, -d.im, d.re] : Fin 3 → ℝ) j *
      lineData x i j) = _
    simp [Fin.sum_univ_succ, lineData, cross, Complex.sub_re, Complex.sub_im]
    ring
  rw [hl]

lemma side_code (α : ℝ) (x : ι → ℂ) (a : ι → ℝ) (c u : ℂ) (R : ℝ) :
    ∃ B ∈ signs (sideData α x a), ∀ i (j : Fin 41), (i,j) ∈ B ↔
      dot (x i-c) (u*rot (2*α*(index α (a i)+offset j : ℤ))) ≤ R := by
  classical
  let l := eval ![R,u.re,u.im,(c*star u).re,(c*star u).im]
  refine ⟨univ.filter (fun i => 0 ≤ l (sideData α x a i)), sign_mem _ _, fun i j => ?_⟩
  let q := rot (2*α*(index α (a i)+offset j : ℤ))
  have hl : l (sideData α x a (i,j)) = R - dot (x i-c) (u*q) := by
    change (∑ j' : Fin 5, (![R,u.re,u.im,(c*star u).re,(c*star u).im] : Fin 5 → ℝ) j' *
      (![1,-(x i*star q).re,-(x i*star q).im,q.re,q.im] : Fin 5 → ℝ) j') = _
    simp [Fin.sum_univ_succ, dot_re_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im]
    ring
  simp only [mem_filter, mem_univ, true_and]
  change 0 ≤ l (sideData α x a (i,j)) ↔ dot (x i-c) (u*q) ≤ R
  rw [hl, sub_nonneg]

lemma card_signs_fin {n : ℕ} (a : ι → (Fin n → ℝ)) :
    (signs a).card ≤ (n+1)*(Fintype.card ι+1)^n := by
  apply signs_card
  simp

lemma choose_shifts (α : ℝ) (A : Finset ι) (g : ι → Bool) (a t : ι → ℝ)
    (h : ∀ i ∈ A, ∀ j ∈ A, g i = g j →
      ‖rot (t i-a i)-rot (t j-a j)‖ ≤ 8*α) :
    ∃ b : Bool → ℝ, ∀ i ∈ A, ‖rot (t i)-rot (a i+b (g i))‖ ≤ 8*α := by
  classical
  let pick (s : Bool) := if h : ∃ j ∈ A, g j = s then t (Classical.choose h)-a (Classical.choose h) else 0
  refine ⟨pick, fun i hi => ?_⟩
  have h' : ∃ j ∈ A, g j = g i := ⟨i,hi,rfl⟩
  let j := Classical.choose h'
  have ⟨hj, hs⟩ := Classical.choose_spec h'
  change ‖rot (t i)-rot (a i+pick (g i))‖ ≤ _
  rw [show pick (g i) = t j-a j by simp [pick, h', j],
    show t i=a i+(t i-a i) by ring, rot_add, rot_add, ← mul_sub, norm_mul, norm_rot, one_mul]
  -- The first angle was rewritten only in the first occurrence.
  simpa using h i hi j hj hs.symm

lemma annulus_reference (α : ℝ) (x : ι → ℂ) (hx : Function.Injective x) (A : Finset ι)
    (h2 : ∃ i ∈ A, ∃ j ∈ A, i ≠ j)
    (hfeas : ∃ r : ℝ, 0 < r ∧ ∃ c : ℂ,
      ∀ i ∈ A, r*Real.cos α ≤ ‖x i-c‖ ∧ ‖x i-c‖ ≤ r) :
    ∃ s : ℝ, 0 < s ∧ (∃ c : ℂ, ∀ i ∈ A, s*Real.cos α ≤ ‖x i-c‖ ∧ ‖x i-c‖ ≤ s) ∧
      ∀ r : ℝ, (0 < r ∧ ∃ c : ℂ, ∀ i ∈ A, r*Real.cos α ≤ ‖x i-c‖ ∧ ‖x i-c‖ ≤ r) → s ≤ 2*r := by
  obtain ⟨i,hi,j,hj,hij⟩ := h2
  let S : Set ℝ := {r | 0 < r ∧ ∃ c : ℂ, ∀ i ∈ A, r*Real.cos α ≤ ‖x i-c‖ ∧ ‖x i-c‖ ≤ r}
  have hne : S.Nonempty := hfeas
  have hlow : ∀ r ∈ S, ‖x i-x j‖/2 ≤ r := by
    rintro r ⟨_,c,hc⟩
    have h := norm_sub_le (x i-c) (x j-c)
    rw [show x i-c-(x j-c)=x i-x j by abel] at h
    linarith [(hc i hi).2,(hc j hj).2]
  have hB : BddBelow S := ⟨_,hlow⟩
  have hpos : 0 < sInf S := lt_of_lt_of_le
    (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hx.ne hij)))) (le_csInf hne hlow)
  obtain ⟨s,hs,hsl⟩ := exists_lt_of_csInf_lt hne (show sInf S < 2*sInf S by linarith)
  exact ⟨s,hs.1,hs.2,fun r hr => hsl.le.trans (by linarith [csInf_le hB hr])⟩

end PolygonTrace

/- Fix the two disk traces. Only their difference can depend on side tests, so one reference annulus suffices for this pair of traces. -/
namespace PolygonTrace
open scoped BigOperators
open Finset Complex PolygonGeometry PolygonAnnulus PolygonCluster PolygonSector PolygonCounting

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Fit (α : ℝ) (x : ι → ℂ) (I O : Finset ι) (c : ℂ) (r : ℝ) : Prop :=
  0 < r ∧ ∀ i, (i ∈ I ↔ ‖x i-c‖ ≤ r*Real.cos α) ∧ (i ∈ O ↔ ‖x i-c‖ ≤ r)

lemma Fit.annular {α : ℝ} {x : ι → ℂ} {I O : Finset ι} {c : ℂ} {r : ℝ}
    (h : Fit α x I O c r) :
    ∀ i ∈ O \ I, r*Real.cos α ≤ ‖x i-c‖ ∧ ‖x i-c‖ ≤ r := by
  intro i hi
  obtain ⟨ho,hni⟩ := mem_sdiff.mp hi
  exact ⟨le_of_not_ge (mt (h.2 i).1.mpr hni),(h.2 i).2.mp ho⟩

noncomputable def stencil (α : ℝ) (x : ι → ℂ) (a : ι → ℝ) (I O : Finset ι) :
    Finset (Finset ι) := by
  classical
  exact ((signs (lineData x)).product ((signs (sideData α x a)).product
     (signs (sideData α x a)))).image (fun Q =>
    I ∪ (O \ I).filter (fun i => ∀ j : Fin 41, (i,j) ∈ (if i ∈ Q.1 then Q.2.1 else Q.2.2)))

def stencilBound (n : ℕ) : ℕ := (4*(n+1)^3)*(6*(41*n+1)^5)^2

lemma stencil_card (α : ℝ) (x : ι → ℂ) (a : ι → ℝ) (I O : Finset ι) :
    (stencil α x a I O).card ≤ stencilBound (Fintype.card ι) := by
  classical
  let L := signs (lineData x)
  let H := signs (sideData α x a)
  have h₁ : L.card ≤ 4*(Fintype.card ι+1)^3 := card_signs_fin (lineData x)
  have h₂ : H.card ≤ 6*(41*Fintype.card ι+1)^5 := by
    simpa [H, Fintype.card_prod, mul_comm] using card_signs_fin (sideData α x a)
  calc
    _ ≤ (L.product (H.product H)).card := card_image_le
    _ = L.card*(H.card*H.card) := by simp [card_product]
    _ ≤ _ := by
      unfold stencilBound
      rw [pow_two]
      exact Nat.mul_le_mul h₁ (Nat.mul_le_mul h₂ h₂)

noncomputable def trace (k : ℕ) (α : ℝ) (x : ι → ℂ) (c : ℂ) (r θ : ℝ) : Finset ι := by
  classical
  exact univ.filter (fun i => x i ∈ polygon k α c r θ)

@[simp] lemma mem_trace {k : ℕ} {α : ℝ} {x : ι → ℂ} {c : ℂ} {r θ : ℝ} {i : ι} :
    i ∈ trace k α x c r θ ↔ x i ∈ polygon k α c r θ := by
  classical
  simp [trace]

lemma stencil_works {k : ℕ} {α : ℝ} (hk : 0 < k) (hp : 2*α*k = 2*Real.pi)
    (hα : 0 < α) (hα' : α ≤ Real.pi/3) {x : ι → ℂ} {I O : Finset ι}
    {c : ℂ} {r θ : ℝ} (hf : Fit α x I O c r)
    (a : ι → ℝ) (G : Finset ι) (hg : G ∈ signs (lineData x))
    (b₁ b₂ : ℝ) (hb : ∀ i ∈ O \ I,
      ‖dir (x i-c)-rot (a i+(if i ∈ G then b₁ else b₂))‖ ≤ 8*α) :
    trace k α x c r θ ∈ stencil α x a I O := by
  classical
  let U (b : ℝ) := rot (θ+α+2*α*index α (b-θ-α))
  obtain ⟨S,hS,hs⟩ := side_code α x a c (U b₁) (r*Real.cos α)
  obtain ⟨T,hT,ht⟩ := side_code α x a c (U b₂) (r*Real.cos α)
  apply mem_image.mpr
  refine ⟨(G,S,T), mem_product.mpr ⟨hg,mem_product.mpr ⟨hS,hT⟩⟩,?_⟩
  ext i
  change i ∈ I ∪ (O \ I).filter (fun i => ∀ j : Fin 41, (i,j) ∈ (if i ∈ G then S else T)) ↔ _
  simp only [mem_union, mem_filter, mem_sdiff, mem_trace]
  by_cases hi : i ∈ I
  · simp [hi, mem_of_norm_le hk hp hα hα' c r θ hf.1 ((hf.2 i).1.mp hi)]
  by_cases ho : i ∈ O
  · have ha := hb i (mem_sdiff.mpr ⟨ho,hi⟩)
    by_cases hgi : i ∈ G
    · simp only [hgi, if_true] at ha
      simpa only [hi,ho,not_false_eq_true,true_and,false_or,hgi,if_true,hs,U] using
        (side_tests hk hp hα hα' c r θ hf.1 (x i) (a i) b₁ ha).symm
    · simp only [hgi, if_false] at ha
      simpa only [hi,ho,not_false_eq_true,true_and,false_or,hgi,if_false,ht,U] using
        (side_tests hk hp hα hα' c r θ hf.1 (x i) (a i) b₂ ha).symm
  · have hout : x i ∉ polygon k α c r θ :=
      fun hh => ho ((hf.2 i).2.mpr (norm_le_of_mem c r θ hf.1.le hh))
    simp [hi,ho,hout]

lemma make_cover {k : ℕ} {α : ℝ} (hk : 0 < k) (hp : 2*α*k = 2*Real.pi)
    (hα : 0 < α) (hα' : α ≤ Real.pi/3)
    (x : ι → ℂ) (hx : Function.Injective x) (I O : Finset ι) :
    ∃ F : Finset (Finset ι), F.card ≤ 2*stencilBound (Fintype.card ι) ∧
      ∀ c r θ, Fit α x I O c r → trace k α x c r θ ∈ F := by
  classical
  let A := O \ I
  by_cases h2 : ∃ i ∈ A, ∃ j ∈ A, i ≠ j
  · by_cases hf : ∃ r : ℝ, 0 < r ∧ ∃ c : ℂ,
        ∀ i ∈ A, r*Real.cos α ≤ ‖x i-c‖ ∧ ‖x i-c‖ ≤ r
    · obtain ⟨s,hs,⟨c₀,h₀⟩,hmin⟩ := annulus_reference α x hx A h2 hf
      let a (i : ι) := (x i-c₀).arg
      refine ⟨stencil α x a I O ∪ stencil α x (fun _ => 0) I O, ?_, ?_⟩
      · rw [two_mul]
        exact (card_union_le _ _).trans (add_le_add (stencil_card α x a I O)
          (stencil_card α x (fun _ => 0) I O))
      intro c r θ hfit
      let d := c-c₀
      obtain ⟨G,hG,hg⟩ := line_code x c d
      let g (i : ι) := decide (i ∈ G)
      have hhalf {i j : ι} (h : g i = g j) :
          (0 ≤ cross (x i-c) d) ↔ (0 ≤ cross (x j-c) d) := by
        rw [← hg, ← hg]
        simpa [g] using h
      have hd (i : ι) : x i-c+d = x i-c₀ := by dsimp [d]; abel
      have hr := hfit.1
      have hsmall := hmin r ⟨hr,c,hfit.annular⟩
      by_cases hnear : r ≤ 4*s
      · apply mem_union_left
        have hclose : ∀ i ∈ A, ∀ j ∈ A, g i=g j →
            ‖rot ((x i-c).arg-a i)-rot ((x j-c).arg-a j)‖ ≤ 8*α := by
          intro i hi j hj h
          have H := ratio_near hα hα' hr hs ⟨hnear,by linarith⟩
            (hfit.annular i hi) (hfit.annular j hj)
            (hd i ▸ h₀ i hi) (hd j ▸ h₀ j hj) (hhalf h)
          simpa only [hd, dir, ← rot_sub, a] using H
        obtain ⟨b,hb⟩ := choose_shifts α A g a (fun i => (x i-c).arg) hclose
        refine stencil_works hk hp hα hα' hfit a G hG (b true) (b false) (fun i hi => ?_)
        by_cases hgi : i ∈ G <;> simpa [hgi,g,dir] using hb i hi
      · apply mem_union_right
        have hclose : ∀ i ∈ A, ∀ j ∈ A, g i=g j →
            ‖rot ((x i-c).arg-0)-rot ((x j-c).arg-0)‖ ≤ 8*α := by
          intro i hi j hj h
          have H := ratio_far hα hα' hs (lt_of_not_ge hnear)
            (hfit.annular i hi) (hfit.annular j hj)
            (hd i ▸ h₀ i hi) (hd j ▸ h₀ j hj) (hhalf h)
          rw [← sub_mul, norm_mul, norm_conj', unit, mul_one] at H
          simpa [dir] using H
        obtain ⟨b,hb⟩ := choose_shifts α A g (fun _ => 0) (fun i => (x i-c).arg) hclose
        refine stencil_works hk hp hα hα' hfit (fun _ => 0) G hG (b true) (b false)
          (fun i hi => ?_)
        by_cases hgi : i ∈ G <;> simpa [hgi,g,dir] using hb i hi
    · refine ⟨∅, by simp, fun c r θ hfit => ?_⟩
      exact (hf ⟨r,hfit.1,c,hfit.annular⟩).elim
  · refine ⟨stencil α x (fun _ => 0) I O, (stencil_card α x _ I O).trans (by omega), ?_⟩
    intro c r θ hfit
    have hg : (univ : Finset ι) ∈ signs (lineData x) := by
      simpa using sign_mem (lineData x) 0
    have hclose : ∀ i ∈ A, ∀ j ∈ A, (fun _ : ι => true) i=(fun _ => true) j →
        ‖rot ((x i-c).arg-0)-rot ((x j-c).arg-0)‖ ≤ 8*α := by
      intro i hi j hj _
      have e : i = j := by by_contra h; exact h2 ⟨i,hi,j,hj,h⟩
      simp [e,hα.le]
    obtain ⟨b,hb⟩ := choose_shifts α A (fun _ => true) (fun _ => 0)
      (fun i => (x i-c).arg) hclose
    refine stencil_works hk hp hα hα' hfit (fun _ => 0) univ hg (b true) (b false)
      (fun i hi => ?_)
    simpa [dir] using hb i hi

end PolygonTrace

/- Combining the finite covers gives a polynomial bound for the trace count, uniformly in the number of sides. -/
namespace PolygonTrace
open scoped BigOperators
open Finset Complex PolygonGeometry PolygonAnnulus PolygonCluster PolygonSector PolygonCounting

def totalBound (n : ℕ) : ℕ := (5*(n+1)^4)^2*(2*stencilBound n)

lemma trace_cover {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} {α : ℝ}
    (hk : 0 < k) (hp : 2*α*k = 2*Real.pi) (hα : 0 < α) (hα' : α ≤ Real.pi/3)
    (x : ι → ℂ) (hx : Function.Injective x) :
    ∃ F : Finset (Finset ι), F.card ≤ totalBound (Fintype.card ι) ∧
      ∀ c r θ, 0 < r → trace k α x c r θ ∈ F := by
  classical
  let D := signs (diskData x)
  have hblock : ∀ q : Finset ι × Finset ι, ∃ F : Finset (Finset ι),
      F.card ≤ 2*stencilBound (Fintype.card ι) ∧
      ∀ c r θ, Fit α x q.1 q.2 c r → trace k α x c r θ ∈ F :=
    fun q => make_cover hk hp hα hα' x hx q.1 q.2
  choose F hF hmem using hblock
  refine ⟨(D.product D).biUnion F, ?_, ?_⟩
  · calc
      _ ≤ ∑ q ∈ D.product D, (F q).card := card_biUnion_le
      _ ≤ ∑ _q ∈ D.product D, 2*stencilBound (Fintype.card ι) :=
        sum_le_sum (fun q _ => hF q)
      _ = D.card*D.card*(2*stencilBound (Fintype.card ι)) := by simp
      _ ≤ totalBound (Fintype.card ι) := by
        have hD := card_signs_fin (diskData x)
        unfold totalBound
        rw [pow_two (5*(Fintype.card ι+1)^4)]
        gcongr
  · intro c r θ hr
    have hc : 0 ≤ Real.cos α := by linarith [(half_width hα hα').1]
    obtain ⟨I,hI,hi⟩ := disk_code x c (mul_nonneg hr.le hc)
    obtain ⟨O,hO,ho⟩ := disk_code x c hr.le
    exact mem_biUnion.mpr ⟨(I,O),mem_product.mpr ⟨hI,hO⟩,
      hmem (I,O) c r θ ⟨hr,fun i => ⟨hi i,ho i⟩⟩⟩

lemma same_polygon (k : ℕ) (c : ℂ) (r θ : ℝ) :
    polygon k (Real.pi/k) c r θ = OMA.S_mo_419047.regularPolygon k c r θ := by
  unfold polygon OMA.S_mo_419047.regularPolygon
  congr 2
  funext j
  congr 2
  unfold rot
  congr 3
  ring

lemma uniform_bound :
    ∃ N : ℕ, ∀ k : ℕ, 3 ≤ k → ∀ C : Finset ℂ,
      OMA.S_mo_419047.Shatters (OMA.S_mo_419047.regularPolygons k) C → C.card ≤ N := by
  classical
  refine ⟨512, fun k hk C hC => ?_⟩
  by_contra! hbig
  obtain ⟨S,hS,hcard⟩ := Finset.exists_subset_card_eq (show 512 ≤ C.card by omega)
  let x : ↥S → ℂ := Subtype.val
  have hk0 : 0 < k := by omega
  have hkc : (0:ℝ) < k := by exact_mod_cast hk0
  let α := Real.pi/(k:ℝ)
  have hα : 0 < α := by dsimp [α]; positivity
  have hα' : α ≤ Real.pi/3 := by
    dsimp [α]
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hk)
  have hp : 2*α*k = 2*Real.pi := by
    dsimp [α]
    field_simp [hkc.ne']
  obtain ⟨F,hF,hall⟩ := trace_cover hk0 hp hα hα' x Subtype.val_injective
  have hsize : Fintype.card ↥S = 512 := by simpa using hcard
  rw [hsize] at hF
  have hsub : (univ : Finset ↥S).powerset ⊆ F := by
    intro D _
    have hDC : D.image x ⊆ C := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact hS i.property
    obtain ⟨P,hP,htrace⟩ := hC (D.image x) hDC
    obtain ⟨c,r,θ,hr,rfl⟩ := hP
    have he : trace k α x c r θ = D := by
      ext i
      rw [mem_trace, same_polygon]
      exact (htrace (x i) (hS i.property)).trans (by simp [x,Subtype.val_injective.eq_iff])
    exact he ▸ hall c r θ hr
  have hcount := Finset.card_le_card hsub
  rw [Finset.card_powerset, Finset.card_univ, hsize] at hcount
  have hcontra : totalBound 512 < 2^512 := by
    have hN : (512:ℕ)+1 ≤ 2^10 := by norm_num
    have hM : 41*(512:ℕ)+1 ≤ 2^15 := by norm_num
    have hDisk : 5*((512:ℕ)+1)^4 ≤ 2^43 := by
      calc
        _ ≤ 2^3*(2^10)^4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hN _)
        _ = _ := by rw [← pow_mul, ← pow_add]
    have hLine : 4*((512:ℕ)+1)^3 ≤ 2^32 := by
      calc
        _ ≤ 2^2*(2^10)^3 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hN _)
        _ = _ := by rw [← pow_mul, ← pow_add]
    have hSide : 6*(41*(512:ℕ)+1)^5 ≤ 2^78 := by
      calc
        _ ≤ 2^3*(2^15)^5 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hM _)
        _ = _ := by rw [← pow_mul, ← pow_add]
    have hStencil : stencilBound 512 ≤ 2^188 := by
      unfold stencilBound
      calc
        _ ≤ 2^32*(2^78)^2 := Nat.mul_le_mul hLine (Nat.pow_le_pow_left hSide _)
        _ = _ := by rw [← pow_mul, ← pow_add]
    unfold totalBound
    calc
      _ ≤ (2^43)^2*(2*2^188) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hDisk _) (Nat.mul_le_mul_left 2 hStencil)
      _ = 2^275 := by rw [← pow_mul, ← pow_succ', ← pow_add]
      _ < _ := Nat.pow_lt_pow_right (by decide) (by decide)
  exact (not_le_of_gt hcontra) (hcount.trans hF)

end PolygonTrace

theorem OMA.solution : type_of% @OMA.S_mo_419047.main :=
  PolygonTrace.uniform_bound
