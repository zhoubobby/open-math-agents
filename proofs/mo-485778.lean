import OMAStatements.S_mo_485778
import Mathlib

namespace OMA.S_mo_485778

open scoped Matrix BigOperators

/-! ## Part 0: General Linear Algebra & Hermitian Projection Helpers -/

private lemma mat_map_mul {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (B : Matrix (Fin n) (Fin p) ℤ) :
    A.map (Int.cast : ℤ → ℂ) * B.map (Int.cast : ℤ → ℂ) = (A * B).map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.map_apply, Int.cast_sum, Int.cast_mul]

private lemma mat_map_smul {m n : ℕ} (c : ℤ) (A : Matrix (Fin m) (Fin n) ℤ) :
    (c : ℂ) • (A.map (Int.cast : ℤ → ℂ)) = (c • A).map (Int.cast : ℤ → ℂ) := by
  ext i j; simp [Matrix.smul_apply, Matrix.map_apply]

private lemma mat_map_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (A.map (Int.cast : ℤ → ℂ)).transpose = A.transpose.map (Int.cast : ℤ → ℂ) := by
  ext i j; rfl

private lemma sum_eq_foldl_fin {n : ℕ} (f : Fin n → ℤ) :
    (∑ k : Fin n, f k) = (List.finRange n).foldl (fun acc k => acc + f k) 0 := by
  have hfold : ∀ (l : List (Fin n)) (init : ℤ),
      l.foldl (fun acc x=>acc + f x) init = init + (l.map f).sum:=by
    intro l;induction l with
    | nil=>intro init;simp
    | cons x xs ih=>intro init;simp [List.foldl,ih,add_assoc]
  rw [hfold,zero_add,← List.sum_toFinset _ (List.nodup_finRange n)]
  refine Finset.sum_congr (by ext i;simp) (fun _ _=>rfl)
private lemma mat_mul_eq_of_list {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (B : Matrix (Fin n) (Fin p) ℤ) (C : Matrix (Fin m) (Fin p) ℤ)
    (h : ((List.finRange m).all fun i=>(List.finRange p).all fun j =>
      ((List.finRange n).foldl (fun acc k=>acc + A i k * B k j) 0) == C i j) = true) :
    A * B = C:=by
  ext i j
  rw [Matrix.mul_apply,sum_eq_foldl_fin]
  have hi:=(List.all_eq_true.mp h) i (List.mem_finRange i)
  have hj:=(List.all_eq_true.mp hi) j (List.mem_finRange j)
  exact beq_iff_eq.mp hj
private lemma mat_eq_of_list {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℤ)
    (h : ((List.finRange m).all fun i=>(List.finRange n).all fun j=>A i j == B i j) = true) :
    A = B:=by
  ext i j
  have hi:=(List.all_eq_true.mp h) i (List.mem_finRange i)
  have hj:=(List.all_eq_true.mp hi) j (List.mem_finRange j)
  exact beq_iff_eq.mp hj
private lemma mat_mul3_eq_of_list {m n p q : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (B : Matrix (Fin n) (Fin p) ℤ)
    (C : Matrix (Fin p) (Fin q) ℤ) (D : Matrix (Fin m) (Fin q) ℤ)
    (h : ((List.finRange m).all fun i=>(List.finRange q).all fun j =>
      ((List.finRange p).foldl (fun acc r=>acc +
        ((List.finRange n).foldl (fun acc2 k=>acc2 + A i k * B k r) 0) * C r j) 0) == D i j) = true) :
    A * B * C = D:=by
  ext i j
  rw [Matrix.mul_apply,sum_eq_foldl_fin]
  have hinner : ∀ r : Fin p, (A * B) i r = (List.finRange n).foldl (fun acc2 k=>acc2 + A i k * B k r) 0:=by
    intro r;rw [Matrix.mul_apply,sum_eq_foldl_fin]
  simp only [hinner]
  have hi:=(List.all_eq_true.mp h) i (List.mem_finRange i)
  have hj:=(List.all_eq_true.mp hi) j (List.mem_finRange j)
  exact beq_iff_eq.mp hj
private lemma octCross_add_left (u₁ u₂ v : Fin 7 → ℂ) :
    octCross (u₁ + u₂) v = octCross u₁ v + octCross u₂ v:=by
  funext i;fin_cases i<;>simp [octCross]<;>ring
private lemma octCross_add_right (u v₁ v₂ : Fin 7 → ℂ) :
    octCross u (v₁ + v₂) = octCross u v₁ + octCross u v₂:=by
  funext i;fin_cases i<;>simp [octCross]<;>ring
private lemma octCross_smul_left (c : ℂ) (u v : Fin 7 → ℂ) :
    octCross (c • u) v = c • octCross u v:=by
  funext i;fin_cases i<;>simp [octCross]<;>ring
private lemma octCross_smul_right (c : ℂ) (u v : Fin 7 → ℂ) :
    octCross u (c • v) = c • octCross u v:=by
  funext i;fin_cases i<;>simp [octCross]<;>ring
private lemma octCross_zero_left (v : Fin 7 → ℂ) : octCross 0 v = 0:=by
  funext i;fin_cases i<;>simp [octCross]
private lemma octCross_zero_right (u : Fin 7 → ℂ) : octCross u 0 = 0:=by
  funext i;fin_cases i<;>simp [octCross]
private lemma octCross_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin 7 → ℂ) (v : Fin 7 → ℂ) :
    octCross (∑ a ∈ s, f a) v = ∑ a ∈ s, octCross (f a) v:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [octCross_zero_left]
  | @insert a s ha ih=>rw [Finset.sum_insert ha,Finset.sum_insert ha,octCross_add_left,ih]
private lemma octCross_sum_right {ι : Type*} (s : Finset ι) (u : Fin 7 → ℂ) (f : ι → Fin 7 → ℂ) :
    octCross u (∑ a ∈ s, f a) = ∑ a ∈ s, octCross u (f a):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [octCross_zero_right]
  | @insert a s ha ih=>rw [Finset.sum_insert ha,Finset.sum_insert ha,octCross_add_right,ih]
private lemma octCross_skew (u v : Fin 7 → ℂ) : octCross u v = -octCross v u:=by
  funext i;fin_cases i<;>simp [octCross]<;>ring
private lemma dot_octCross_cyclic (u v w : Fin 7 → ℂ) :
    dotProduct u (octCross v w) = dotProduct v (octCross w u):=by
  simp only [dotProduct,Fin.sum_univ_seven,octCross];ring
private lemma isG2_mul {g h : Matrix (Fin 7) (Fin 7) ℂ} (hg : IsG2 g) (hh : IsG2 h) :
    IsG2 (g * h) :=
  ⟨hg.1.mul hh.1, fun u v=>by
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hg.2,hh.2,Matrix.mulVec_mulVec]⟩
private lemma isG2_one : IsG2 (1 : Matrix (Fin 7) (Fin 7) ℂ) :=
  ⟨isUnit_one, fun u v=>by simp⟩
private lemma isG2_of_orth_and_dot {g : Matrix (Fin 7) (Fin 7) ℂ}
    (horth : g.transpose * g = 1)
    (hdot : ∀ u v w : Fin 7 → ℂ,
      dotProduct (g.mulVec u) (octCross (g.mulVec v) (g.mulVec w)) = dotProduct u (octCross v w)) :
    IsG2 g:=by
  have hunit : IsUnit g :=
    (Matrix.isUnit_iff_isUnit_det g).mpr (by
      have hdet : g.det * g.det = 1:=by
        have:=congr_arg Matrix.det horth
        simpa [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] using this
      exact ⟨⟨g.det, g.det, hdet, hdet⟩, rfl⟩)
  refine ⟨hunit, fun v w => ?_⟩
  have hgt : g * g.transpose = 1:=mul_eq_one_comm.mp horth
  have hdot_g : ∀ x y : Fin 7 → ℂ, dotProduct (g.mulVec x) (g.mulVec y) = dotProduct x y:=by
    intro x y
    calc dotProduct (g.mulVec x) (g.mulVec y)
        = dotProduct x (g.transpose.mulVec (g.mulVec y)):=by
          simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Finset.sum_mul,Finset.mul_sum]
          conv_lhs=>arg 2;ext b;rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _ => ?_
          refine Finset.sum_congr rfl fun c _=>by ring
      _ = dotProduct x ((g.transpose * g).mulVec y):=by rw [Matrix.mulVec_mulVec]
      _ = dotProduct x y:=by rw [horth,Matrix.one_mulVec]
  funext i
  have heq : dotProduct (Pi.single i (1 : ℂ)) (octCross (g.mulVec v) (g.mulVec w)) =
      dotProduct (Pi.single i (1 : ℂ)) (g.mulVec (octCross v w)):=by
    let u:=g.transpose.mulVec (Pi.single i (1 : ℂ))
    have hgu : g.mulVec u = Pi.single i (1 : ℂ):=by
      rw [Matrix.mulVec_mulVec,hgt,Matrix.one_mulVec]
    rw [← hgu,hdot u v w,← hdot_g u (octCross v w),hgu]
  simpa [dotProduct,Pi.single_apply] using heq
private lemma isG2_of_basis {g : Matrix (Fin 7) (Fin 7) ℂ}
    (hunit : IsUnit g)
    (hbas : ∀ a b : Fin 7,
      octCross (g.mulVec (Pi.single a 1)) (g.mulVec (Pi.single b 1)) =
      g.mulVec (octCross (Pi.single a 1) (Pi.single b 1))) :
    IsG2 g:=by
  refine ⟨hunit, fun u v => ?_⟩
  have hu : u = ∑ a : Fin 7, u a • Pi.single a (1 : ℂ):=by
    funext i;simp [Finset.sum_apply,Pi.single_apply]
  have hv : v = ∑ b : Fin 7, v b • Pi.single b (1 : ℂ):=by
    funext i;simp [Finset.sum_apply,Pi.single_apply]
  rw [hu, hv, Matrix.mulVec_sum, Matrix.mulVec_sum, octCross_sum_left, octCross_sum_left,
      Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [octCross_sum_right,octCross_sum_right,Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, octCross_smul_left, octCross_smul_right,
      octCross_smul_left, octCross_smul_right, hbas a b, Matrix.mulVec_smul, Matrix.mulVec_smul]
/-- Hermitian positive-definite projection lemma: for any real symmetric positive-definite `G`
and any subspace `W ≤ ℂⁿ`, there is an idempotent matrix `P` projecting onto `W` that commutes
with every real `G`-orthogonal matrix preserving `W`. -/
private lemma exists_herm_proj {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (hG_herm : ∀ i j, starRingEnd ℂ (G i j) = G j i)
    (hG_pos : ∀ v : Fin n → ℂ, (∑ i, ∑ j, starRingEnd ℂ (v i) * G i j * v j) = 0 → v = 0)
    (W : Submodule ℂ (Fin n → ℂ)) :
    ∃ (P : Matrix (Fin n) (Fin n) ℂ),
      P * P = P ∧
      (∀ v, P.mulVec v ∈ W) ∧
      (∀ v ∈ W, P.mulVec v = v) ∧
      (∀ g : Matrix (Fin n) (Fin n) ℂ,
        (∀ i j, starRingEnd ℂ (g i j) = g i j) →
        g.transpose * G * g = G →
        (∀ v ∈ W, g.mulVec v ∈ W) →
        g * P = P * g):=by
  let ip : (Fin n → ℂ) → (Fin n → ℂ) → ℂ:=fun u v =>
    ∑ i, ∑ j, starRingEnd ℂ (u i) * G i j * v j
  have hip_add_r : ∀ u v₁ v₂, ip u (v₁ + v₂) = ip u v₁ + ip u v₂:=by
    intro u v₁ v₂;simp only [ip,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  have hip_smul_r : ∀ (c : ℂ) u v, ip u (c • v) = c * ip u v:=by
    intro c u v;simp only [ip,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by ring
  have hip_zero_r : ∀ u, ip u 0 = 0:=by intro u;simp [ip]
  have hip_add_l : ∀ u₁ u₂ v, ip (u₁ + u₂) v = ip u₁ v + ip u₂ v:=by
    intro u₁ u₂ v;simp only [ip,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
  have hip_smul_l : ∀ (c : ℂ) u v, ip (c • u) v = starRingEnd ℂ c * ip u v:=by
    intro c u v;simp only [ip,Pi.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by ring
  let Wperp : Submodule ℂ (Fin n → ℂ) :=
    { carrier:={ v | ∀ w ∈ W, ip w v = 0 }
      zero_mem':=fun w _=>hip_zero_r w
      add_mem':=fun {v₁ v₂} h1 h2 w hw=>by rw [hip_add_r,h1 w hw,h2 w hw,add_zero]
      smul_mem':=fun c {v} hv w hw=>by rw [hip_smul_r,hv w hw,mul_zero] }
  have hdisj : Disjoint W Wperp:=by
    rw [Submodule.disjoint_def]
    intro v hvW hvP
    exact hG_pos v (hvP v hvW)
  have hcod : W ⊔ Wperp = ⊤:=by
    let b:=Module.finBasis ℂ W
    let ψ : (Fin n → ℂ) →ₗ[ℂ] (Fin (Module.finrank ℂ W) → ℂ) :=
      { toFun:=fun v k=>ip (b k).1 v
        map_add':=fun v₁ v₂=>by funext k;exact hip_add_r (b k).1 v₁ v₂
        map_smul':=fun c v=>by funext k;exact hip_smul_r c (b k).1 v }
    have hker : LinearMap.ker ψ = Wperp:=by
      ext v;constructor
      · intro hv w hw
        have hw' : w = ∑ k, b.repr ⟨w, hw⟩ k • (b k).1:=by
          have h:=congr_arg Subtype.val (b.sum_repr ⟨w, hw⟩).symm
          simp only [Submodule.coe_sum,SetLike.val_smul] at h
          exact h
        rw [hw']
        have hsum_l : ∀ (s : Finset (Fin (Module.finrank ℂ W))) (f : _ → (Fin n → ℂ)),
            ip (∑ k ∈ s, f k) v = ∑ k ∈ s, ip (f k) v:=by
          intro s f
          induction s using Finset.induction_on with
          | empty=>simp [ip]
          | @insert a s ha ih=>rw [Finset.sum_insert ha,Finset.sum_insert ha,hip_add_l,ih]
        rw [hsum_l]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [hip_smul_l,show ip (b k).1 v = 0 from congr_fun hv k,mul_zero]
      · intro hv;funext k;exact hv (b k).1 (b k).2
    have hdim_sum:=LinearMap.finrank_range_add_finrank_ker ψ
    rw [hker] at hdim_sum
    have hrange_le : Module.finrank ℂ (LinearMap.range ψ) ≤ Module.finrank ℂ W:=by
      calc Module.finrank ℂ (LinearMap.range ψ)
          ≤ Module.finrank ℂ (Fin (Module.finrank ℂ W) → ℂ):=Submodule.finrank_le _
        _ = Module.finrank ℂ W:=Module.finrank_fin_fun ℂ
    have hsup_dim:=Submodule.finrank_sup_add_finrank_inf_eq W Wperp
    rw [hdisj.eq_bot,finrank_bot,add_zero] at hsup_dim
    have hge : Module.finrank ℂ (Fin n → ℂ) ≤ Module.finrank ℂ ↥(W ⊔ Wperp):=by omega
    exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hge)
  have hcompl : IsCompl W Wperp := ⟨hdisj, codisjoint_iff.mpr hcod⟩
  let pLM : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    W.subtype.comp (Submodule.linearProjOfIsCompl W Wperp hcompl)
  let P : Matrix (Fin n) (Fin n) ℂ:=LinearMap.toMatrix' pLM
  have hP_mulVec : ∀ v, P.mulVec v = pLM v:=fun v=>by
    show (Matrix.toLin' P) v = pLM v
    rw [Matrix.toLin'_toMatrix']
  have hP_mem : ∀ v, P.mulVec v ∈ W:=fun v=>by
    rw [hP_mulVec];exact (Submodule.linearProjOfIsCompl W Wperp hcompl v).2
  have hP_fix : ∀ v ∈ W, P.mulVec v = v:=fun v hv=>by
    rw [hP_mulVec]
    exact congr_arg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hcompl ⟨v, hv⟩)
  have hP_zero : ∀ v ∈ Wperp, P.mulVec v = 0:=fun v hv=>by
    rw [hP_mulVec]
    exact congr_arg Subtype.val (Submodule.linearProjOfIsCompl_apply_right hcompl ⟨v, hv⟩)
  have hP_idem : P * P = P:=by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec,hP_fix _ (hP_mem _)]
  refine ⟨P, hP_idem, hP_mem, hP_fix, ?_⟩
  intro g hg_real hg_orth hg_inv
  have hg_ip : ∀ u v, ip (g.mulVec u) (g.mulVec v) = ip u v:=by
    intro u v
    calc ip (g.mulVec u) (g.mulVec v)
        = ∑ a, ∑ b, starRingEnd ℂ (u a) * (g.transpose * G * g) a b * v b:=by
          simp only [ip, Matrix.mulVec, dotProduct, map_sum, map_mul, hg_real, Matrix.mul_apply,
            Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
          have hswap : ∀ f : Fin n → Fin n → Fin n → Fin n → ℂ,
              (∑ i, ∑ j, ∑ a, ∑ b, f i j a b) = (∑ a, ∑ b, ∑ j, ∑ i, f i j a b):=by
            intro f
            trans (∑ i, ∑ a, ∑ j, ∑ b, f i j a b)
            · refine Finset.sum_congr rfl fun i _=>Finset.sum_comm
            trans (∑ a, ∑ i, ∑ j, ∑ b, f i j a b)
            · exact Finset.sum_comm
            refine Finset.sum_congr rfl fun a _ => ?_
            trans (∑ i, ∑ b, ∑ j, f i j a b)
            · refine Finset.sum_congr rfl fun i _=>Finset.sum_comm
            trans (∑ b, ∑ i, ∑ j, f i j a b)
            · exact Finset.sum_comm
            refine Finset.sum_congr rfl fun b _=>Finset.sum_comm
          trans (∑ i, ∑ j, ∑ a, ∑ b, starRingEnd ℂ (u a) * g i a * G i j * (g j b * v b))
          · refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _=>by ring
          rw [hswap (fun i j a b=>starRingEnd ℂ (u a) * g i a * G i j * (g j b * v b))]
          refine Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun i _=>by ring
      _ = ip u v:=by rw [hg_orth]
  have hP_inv_perp : ∀ v ∈ Wperp, g.mulVec v ∈ Wperp:=by
    intro v hv w hw
    let gW : W →ₗ[ℂ] W :=
      { toFun:=fun x => ⟨g.mulVec x.1, hg_inv x.1 x.2⟩
        map_add':=fun x y=>Subtype.ext (Matrix.mulVec_add g x.1 y.1)
        map_smul':=fun c x=>Subtype.ext (Matrix.mulVec_smul g c x.1) }
    have hgW_inj : Function.Injective gW:=by
      intro x y hxy
      have hsub : g.mulVec (x.1 - y.1) = 0:=by
        rw [Matrix.mulVec_sub]
        have : g.mulVec x.1 = g.mulVec y.1:=congr_arg Subtype.val hxy
        rw [this,sub_self]
      have h0 : x.1 - y.1 = 0:=by
        apply hG_pos;change ip (x.1 - y.1) (x.1 - y.1) = 0;rw [← hg_ip,hsub,hip_zero_r]
      exact Subtype.ext (sub_eq_zero.mp h0)
    obtain ⟨w', hw'⟩:=LinearMap.injective_iff_surjective.mp hgW_inj ⟨w, hw⟩
    have hw'_eq : g.mulVec w'.1 = w:=congr_arg Subtype.val hw'
    rw [← hw'_eq,hg_ip]
    exact hv w'.1 w'.2
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  let ej : Fin n → ℂ:=Pi.single j (1 : ℂ)
  change g.mulVec (P.mulVec ej) = P.mulVec (g.mulVec ej)
  have hdec : ej = P.mulVec ej + (ej - P.mulVec ej):=by abel
  have h1 : P.mulVec ej ∈ W:=hP_mem ej
  have h2 : ej - P.mulVec ej ∈ Wperp:=by
    have hmem_sup : ej ∈ W ⊔ Wperp:=by rw [hcod];trivial
    obtain ⟨w0, hw0, p0, hp0, hwp⟩:=Submodule.mem_sup.mp hmem_sup
    have hP_ej : P.mulVec ej = w0:=by
      rw [← hwp,Matrix.mulVec_add,hP_fix w0 hw0,hP_zero p0 hp0,add_zero]
    rw [hP_ej,← hwp,add_sub_cancel_left];exact hp0
  conv_lhs=>rw [hdec,Matrix.mulVec_add]
  conv_rhs=>rw [hdec,Matrix.mulVec_add]
  rw [hP_fix _ h1, hP_zero _ h2, add_zero, Matrix.mulVec_add,
      hP_fix _ (hg_inv _ h1), hP_zero _ (hP_inv_perp _ h2), add_zero]
private lemma herm_proj_std {n : ℕ} (W : Submodule ℂ (Fin n → ℂ)) :
    ∃ (P : Matrix (Fin n) (Fin n) ℂ),
      P * P = P ∧
      (∀ v, P.mulVec v ∈ W) ∧
      (∀ v ∈ W, P.mulVec v = v) ∧
      (∀ g : Matrix (Fin n) (Fin n) ℂ,
        (∀ i j, starRingEnd ℂ (g i j) = g i j) →
        g.transpose * g = 1 →
        (∀ v ∈ W, g.mulVec v ∈ W) →
        g * P = P * g):=by
  have h:=exists_herm_proj (1 : Matrix (Fin n) (Fin n) ℂ)
    (fun i j=>by by_cases hij : i = j<;>simp [Matrix.one_apply,hij,eq_comm])
    (fun v hv=>by
      have hre : (∑ i : Fin n, ((v i).re ^ 2 + (v i).im ^ 2)) = 0:=by
        have:=congr_arg Complex.re hv
        simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.re_sum,
          Complex.zero_re] at this
        have hterm : ∀ i : Fin n, (starRingEnd ℂ (v i) * v i).re = (v i).re ^ 2 + (v i).im ^ 2:=by
          intro i;simp [Complex.mul_re];ring
        simpa only [hterm] using this
      funext i
      have hi:=(Finset.sum_eq_zero_iff_of_nonneg (fun j _=>by positivity : ∀ j ∈ Finset.univ, (0 : ℝ) ≤ (v j).re ^ 2 + (v j).im ^ 2)).mp hre i (Finset.mem_univ i)
      apply Complex.ext<;>simp<;>nlinarith)
    W
  obtain ⟨P, h1, h2, h3, h4⟩:=h
  exact ⟨P, h1, h2, h3, fun g hr ho hi=>h4 g hr (by simpa [Matrix.mul_one] using ho) hi⟩
private lemma isIrreducible_of_comm_scalar {n : ℕ} (S : Set (Matrix (Fin n) (Fin n) ℂ))
    (hreal : ∀ g ∈ S, ∀ i j, starRingEnd ℂ (g i j) = g i j)
    (horth : ∀ g ∈ S, g.transpose * g = 1)
    (hcomm : ∀ P : Matrix (Fin n) (Fin n) ℂ, (∀ g ∈ S, g * P = P * g) → ∃ c : ℂ, P = c • 1) :
    ∀ W : Submodule ℂ (Fin n → ℂ), (∀ g ∈ S, ∀ v ∈ W, g.mulVec v ∈ W) → W = ⊥ ∨ W = ⊤:=by
  intro W hW
  obtain ⟨P, hP_idem, hP_mem, hP_fix, hP_comm⟩:=herm_proj_std W
  obtain ⟨c, hc⟩:=hcomm P (fun g hg=>hP_comm g (hreal g hg) (horth g hg) (hW g hg))
  by_cases hn : n = 0
  · subst hn;left;exact Subsingleton.elim W ⊥
  have hc2 : c * c = c:=by
    rw [hc,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul] at hP_idem
    have h00:=congr_arg (fun M=>M ⟨0, by omega⟩ ⟨0, by omega⟩) hP_idem
    simpa [Matrix.one_apply] using h00
  have hcases : c = 0 ∨ c = 1:=by
    rcases mul_eq_zero.mp (show c * (c - 1) = 0 by linear_combination hc2) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases hcases with rfl | rfl
  · left;ext v;simp only [Submodule.mem_bot];constructor
    · intro hv;have:=hP_fix v hv;rw [hc,zero_smul,Matrix.zero_mulVec] at this;exact this.symm
    · rintro rfl;exact W.zero_mem
  · right;ext v;simp only [Submodule.mem_top,iff_true]
    have:=hP_mem v;rw [hc,one_smul,Matrix.one_mulVec] at this;exact this
private instance : Fintype F9 :=
  Fintype.ofEquiv (ZMod 3 × ZMod 3)
    { toFun:=fun p => ⟨p.1, p.2⟩
      invFun:=fun z=>(z.re, z.im)
      left_inv:=fun _=>rfl
      right_inv:=fun ⟨_, _⟩=>rfl }
private lemma f9_center_triv : ∀ z : F9, z * f9Conj z = 1 → z ^ 3 = 1 → z = 1:=by
  decide
private def f9Inv (x : F9) : F9 :=
  let n : ZMod 3:=x.re * x.re + x.im * x.im
  ⟨x.re * n, -x.im * n⟩
private lemma f9_mul_inv (x : F9) (hx : x ≠ 0) : x * f9Inv x = 1:=by
  revert x;decide
private lemma f9_inv_mul (x : F9) (hx : x ≠ 0) : f9Inv x * x = 1:=by
  revert x;decide
private lemma f9_mul_zero_eq (x y : F9) (h : x * y = 0) : x = 0 ∨ y = 0:=by
  revert x y;decide
private lemma f9_conj_mul (x y : F9) : f9Conj (x * y) = f9Conj x * f9Conj y:=by
  revert x y;decide
private lemma f9_conj_add (x y : F9) : f9Conj (x + y) = f9Conj x + f9Conj y:=by
  revert x y;decide
private lemma f9_conj_inv (x : F9) : f9Conj (f9Inv x) = f9Inv (f9Conj x):=by
  revert x;decide
private lemma f9_herm_comm (u v : Fin 3 → F9) :
    (∑ i : Fin 3, f9Conj (u i) * v i) = f9Conj (∑ i : Fin 3, f9Conj (v i) * u i):=by
  simp only [Fin.sum_univ_three,f9_conj_add,f9_conj_mul]
  have hinv : ∀ x : F9, f9Conj (f9Conj x) = x:=by decide
  simp only [hinv,mul_comm]
private lemma f9_herm_map (A : Matrix (Fin 3) (Fin 3) F9) (hA : f9CT A * A = 1) (u v : Fin 3 → F9) :
    (∑ i : Fin 3, f9Conj (A.mulVec u i) * A.mulVec v i) =
    ∑ i : Fin 3, f9Conj (u i) * v i:=by
  have hterm : ∀ i j : Fin 3, (f9CT A * A) i j = if i = j then 1 else 0:=by
    intro i j;have:=congr_fun (congr_fun hA i) j;simpa [Matrix.one_apply] using this
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,f9_conj_add,f9_conj_mul] at hterm ⊢
  have h1:=hterm 0 0;have h2:=hterm 0 1;have h3:=hterm 0 2
  have h4:=hterm 1 0;have h5:=hterm 1 1;have h6:=hterm 1 2
  have h7:=hterm 2 0;have h8:=hterm 2 1;have h9:=hterm 2 2
  simp only [Matrix.mul_apply, f9CT, Matrix.transpose_apply, Matrix.map_apply,
    Fin.sum_univ_three, Fin.isValue, ↓reduceIte, Fin.reduceEq] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  linear_combination
    (f9Conj (u 0) * v 0) * h1 + (f9Conj (u 0) * v 1) * h2 + (f9Conj (u 0) * v 2) * h3 +
    (f9Conj (u 1) * v 0) * h4 + (f9Conj (u 1) * v 1) * h5 + (f9Conj (u 1) * v 2) * h6 +
    (f9Conj (u 2) * v 0) * h7 + (f9Conj (u 2) * v 1) * h8 + (f9Conj (u 2) * v 2) * h9
private lemma f9_isUnit_ne_zero {x : F9} (hx : x ≠ 0) : IsUnit x :=
  ⟨⟨x, f9Inv x, f9_mul_inv x hx, f9_inv_mul x hx⟩, rfl⟩
private lemma f9_mul_left_cancel {a b c : F9} (ha : a ≠ 0) (h : a * b = a * c) : b = c:=by
  have:=congr_arg (f9Inv a * ·) h
  simpa [← mul_assoc,f9_inv_mul a ha] using this
private lemma f9_sub_eq_zero_of_mul_eq {a b : F9} (ha : a ≠ 0) (h : a * b = 0) : b = 0:=by
  rcases f9_mul_zero_eq a b h with rfl | rfl
  · exact absurd rfl ha
  · rfl
private def g2B_int : Fin 14 → Matrix (Fin 7) (Fin 7) ℤ
  | ⟨0, _⟩=>Matrix.of ![
![0,0,0,0,0,0,0],
![0,0,0,0,-1,0,0],
![0,0,0,1,0,0,0],
![0,0,-1,0,0,0,0],
![0,1,0,0,0,0,0],
![0,0,0,0,0,0,0],
![0,0,0,0,0,0,0]
  ]
  | ⟨1, _⟩=>Matrix.of ![
![0,0,0,0,0,0,0],
![0,0,0,1,0,0,0],
![0,0,0,0,1,0,0],
![0,-1,0,0,0,0,0],
![0,0,-1,0,0,0,0],
![0,0,0,0,0,0,0],
![0,0,0,0,0,0,0]
  ]
  | ⟨2, _⟩=>Matrix.of ![
![0,0,0,0,0,0,0],
![0,0,0,0,0,0,1],
![0,0,0,0,0,1,0],
![0,0,0,0,0,0,0],
![0,0,0,0,0,0,0],
![0,0,-1,0,0,0,0],
![0,-1,0,0,0,0,0]
  ]
  | ⟨3, _⟩=>Matrix.of ![
![0,0,0,0,0,0,0],
![0,0,0,0,0,-1,0],
![0,0,0,0,0,0,1],
![0,0,0,0,0,0,0],
![0,0,0,0,0,0,0],
![0,1,0,0,0,0,0],
![0,0,-1,0,0,0,0]
  ]
  | ⟨4, _⟩=>Matrix.of ![
![0,0,0,0,0,0,0],
![0,0,-1,0,0,0,0],
![0,1,0,0,0,0,0],
![0,0,0,0,1,0,0],
![0,0,0,-1,0,0,0],
![0,0,0,0,0,0,0],
![0,0,0,0,0,0,0]
  ]
  | ⟨5, _⟩=>Matrix.of ![
![0,0,0,0,0,0,0],
![0,0,0,0,0,0,0],
![0,0,0,0,0,0,0],
![0,0,0,0,0,0,1],
![0,0,0,0,0,1,0],
![0,0,0,0,-1,0,0],
![0,0,0,-1,0,0,0]
  ]
  | ⟨6, _⟩=>Matrix.of ![
![0,0,0,0,0,0,0],
![0,0,0,0,0,0,0],
![0,0,0,0,0,0,0],
![0,0,0,0,0,-1,0],
![0,0,0,0,0,0,1],
![0,0,0,1,0,0,0],
![0,0,0,0,-1,0,0]
  ]
  | ⟨7, _⟩=>Matrix.of ![
![0,0,0,0,0,0,0],
![0,0,1,0,0,0,0],
![0,-1,0,0,0,0,0],
![0,0,0,0,0,0,0],
![0,0,0,0,0,0,0],
![0,0,0,0,0,0,1],
![0,0,0,0,0,-1,0]
  ]
  | ⟨8, _⟩=>Matrix.of ![
![0,1,0,0,0,0,0],
![-1,0,0,0,0,0,0],
![0,0,0,0,0,0,0],
![0,0,0,0,0,0,-1],
![0,0,0,0,0,0,0],
![0,0,0,0,0,0,0],
![0,0,0,1,0,0,0]
  ]
  | ⟨9, _⟩=>Matrix.of ![
![0,0,1,0,0,0,0],
![0,0,0,0,0,0,0],
![-1,0,0,0,0,0,0],
![0,0,0,0,0,1,0],
![0,0,0,0,0,0,0],
![0,0,0,-1,0,0,0],
![0,0,0,0,0,0,0]
  ]
  | ⟨10, _⟩=>Matrix.of ![
![0,0,0,1,0,0,0],
![0,0,0,0,0,0,1],
![0,0,0,0,0,0,0],
![-1,0,0,0,0,0,0],
![0,0,0,0,0,0,0],
![0,0,0,0,0,0,0],
![0,-1,0,0,0,0,0]
  ]
  | ⟨11, _⟩=>Matrix.of ![
![0,0,0,0,1,0,0],
![0,0,0,0,0,-1,0],
![0,0,0,0,0,0,0],
![0,0,0,0,0,0,0],
![-1,0,0,0,0,0,0],
![0,1,0,0,0,0,0],
![0,0,0,0,0,0,0]
  ]
  | ⟨12, _⟩=>Matrix.of ![
![0,0,0,0,0,1,0],
![0,0,0,0,1,0,0],
![0,0,0,0,0,0,0],
![0,0,0,0,0,0,0],
![0,-1,0,0,0,0,0],
![-1,0,0,0,0,0,0],
![0,0,0,0,0,0,0]
  ]
  | ⟨13, _⟩=>Matrix.of ![
![0,0,0,0,0,0,1],
![0,0,0,-1,0,0,0],
![0,0,0,0,0,0,0],
![0,1,0,0,0,0,0],
![0,0,0,0,0,0,0],
![0,0,0,0,0,0,0],
![-1,0,0,0,0,0,0]
  ]
private def g2B (k : Fin 14) : Matrix (Fin 7) (Fin 7) ℂ :=
  (g2B_int k).map (Int.cast : ℤ → ℂ)
private lemma g2B_real (k : Fin 14) (i j : Fin 7) : starRingEnd ℂ (g2B k i j) = g2B k i j:=by
  simp [g2B]
private lemma mem_g2_iff (D : Matrix (Fin 7) (Fin 7) ℂ) :
    D ∈ g2LieSubmodule ↔
      (∀ i j : Fin 7, D j i = -D i j) ∧
      D 1 2 = -D 3 4 + D 5 6 ∧
      D 1 3 = D 2 4 - D 0 6 ∧
      D 1 4 = -D 2 3 + D 0 5 ∧
      D 1 5 = -D 2 6 - D 0 4 ∧
      D 1 6 = D 2 5 + D 0 3 ∧
      D 3 5 = -D 4 6 + D 0 2 ∧
      D 3 6 = D 4 5 - D 0 1:=by
  constructor
  · intro hD
    have he : ∀ a b c : Fin 7,
        (D.mulVec (octCross (Pi.single a 1) (Pi.single b 1))) c =
        (octCross (D.mulVec (Pi.single a 1)) (Pi.single b 1) +
         octCross (Pi.single a 1) (D.mulVec (Pi.single b 1))) c :=
      fun a b c=>congr_fun (hD (Pi.single a 1) (Pi.single b 1)) c
    have hDmv : ∀ a r : Fin 7, D.mulVec (Pi.single a 1) r = D r a:=by
      intro a r;simp [Matrix.mulVec,dotProduct,Pi.single_apply]
    have hmv : ∀ (a b c : Fin 7) (s : ℂ),
        octCross (Pi.single a 1) (Pi.single b 1) = s • Pi.single c 1 →
        ∀ r : Fin 7, (D.mulVec (octCross (Pi.single a 1) (Pi.single b 1))) r = s * D r c:=by
      intro a b c s hs r;rw [hs,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,hDmv]
    have ho01 : octCross (Pi.single 0 1) (Pi.single 1 1) = (1 : ℂ) • Pi.single 2 1:=by funext i;fin_cases i<;>simp [octCross,Pi.single_apply]
    have ho12 : octCross (Pi.single 1 1) (Pi.single 2 1) = (1 : ℂ) • Pi.single 0 1:=by funext i;fin_cases i<;>simp [octCross,Pi.single_apply]
    have ho20 : octCross (Pi.single 2 1) (Pi.single 0 1) = (1 : ℂ) • Pi.single 1 1:=by funext i;fin_cases i<;>simp [octCross,Pi.single_apply]
    have ho03 : octCross (Pi.single 0 1) (Pi.single 3 1) = (1 : ℂ) • Pi.single 4 1:=by funext i;fin_cases i<;>simp [octCross,Pi.single_apply]
    have ho34 : octCross (Pi.single 3 1) (Pi.single 4 1) = (1 : ℂ) • Pi.single 0 1:=by funext i;fin_cases i<;>simp [octCross,Pi.single_apply]
    have ho40 : octCross (Pi.single 4 1) (Pi.single 0 1) = (1 : ℂ) • Pi.single 3 1:=by funext i;fin_cases i<;>simp [octCross,Pi.single_apply]
    have ho06 : octCross (Pi.single 0 1) (Pi.single 6 1) = (1 : ℂ) • Pi.single 5 1:=by funext i;fin_cases i<;>simp [octCross,Pi.single_apply]
    have ho65 : octCross (Pi.single 6 1) (Pi.single 5 1) = (1 : ℂ) • Pi.single 0 1:=by funext i;fin_cases i<;>simp [octCross,Pi.single_apply]
    have ho50 : octCross (Pi.single 5 1) (Pi.single 0 1) = (1 : ℂ) • Pi.single 6 1:=by funext i;fin_cases i<;>simp [octCross,Pi.single_apply]
    have ho13 : octCross (Pi.single 1 1) (Pi.single 3 1) = (1 : ℂ) • Pi.single 5 1:=by funext i;fin_cases i<;>simp [octCross,Pi.single_apply]
    have ho14 : octCross (Pi.single 1 1) (Pi.single 4 1) = (1 : ℂ) • Pi.single 6 1:=by funext i;fin_cases i<;>simp [octCross,Pi.single_apply]
    have ho23 : octCross (Pi.single 2 1) (Pi.single 3 1) = (1 : ℂ) • Pi.single 6 1:=by funext i;fin_cases i<;>simp [octCross,Pi.single_apply]
    have ho25 : octCross (Pi.single 2 1) (Pi.single 5 1) = (1 : ℂ) • Pi.single 4 1:=by funext i;fin_cases i<;>simp [octCross,Pi.single_apply]
    have ho02 : octCross (Pi.single 0 1) (Pi.single 2 1) = (-1 : ℂ) • Pi.single 1 1:=by funext i;fin_cases i<;>simp [octCross,Pi.single_apply]
    have ho04 : octCross (Pi.single 0 1) (Pi.single 4 1) = (-1 : ℂ) • Pi.single 3 1:=by funext i;fin_cases i<;>simp [octCross,Pi.single_apply]
    have ho05 : octCross (Pi.single 0 1) (Pi.single 5 1) = (-1 : ℂ) • Pi.single 6 1:=by funext i;fin_cases i<;>simp [octCross,Pi.single_apply]
    have ho10 : octCross (Pi.single 1 1) (Pi.single 0 1) = (-1 : ℂ) • Pi.single 2 1:=by funext i;fin_cases i<;>simp [octCross,Pi.single_apply]
    have ho15 : octCross (Pi.single 1 1) (Pi.single 5 1) = (-1 : ℂ) • Pi.single 3 1:=by funext i;fin_cases i<;>simp [octCross,Pi.single_apply]
    have ho16 : octCross (Pi.single 1 1) (Pi.single 6 1) = (-1 : ℂ) • Pi.single 4 1:=by funext i;fin_cases i<;>simp [octCross,Pi.single_apply]
    have ho24 : octCross (Pi.single 2 1) (Pi.single 4 1) = (-1 : ℂ) • Pi.single 5 1:=by funext i;fin_cases i<;>simp [octCross,Pi.single_apply]
    have ho26 : octCross (Pi.single 2 1) (Pi.single 6 1) = (-1 : ℂ) • Pi.single 3 1:=by funext i;fin_cases i<;>simp [octCross,Pi.single_apply]
    have ho30 : octCross (Pi.single 3 1) (Pi.single 0 1) = (-1 : ℂ) • Pi.single 4 1:=by funext i;fin_cases i<;>simp [octCross,Pi.single_apply]
    have ho31 : octCross (Pi.single 3 1) (Pi.single 1 1) = (-1 : ℂ) • Pi.single 5 1:=by funext i;fin_cases i<;>simp [octCross,Pi.single_apply]
    have ho32 : octCross (Pi.single 3 1) (Pi.single 2 1) = (-1 : ℂ) • Pi.single 6 1:=by funext i;fin_cases i<;>simp [octCross,Pi.single_apply]
    have ho35 : octCross (Pi.single 3 1) (Pi.single 5 1) = (1 : ℂ) • Pi.single 1 1:=by funext i;fin_cases i<;>simp [octCross,Pi.single_apply]
    have ho36 : octCross (Pi.single 3 1) (Pi.single 6 1) = (1 : ℂ) • Pi.single 2 1:=by funext i;fin_cases i<;>simp [octCross,Pi.single_apply]
    have ho41 : octCross (Pi.single 4 1) (Pi.single 1 1) = (-1 : ℂ) • Pi.single 6 1:=by funext i;fin_cases i<;>simp [octCross,Pi.single_apply]
    have ho42 : octCross (Pi.single 4 1) (Pi.single 2 1) = (1 : ℂ) • Pi.single 5 1:=by funext i;fin_cases i<;>simp [octCross,Pi.single_apply]
    have hd0 : D 0 0 = 0:=by
      have h1:=he 0 1 2;rw [hmv _ _ _ _ ho01] at h1;simp [octCross,hDmv,Pi.single_apply] at h1
      have h2:=he 1 2 0;rw [hmv _ _ _ _ ho12] at h2;simp [octCross,hDmv,Pi.single_apply] at h2
      have h3:=he 2 0 1;rw [hmv _ _ _ _ ho20] at h3;simp [octCross,hDmv,Pi.single_apply] at h3
      linear_combination -(h1 + h3) / 2
    have hd1 : D 1 1 = 0:=by
      have h1:=he 0 1 2;rw [hmv _ _ _ _ ho01] at h1;simp [octCross,hDmv,Pi.single_apply] at h1
      have h2:=he 1 2 0;rw [hmv _ _ _ _ ho12] at h2;simp [octCross,hDmv,Pi.single_apply] at h2
      have h3:=he 2 0 1;rw [hmv _ _ _ _ ho20] at h3;simp [octCross,hDmv,Pi.single_apply] at h3
      linear_combination -(h1 + h2) / 2
    have hd2 : D 2 2 = 0:=by
      have h1:=he 0 1 2;rw [hmv _ _ _ _ ho01] at h1;simp [octCross,hDmv,Pi.single_apply] at h1
      have h2:=he 1 2 0;rw [hmv _ _ _ _ ho12] at h2;simp [octCross,hDmv,Pi.single_apply] at h2
      have h3:=he 2 0 1;rw [hmv _ _ _ _ ho20] at h3;simp [octCross,hDmv,Pi.single_apply] at h3
      linear_combination -(h2 + h3) / 2
    have hd3 : D 3 3 = 0:=by
      have h1:=he 0 3 4;rw [hmv _ _ _ _ ho03] at h1;simp [octCross,hDmv,Pi.single_apply] at h1
      have h2:=he 3 4 0;rw [hmv _ _ _ _ ho34] at h2;simp [octCross,hDmv,Pi.single_apply] at h2
      have h3:=he 4 0 3;rw [hmv _ _ _ _ ho40] at h3;simp [octCross,hDmv,Pi.single_apply] at h3
      linear_combination -(h1 + h2) / 2
    have hd4 : D 4 4 = 0:=by
      have h1:=he 0 3 4;rw [hmv _ _ _ _ ho03] at h1;simp [octCross,hDmv,Pi.single_apply] at h1
      have h2:=he 3 4 0;rw [hmv _ _ _ _ ho34] at h2;simp [octCross,hDmv,Pi.single_apply] at h2
      have h3:=he 4 0 3;rw [hmv _ _ _ _ ho40] at h3;simp [octCross,hDmv,Pi.single_apply] at h3
      linear_combination -(h2 + h3) / 2
    have hd5 : D 5 5 = 0:=by
      have h1:=he 0 6 5;rw [hmv _ _ _ _ ho06] at h1;simp [octCross,hDmv,Pi.single_apply] at h1
      have h2:=he 6 5 0;rw [hmv _ _ _ _ ho65] at h2;simp [octCross,hDmv,Pi.single_apply] at h2
      have h3:=he 5 0 6;rw [hmv _ _ _ _ ho50] at h3;simp [octCross,hDmv,Pi.single_apply] at h3
      linear_combination -(h2 + h3) / 2
    have hd6 : D 6 6 = 0:=by
      have h1:=he 0 6 5;rw [hmv _ _ _ _ ho06] at h1;simp [octCross,hDmv,Pi.single_apply] at h1
      have h2:=he 6 5 0;rw [hmv _ _ _ _ ho65] at h2;simp [octCross,hDmv,Pi.single_apply] at h2
      have h3:=he 5 0 6;rw [hmv _ _ _ _ ho50] at h3;simp [octCross,hDmv,Pi.single_apply] at h3
      linear_combination -(h1 + h2) / 2
    have hsk : ∀ i j : Fin 7, D j i = -D i j:=by
      intro i j
      have s01 : D 1 0 = -D 0 1:=by have h:=he 0 2 0;rw [hmv _ _ _ _ ho02] at h;simp [octCross,hDmv,Pi.single_apply] at h;first | linear_combination h | linear_combination -h
      have s02 : D 2 0 = -D 0 2:=by have h:=he 0 1 0;rw [hmv _ _ _ _ ho01] at h;simp [octCross,hDmv,Pi.single_apply] at h;first | linear_combination h | linear_combination -h
      have s03 : D 3 0 = -D 0 3:=by have h:=he 0 4 0;rw [hmv _ _ _ _ ho04] at h;simp [octCross,hDmv,Pi.single_apply] at h;first | linear_combination h | linear_combination -h
      have s04 : D 4 0 = -D 0 4:=by have h:=he 0 3 0;rw [hmv _ _ _ _ ho03] at h;simp [octCross,hDmv,Pi.single_apply] at h;first | linear_combination h | linear_combination -h
      have s05 : D 5 0 = -D 0 5:=by have h:=he 0 6 0;rw [hmv _ _ _ _ ho06] at h;simp [octCross,hDmv,Pi.single_apply] at h;first | linear_combination h | linear_combination -h
      have s06 : D 6 0 = -D 0 6:=by have h:=he 0 5 0;rw [hmv _ _ _ _ ho05] at h;simp [octCross,hDmv,Pi.single_apply] at h;first | linear_combination h | linear_combination -h
      have s12 : D 2 1 = -D 1 2:=by have h:=he 1 0 1;rw [hmv _ _ _ _ ho10] at h;simp [octCross,hDmv,Pi.single_apply] at h;first | linear_combination h | linear_combination -h
      have s13 : D 3 1 = -D 1 3:=by have h:=he 1 5 1;rw [hmv _ _ _ _ ho15] at h;simp [octCross,hDmv,Pi.single_apply] at h;first | linear_combination h | linear_combination -h
      have s14 : D 4 1 = -D 1 4:=by have h:=he 1 6 1;rw [hmv _ _ _ _ ho16] at h;simp [octCross,hDmv,Pi.single_apply] at h;first | linear_combination h | linear_combination -h
      have s15 : D 5 1 = -D 1 5:=by have h:=he 1 3 1;rw [hmv _ _ _ _ ho13] at h;simp [octCross,hDmv,Pi.single_apply] at h;first | linear_combination h | linear_combination -h
      have s16 : D 6 1 = -D 1 6:=by have h:=he 1 4 1;rw [hmv _ _ _ _ ho14] at h;simp [octCross,hDmv,Pi.single_apply] at h;first | linear_combination h | linear_combination -h
      have s23 : D 3 2 = -D 2 3:=by have h:=he 2 6 2;rw [hmv _ _ _ _ ho26] at h;simp [octCross,hDmv,Pi.single_apply] at h;first | linear_combination h | linear_combination -h
      have s24 : D 4 2 = -D 2 4:=by have h:=he 2 5 2;rw [hmv _ _ _ _ ho25] at h;simp [octCross,hDmv,Pi.single_apply] at h;first | linear_combination h | linear_combination -h
      have s25 : D 5 2 = -D 2 5:=by have h:=he 2 4 2;rw [hmv _ _ _ _ ho24] at h;simp [octCross,hDmv,Pi.single_apply] at h;first | linear_combination h | linear_combination -h
      have s26 : D 6 2 = -D 2 6:=by have h:=he 2 3 2;rw [hmv _ _ _ _ ho23] at h;simp [octCross,hDmv,Pi.single_apply] at h;first | linear_combination h | linear_combination -h
      have s34 : D 4 3 = -D 3 4:=by have h:=he 3 0 3;rw [hmv _ _ _ _ ho30] at h;simp [octCross,hDmv,Pi.single_apply] at h;first | linear_combination h | linear_combination -h
      have s35 : D 5 3 = -D 3 5:=by have h:=he 3 1 3;rw [hmv _ _ _ _ ho31] at h;simp [octCross,hDmv,Pi.single_apply] at h;first | linear_combination h | linear_combination -h
      have s36 : D 6 3 = -D 3 6:=by have h:=he 3 2 3;rw [hmv _ _ _ _ ho32] at h;simp [octCross,hDmv,Pi.single_apply] at h;first | linear_combination h | linear_combination -h
      have s45 : D 5 4 = -D 4 5:=by have h:=he 4 2 4;rw [hmv _ _ _ _ ho42] at h;simp [octCross,hDmv,Pi.single_apply] at h;first | linear_combination h | linear_combination -h
      have s46 : D 6 4 = -D 4 6:=by have h:=he 4 1 4;rw [hmv _ _ _ _ ho41] at h;simp [octCross,hDmv,Pi.single_apply] at h;first | linear_combination h | linear_combination -h
      have s56 : D 6 5 = -D 5 6:=by have h:=he 5 0 5;rw [hmv _ _ _ _ ho50] at h;simp [octCross,hDmv,Pi.single_apply] at h;first | linear_combination h | linear_combination -h
      fin_cases i<;>fin_cases j <;>
        simp [hd0, hd1, hd2, hd3, hd4, hd5, hd6,
              s01, s02, s03, s04, s05, s06, s12, s13, s14, s15, s16,
              s23, s24, s25, s26, s34, s35, s36, s45, s46, s56]
    refine ⟨hsk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h:=he 1 3 6;rw [hmv _ _ _ _ ho13] at h;simp [octCross,hDmv,Pi.single_apply] at h
      rw [hsk 1 2,hsk 3 4,hsk 5 6] at h;linear_combination h
    · have h:=he 0 1 4;rw [hmv _ _ _ _ ho01] at h;simp [octCross,hDmv,Pi.single_apply] at h
      rw [hsk 0 6,hsk 1 3,hsk 2 4] at h;linear_combination h
    · have h:=he 0 1 3;rw [hmv _ _ _ _ ho01] at h;simp [octCross,hDmv,Pi.single_apply] at h
      rw [hsk 0 5,hsk 1 4,hsk 2 3] at h;linear_combination -h
    · have h:=he 0 1 6;rw [hmv _ _ _ _ ho01] at h;simp [octCross,hDmv,Pi.single_apply] at h
      rw [hsk 0 4,hsk 1 5,hsk 2 6] at h;linear_combination -h
    · have h:=he 0 1 5;rw [hmv _ _ _ _ ho01] at h;simp [octCross,hDmv,Pi.single_apply] at h
      rw [hsk 0 3,hsk 1 6,hsk 2 5] at h;linear_combination h
    · have h:=he 0 3 6;rw [hmv _ _ _ _ ho03] at h;simp [octCross,hDmv,Pi.single_apply] at h
      rw [hsk 0 2,hsk 3 5,hsk 4 6] at h;linear_combination -h
    · have h:=he 0 3 5;rw [hmv _ _ _ _ ho03] at h;simp [octCross,hDmv,Pi.single_apply] at h
      rw [hsk 0 1,hsk 3 6,hsk 4 5] at h;linear_combination h
  · rintro ⟨hskew, h12, h13, h14, h15, h16, h35, h36⟩ u v
    have hdiag : ∀ i : Fin 7, D i i = 0:=fun i=>by have:=hskew i i;linear_combination this / 2
    have s10:=hskew 0 1;have s20:=hskew 0 2;have s30:=hskew 0 3;have s40:=hskew 0 4
    have s50:=hskew 0 5;have s60:=hskew 0 6;have s21:=hskew 1 2;have s31:=hskew 1 3
    have s41:=hskew 1 4;have s51:=hskew 1 5;have s61:=hskew 1 6;have s32:=hskew 2 3
    have s42:=hskew 2 4;have s52:=hskew 2 5;have s62:=hskew 2 6;have s43:=hskew 3 4
    have s53:=hskew 3 5;have s63:=hskew 3 6;have s54:=hskew 4 5;have s64:=hskew 4 6
    have s65:=hskew 5 6
    have hmv0 : ∀ w : Fin 7 → ℂ, D.mulVec w 0 = D 0 1 * w 1 + D 0 2 * w 2 + D 0 3 * w 3 + D 0 4 * w 4 + D 0 5 * w 5 + D 0 6 * w 6:=fun w=>by
      simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_seven,hdiag,s10,s20,s30,s40,s50,s60,s21,s31,s41,s51,s61,s32,s42,s52,s62,s43,s53,s63,s54,s64,s65];ring
    have hmv1 : ∀ w : Fin 7 → ℂ, D.mulVec w 1 = -D 0 1 * w 0 + D 1 2 * w 2 + D 1 3 * w 3 + D 1 4 * w 4 + D 1 5 * w 5 + D 1 6 * w 6:=fun w=>by
      simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_seven,hdiag,s10,s20,s30,s40,s50,s60,s21,s31,s41,s51,s61,s32,s42,s52,s62,s43,s53,s63,s54,s64,s65];ring
    have hmv2 : ∀ w : Fin 7 → ℂ, D.mulVec w 2 = -D 0 2 * w 0 - D 1 2 * w 1 + D 2 3 * w 3 + D 2 4 * w 4 + D 2 5 * w 5 + D 2 6 * w 6:=fun w=>by
      simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_seven,hdiag,s10,s20,s30,s40,s50,s60,s21,s31,s41,s51,s61,s32,s42,s52,s62,s43,s53,s63,s54,s64,s65];ring
    have hmv3 : ∀ w : Fin 7 → ℂ, D.mulVec w 3 = -D 0 3 * w 0 - D 1 3 * w 1 - D 2 3 * w 2 + D 3 4 * w 4 + D 3 5 * w 5 + D 3 6 * w 6:=fun w=>by
      simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_seven,hdiag,s10,s20,s30,s40,s50,s60,s21,s31,s41,s51,s61,s32,s42,s52,s62,s43,s53,s63,s54,s64,s65];ring
    have hmv4 : ∀ w : Fin 7 → ℂ, D.mulVec w 4 = -D 0 4 * w 0 - D 1 4 * w 1 - D 2 4 * w 2 - D 3 4 * w 3 + D 4 5 * w 5 + D 4 6 * w 6:=fun w=>by
      simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_seven,hdiag,s10,s20,s30,s40,s50,s60,s21,s31,s41,s51,s61,s32,s42,s52,s62,s43,s53,s63,s54,s64,s65];ring
    have hmv5 : ∀ w : Fin 7 → ℂ, D.mulVec w 5 = -D 0 5 * w 0 - D 1 5 * w 1 - D 2 5 * w 2 - D 3 5 * w 3 - D 4 5 * w 4 + D 5 6 * w 6:=fun w=>by
      simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_seven,hdiag,s10,s20,s30,s40,s50,s60,s21,s31,s41,s51,s61,s32,s42,s52,s62,s43,s53,s63,s54,s64,s65];ring
    have hmv6 : ∀ w : Fin 7 → ℂ, D.mulVec w 6 = -D 0 6 * w 0 - D 1 6 * w 1 - D 2 6 * w 2 - D 3 6 * w 3 - D 4 6 * w 4 - D 5 6 * w 5:=fun w=>by
      simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_seven,hdiag,s10,s20,s30,s40,s50,s60,s21,s31,s41,s51,s61,s32,s42,s52,s62,s43,s53,s63,s54,s64,s65];ring
    funext i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Pi.add_apply,octCross,hmv0,hmv1,hmv2,hmv3,hmv4,hmv5,hmv6,h12,h13,h14,h15,h16,h35,h36];ring)
private def g2Coord (D : Matrix (Fin 7) (Fin 7) ℂ) : Fin 14 → ℂ
  | ⟨0, _⟩=>D 2 3 | ⟨1, _⟩=>D 2 4 | ⟨2, _⟩=>D 2 5 | ⟨3, _⟩=>D 2 6
  | ⟨4, _⟩=>D 3 4 | ⟨5, _⟩=>D 4 5 | ⟨6, _⟩=>D 4 6 | ⟨7, _⟩=>D 5 6
  | ⟨8, _⟩=>D 0 1 | ⟨9, _⟩=>D 0 2 | ⟨10, _⟩=>D 0 3 | ⟨11, _⟩=>D 0 4
  | ⟨12, _⟩=>D 0 5 | ⟨13, _⟩=>D 0 6
private def g2FromCoord (c : Fin 14 → ℂ) : Matrix (Fin 7) (Fin 7) ℂ :=
  ∑ k : Fin 14, c k • g2B k
private lemma g2B_mem (k : Fin 14) : g2B k ∈ g2LieSubmodule:=by
  have hsk : ((List.finRange 14).all fun r=>(List.finRange 7).all fun i=>(List.finRange 7).all fun j =>
      g2B_int r j i == -g2B_int r i j) = true:=by decide
  have heq : ((List.finRange 14).all fun r =>
      (g2B_int r 1 2 == -g2B_int r 3 4 + g2B_int r 5 6) &&
      (g2B_int r 1 3 == g2B_int r 2 4 - g2B_int r 0 6) &&
      (g2B_int r 1 4 == -g2B_int r 2 3 + g2B_int r 0 5) &&
      (g2B_int r 1 5 == -g2B_int r 2 6 - g2B_int r 0 4) &&
      (g2B_int r 1 6 == g2B_int r 2 5 + g2B_int r 0 3) &&
      (g2B_int r 3 5 == -g2B_int r 4 6 + g2B_int r 0 2) &&
      (g2B_int r 3 6 == g2B_int r 4 5 - g2B_int r 0 1)) = true:=by decide
  have hk:=(List.all_eq_true.mp heq) k (List.mem_finRange k)
  simp only [Bool.and_eq_true,beq_iff_eq] at hk
  rw [mem_g2_iff]
  refine ⟨fun i j => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have:=beq_iff_eq.mp ((List.all_eq_true.mp ((List.all_eq_true.mp ((List.all_eq_true.mp hsk) k (List.mem_finRange k))) i (List.mem_finRange i))) j (List.mem_finRange j))
    simpa [g2B] using congr_arg (Int.cast : ℤ → ℂ) this
  · simpa [g2B] using congr_arg (Int.cast : ℤ → ℂ) hk.1.1.1.1.1.1
  · simpa [g2B] using congr_arg (Int.cast : ℤ → ℂ) hk.1.1.1.1.1.2
  · simpa [g2B] using congr_arg (Int.cast : ℤ → ℂ) hk.1.1.1.1.2
  · simpa [g2B] using congr_arg (Int.cast : ℤ → ℂ) hk.1.1.1.2
  · simpa [g2B] using congr_arg (Int.cast : ℤ → ℂ) hk.1.1.2
  · simpa [g2B] using congr_arg (Int.cast : ℤ → ℂ) hk.1.2
  · simpa [g2B] using congr_arg (Int.cast : ℤ → ℂ) hk.2
private lemma g2FromCoord_mem (c : Fin 14 → ℂ) : g2FromCoord c ∈ g2LieSubmodule :=
  g2LieSubmodule.sum_mem fun k _=>g2LieSubmodule.smul_mem (c k) (g2B_mem k)
private lemma g2FromCoord_add (u v : Fin 14 → ℂ) :
    g2FromCoord (u + v) = g2FromCoord u + g2FromCoord v:=by
  simp [g2FromCoord,add_smul,Finset.sum_add_distrib]
private lemma g2FromCoord_smul (c : ℂ) (u : Fin 14 → ℂ) :
    g2FromCoord (c • u) = c • g2FromCoord u:=by
  simp [g2FromCoord,smul_smul,Finset.smul_sum]
private lemma g2Coord_g2FromCoord (c : Fin 14 → ℂ) : g2Coord (g2FromCoord c) = c:=by
  funext k;fin_cases k <;>
    simp [g2Coord,g2FromCoord,g2B,g2B_int,Fin.sum_univ_succ]
private lemma g2_eq_of_coords {M D : Matrix (Fin 7) (Fin 7) ℂ}
    (hM : M ∈ g2LieSubmodule) (hD : D ∈ g2LieSubmodule) (hc : g2Coord M = g2Coord D) : M = D:=by
  obtain ⟨hsk1, a12, a13, a14, a15, a16, a35, a36⟩:=(mem_g2_iff M).mp hM
  obtain ⟨hsk2, b12, b13, b14, b15, b16, b35, b36⟩:=(mem_g2_iff D).mp hD
  have hd1 : ∀ i : Fin 7, M i i = 0:=fun i=>by have:=hsk1 i i;linear_combination this / 2
  have hd2 : ∀ i : Fin 7, D i i = 0:=fun i=>by have:=hsk2 i i;linear_combination this / 2
  have c0 : M 2 3 = D 2 3:=congr_fun hc 0
  have c1 : M 2 4 = D 2 4:=congr_fun hc 1
  have c2 : M 2 5 = D 2 5:=congr_fun hc 2
  have c3 : M 2 6 = D 2 6:=congr_fun hc 3
  have c4 : M 3 4 = D 3 4:=congr_fun hc 4
  have c5 : M 4 5 = D 4 5:=congr_fun hc 5
  have c6 : M 4 6 = D 4 6:=congr_fun hc 6
  have c7 : M 5 6 = D 5 6:=congr_fun hc 7
  have c8 : M 0 1 = D 0 1:=congr_fun hc 8
  have c9 : M 0 2 = D 0 2:=congr_fun hc 9
  have c10 : M 0 3 = D 0 3:=congr_fun hc 10
  have c11 : M 0 4 = D 0 4:=congr_fun hc 11
  have c12 : M 0 5 = D 0 5:=congr_fun hc 12
  have c13 : M 0 6 = D 0 6:=congr_fun hc 13
  have h12 : M 1 2 = D 1 2:=by rw [a12,b12,c4,c7]
  have h13 : M 1 3 = D 1 3:=by rw [a13,b13,c1,c13]
  have h14 : M 1 4 = D 1 4:=by rw [a14,b14,c0,c12]
  have h15 : M 1 5 = D 1 5:=by rw [a15,b15,c3,c11]
  have h16 : M 1 6 = D 1 6:=by rw [a16,b16,c2,c10]
  have h35 : M 3 5 = D 3 5:=by rw [a35,b35,c6,c9]
  have h36 : M 3 6 = D 3 6:=by rw [a36,b36,c5,c8]
  have hupper : ∀ r s : Fin 7, r < s → M r s = D r s:=by
    intro r s hrs
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact absurd hrs (by decide)
      | exact c0 | exact c1 | exact c2 | exact c3 | exact c4 | exact c5 | exact c6
      | exact c7 | exact c8 | exact c9 | exact c10 | exact c11 | exact c12 | exact c13
      | exact h12 | exact h13 | exact h14 | exact h15 | exact h16 | exact h35 | exact h36
  ext i j
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact hupper i j hlt
  · rw [hd1,hd2]
  · rw [hsk1 j i,hsk2 j i,hupper j i hgt]
private lemma g2FromCoord_g2Coord {D : Matrix (Fin 7) (Fin 7) ℂ} (hD : D ∈ g2LieSubmodule) :
    g2FromCoord (g2Coord D) = D :=
  g2_eq_of_coords (g2FromCoord_mem _) hD (g2Coord_g2FromCoord _)
private def g2Coords : g2LieSubmodule ≃ₗ[ℂ] (Fin 14 → ℂ) where
  toFun:=fun D=>g2Coord D.1
  map_add':=fun A B=>by funext k;fin_cases k<;>simp [g2Coord]
  map_smul':=fun c A=>by funext k;fin_cases k<;>simp [g2Coord]
  invFun:=fun c => ⟨g2FromCoord c, g2FromCoord_mem c⟩
  left_inv:=fun D=>Subtype.ext (g2FromCoord_g2Coord D.2)
  right_inv:=g2Coord_g2FromCoord
private lemma dim_g2 : Module.finrank ℂ g2LieSubmodule = 14:=by
  rw [g2Coords.finrank_eq,Module.finrank_fin_fun]
private def sl3Coords : sl3LieSubmodule ≃ₗ[ℂ] (Fin 8 → ℂ) where
  toFun:=fun D k=>g2Coord D.1 ⟨k.1, by omega⟩
  map_add':=fun A B=>by funext k;fin_cases k<;>simp [g2Coord]
  map_smul':=fun c A=>by funext k;fin_cases k<;>simp [g2Coord]
  invFun:=fun c => ⟨∑ k : Fin 8, c k • g2B ⟨k.1, by omega⟩, by
    refine ⟨g2LieSubmodule.sum_mem fun k _=>g2LieSubmodule.smul_mem _ (g2B_mem _), ?_⟩
    funext i;rw [Matrix.sum_mulVec]
    have h0 : ∀ k : Fin 8, (g2B ⟨k.1, by omega⟩).mulVec (Pi.single 0 1) = 0:=by
      intro k;funext j;fin_cases k<;>fin_cases j <;>
        simp [Matrix.mulVec,dotProduct,Pi.single_apply,g2B,g2B_int]
    simp [Matrix.mulVec,dotProduct,Finset.sum_apply,h0]
    have h0e : ∀ (k : Fin 8) (j : Fin 7), g2B ⟨k.1, by omega⟩ j 0 = 0:=by
      intro k j;have:=congr_fun (h0 k) j
      simpa [Matrix.mulVec,dotProduct,Pi.single_apply] using this
    simp [h0e]⟩
  left_inv:=fun D=>by
    apply Subtype.ext
    have h0 : ∀ j : Fin 7, D.1 j 0 = 0:=fun j=>by
      simpa [Matrix.mulVec,dotProduct,Pi.single_apply] using congr_fun D.2.2 j
    obtain ⟨hsk, _, _, _, _, _, _, _⟩:=(mem_g2_iff D.1).mp D.2.1
    have hrow0 : ∀ j : Fin 7, D.1 0 j = 0:=fun j=>by rw [← neg_eq_zero,← hsk,h0]
    have hrec:=g2FromCoord_g2Coord D.2.1
    rw [← hrec];unfold g2FromCoord
    have htail : ∀ k : Fin 14, 8 ≤ k.1 → g2Coord D.1 k = 0:=by
      intro k hk
      fin_cases k
      · exact absurd hk (by decide)
      · exact absurd hk (by decide)
      · exact absurd hk (by decide)
      · exact absurd hk (by decide)
      · exact absurd hk (by decide)
      · exact absurd hk (by decide)
      · exact absurd hk (by decide)
      · exact absurd hk (by decide)
      · exact hrow0 1
      · exact hrow0 2
      · exact hrow0 3
      · exact hrow0 4
      · exact hrow0 5
      · exact hrow0 6
    calc ∑ k : Fin 8, g2Coord D.1 ⟨k.1, by omega⟩ • g2B ⟨k.1, by omega⟩
        = ∑ k ∈ Finset.univ.filter (fun k : Fin 14=>k.1 < 8), g2Coord D.1 k • g2B k:=by
          refine Finset.sum_bij (fun k _ => ⟨k.1, by omega⟩) ?_ ?_ ?_ ?_
          · intro k _;simp
          · intro a _ b _ h;exact Fin.ext (by simpa using congr_arg Fin.val h)
          · intro k hk;simp at hk;exact ⟨⟨k.1, hk⟩, Finset.mem_univ _, rfl⟩
          · intro _ _;rfl
      _ = ∑ k : Fin 14, g2Coord D.1 k • g2B k:=by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
          simp only [Finset.mem_filter,Finset.mem_univ,true_and,not_lt] at hk
          rw [htail k hk,zero_smul]
  right_inv:=fun c=>by
    funext k;fin_cases k<;>simp [g2Coord,g2B,g2B_int,Fin.sum_univ_eight]
private lemma dim_sl3 : Module.finrank ℂ sl3LieSubmodule = 8:=by
  rw [sl3Coords.finrank_eq,Module.finrank_fin_fun]
private lemma sl3_bracket :
    ∀ X ∈ sl3LieSubmodule, ∀ Y ∈ sl3LieSubmodule, X * Y - Y * X ∈ sl3LieSubmodule:=by
  intro X hX Y hY
  refine ⟨fun u v => ?_, ?_⟩
  · have hXY : (X * Y).mulVec (octCross u v) =
        octCross ((X * Y).mulVec u) v + octCross (X.mulVec u) (Y.mulVec v) +
        octCross (Y.mulVec u) (X.mulVec v) + octCross u ((X * Y).mulVec v):=by
      rw [← Matrix.mulVec_mulVec, hY.1 u v, Matrix.mulVec_add, hX.1, hX.1,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      abel
    have hYX : (Y * X).mulVec (octCross u v) =
        octCross ((Y * X).mulVec u) v + octCross (Y.mulVec u) (X.mulVec v) +
        octCross (X.mulVec u) (Y.mulVec v) + octCross u ((Y * X).mulVec v):=by
      rw [← Matrix.mulVec_mulVec, hX.1 u v, Matrix.mulVec_add, hY.1, hY.1,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      abel
    rw [Matrix.sub_mulVec,hXY,hYX,Matrix.sub_mulVec,Matrix.sub_mulVec]
    have hsubL : ∀ a b c : Fin 7 → ℂ, octCross (a - b) c = octCross a c - octCross b c:=by
      intro a b c;funext i;fin_cases i<;>simp [octCross]<;>ring
    have hsubR : ∀ a b c : Fin 7 → ℂ, octCross a (b - c) = octCross a b - octCross a c:=by
      intro a b c;funext i;fin_cases i<;>simp [octCross]<;>ring
    rw [hsubL,hsubR];abel
  · rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hY.2, hX.2, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_self]
/-- Adjoint action of `g ∈ G₂(ℂ)` on `𝔤₂(ℂ)` in the basis `g2B`. -/
private lemma conj_mem_g2 {g : Matrix (Fin 7) (Fin 7) ℂ} (hg : IsG2 g)
    {X : Matrix (Fin 7) (Fin 7) ℂ} (hX : X ∈ g2LieSubmodule) :
    g * X * g⁻¹ ∈ g2LieSubmodule:=by
  have hinv_g : g⁻¹ * g = 1:=Matrix.nonsing_inv_mul g ((Matrix.isUnit_iff_isUnit_det g).mp hg.1)
  have hg_inv : g * g⁻¹ = 1:=Matrix.mul_nonsing_inv g ((Matrix.isUnit_iff_isUnit_det g).mp hg.1)
  have hginv_g2 : ∀ u v : Fin 7 → ℂ, octCross (g⁻¹.mulVec u) (g⁻¹.mulVec v) = g⁻¹.mulVec (octCross u v):=by
    intro u v
    have:=hg.2 (g⁻¹.mulVec u) (g⁻¹.mulVec v)
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hg_inv,Matrix.one_mulVec,Matrix.one_mulVec] at this
    have h2:=congr_arg g⁻¹.mulVec this
    rw [Matrix.mulVec_mulVec,hinv_g,Matrix.one_mulVec] at h2
    exact h2.symm
  intro u v
  have h1 : (g * X * g⁻¹).mulVec (octCross u v) =
      g.mulVec (X.mulVec (g⁻¹.mulVec (octCross u v))):=by
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  rw [h1,← hginv_g2,hX,Matrix.mulVec_add,← hg.2,← hg.2]
  congr 1<;>rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  · congr 1;rw [Matrix.mulVec_mulVec,hg_inv,Matrix.one_mulVec]
  · congr 1;rw [Matrix.mulVec_mulVec,hg_inv,Matrix.one_mulVec]
private noncomputable def g2AdMatrix (g : Matrix (Fin 7) (Fin 7) ℂ) : Matrix (Fin 14) (Fin 14) ℂ :=
  Matrix.of fun i j=>g2Coord (g * g2B j * g⁻¹) i
private lemma g2AdMatrix_mulVec {g : Matrix (Fin 7) (Fin 7) ℂ} (hg : IsG2 g)
    {X : Matrix (Fin 7) (Fin 7) ℂ} (hX : X ∈ g2LieSubmodule) :
    (g2AdMatrix g).mulVec (g2Coord X) = g2Coord (g * X * g⁻¹):=by
  have hXeq:=g2FromCoord_g2Coord hX
  conv_rhs=>rw [← hXeq,g2FromCoord,Matrix.mul_sum,Matrix.sum_mul]
  funext i
  rw [show g2Coord (∑ k : Fin 14, g * (g2Coord X k • g2B k) * g⁻¹) i =
      ∑ k : Fin 14, g2Coord X k * g2Coord (g * g2B k * g⁻¹) i from by
    have : (∑ k : Fin 14, g * (g2Coord X k • g2B k) * g⁻¹) =
        ∑ k : Fin 14, g2Coord X k • (g * g2B k * g⁻¹) :=
      Finset.sum_congr rfl fun k _=>by rw [Matrix.mul_smul,Matrix.smul_mul]
    rw [this];fin_cases i<;>simp [g2Coord,Matrix.sum_apply]<;>ring]
  simp [g2AdMatrix,Matrix.mulVec,dotProduct,mul_comm]
private lemma g2AdMatrix_mul {g h : Matrix (Fin 7) (Fin 7) ℂ} (hg : IsG2 g) (hh : IsG2 h) :
    g2AdMatrix (g * h) = g2AdMatrix g * g2AdMatrix h:=by
  ext i j
  have hinv : (g * h)⁻¹ = h⁻¹ * g⁻¹ :=
    Matrix.mul_inv_rev g h
  have hmem:=conj_mem_g2 hh (g2B_mem j)
  have h1:=congr_fun (g2AdMatrix_mulVec hg hmem) i
  have hmul : g * (h * g2B j * h⁻¹) * g⁻¹ = (g * h) * g2B j * (g * h)⁻¹:=by
    rw [hinv];simp [Matrix.mul_assoc]
  rw [hmul] at h1
  rw [show (g2AdMatrix g * g2AdMatrix h) i j = ((g2AdMatrix g).mulVec (g2Coord (h * g2B j * h⁻¹))) i by
    simp [Matrix.mul_apply,Matrix.mulVec,dotProduct,g2AdMatrix]]
  exact h1.symm
private lemma g2AdMatrix_real {g : Matrix (Fin 7) (Fin 7) ℂ}
    (hr : ∀ i j, starRingEnd ℂ (g i j) = g i j)
    (ho : g.transpose * g = 1) (i j : Fin 14) :
    starRingEnd ℂ (g2AdMatrix g i j) = g2AdMatrix g i j:=by
  have hinv : g⁻¹ = g.transpose:=Matrix.inv_eq_left_inv ho
  simp only [g2AdMatrix,Matrix.of_apply,hinv]
  fin_cases i <;>
    simp [g2Coord,Matrix.mul_apply,Matrix.transpose_apply,map_sum,map_mul,hr,g2B_real]
private lemma g2AdMatrix_of_orth {g : Matrix (Fin 7) (Fin 7) ℂ} (ho : g.transpose * g = 1) :
    g2AdMatrix g = Matrix.of fun i j=>g2Coord (g * g2B j * g.transpose) i:=by
  have hinv : g⁻¹ = g.transpose:=by
    exact Matrix.inv_eq_left_inv ho
  ext i j;simp [g2AdMatrix,hinv]
private def G_frob_int : Matrix (Fin 14) (Fin 14) ℤ:=Matrix.of ![
![2,0,0,0,0,0,0,0,0,0,0,0,-1,0],
![0,2,0,0,0,0,0,0,0,0,0,0,0,-1],
![0,0,2,0,0,0,0,0,0,0,1,0,0,0],
![0,0,0,2,0,0,0,0,0,0,0,1,0,0],
![0,0,0,0,2,0,0,-1,0,0,0,0,0,0],
![0,0,0,0,0,2,0,0,-1,0,0,0,0,0],
![0,0,0,0,0,0,2,0,0,-1,0,0,0,0],
![0,0,0,0,-1,0,0,2,0,0,0,0,0,0],
![0,0,0,0,0,-1,0,0,2,0,0,0,0,0],
![0,0,0,0,0,0,-1,0,0,2,0,0,0,0],
![0,0,1,0,0,0,0,0,0,0,2,0,0,0],
![0,0,0,1,0,0,0,0,0,0,0,2,0,0],
![-1,0,0,0,0,0,0,0,0,0,0,0,2,0],
![0,-1,0,0,0,0,0,0,0,0,0,0,0,2]
]
private def G_frob : Matrix (Fin 14) (Fin 14) ℂ :=
  G_frob_int.map (Int.cast : ℤ → ℂ)
private lemma G_frob_eq_trace (i j : Fin 14) :
    2 * G_frob i j = ∑ a : Fin 7, ∑ b : Fin 7, g2B i a b * g2B j a b:=by
  have h : ∀ r s : Fin 14, 2 * G_frob_int r s = ∑ a : Fin 7, ∑ b : Fin 7, g2B_int r a b * g2B_int s a b:=by decide
  have hc:=congr_arg (Int.cast : ℤ → ℂ) (h i j)
  simpa [G_frob,g2B,Int.cast_mul,Int.cast_sum,Int.cast_ofNat] using hc
private lemma G_frob_herm (i j : Fin 14) : starRingEnd ℂ (G_frob i j) = G_frob j i:=by
  have h : ((List.finRange 14).all fun a=>(List.finRange 14).all fun b=>G_frob_int a b == G_frob_int b a) = true:=by decide
  have hij:=beq_iff_eq.mp ((List.all_eq_true.mp ((List.all_eq_true.mp h) i (List.mem_finRange i))) j (List.mem_finRange j))
  simp [G_frob,hij]
private lemma G_frob_pos (v : Fin 14 → ℂ)
    (hv : (∑ i : Fin 14, ∑ j : Fin 14, starRingEnd ℂ (v i) * G_frob i j * v j) = 0) :
    v = 0:=by
  let M : Matrix (Fin 7) (Fin 7) ℂ:=g2FromCoord v
  have hsum : 2 * (∑ i : Fin 14, ∑ j : Fin 14, starRingEnd ℂ (v i) * G_frob i j * v j) =
      ∑ a : Fin 7, ∑ b : Fin 7, starRingEnd ℂ (M a b) * M a b:=by
    calc 2 * (∑ i, ∑ j, starRingEnd ℂ (v i) * G_frob i j * v j)
        = ∑ i, ∑ j, starRingEnd ℂ (v i) * (2 * G_frob i j) * v j:=by
          rw [Finset.mul_sum];refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum];refine Finset.sum_congr rfl fun j _=>by ring
      _ = ∑ i, ∑ j, ∑ a, ∑ b, starRingEnd ℂ (v i) * g2B i a b * (g2B j a b * v j):=by
          refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _ => ?_
          rw [G_frob_eq_trace,Finset.mul_sum,Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum,Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _=>by ring
      _ = ∑ a, ∑ b, (∑ i, starRingEnd ℂ (v i) * g2B i a b) * (∑ j, v j * g2B j a b):=by
          conv_lhs =>
            arg 2;ext i;rw [Finset.sum_comm]
            arg 2;ext a;rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          conv_lhs=>arg 2;ext a;rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _=>by ring
      _ = ∑ a, ∑ b, starRingEnd ℂ (M a b) * M a b:=by
          refine Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _ => ?_
          simp only [M, g2FromCoord, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            map_sum, map_mul, g2B_real]
  rw [hv,mul_zero] at hsum
  have hre : (∑ a : Fin 7, ∑ b : Fin 7, ((M a b).re ^ 2 + (M a b).im ^ 2)) = 0:=by
    have:=congr_arg Complex.re hsum.symm
    simp only [Complex.re_sum,Complex.zero_re] at this
    have ht : ∀ a b : Fin 7, (starRingEnd ℂ (M a b) * M a b).re = (M a b).re ^ 2 + (M a b).im ^ 2:=by
      intro a b;simp [Complex.mul_re];ring
    simpa only [ht] using this
  have hM0 : M = 0:=by
    ext a b
    have ha:=(Finset.sum_eq_zero_iff_of_nonneg (fun i _=>Finset.sum_nonneg fun j _=>by positivity : ∀ i ∈ Finset.univ, (0 : ℝ) ≤ ∑ j, ((M i j).re ^ 2 + (M i j).im ^ 2))).mp hre a (Finset.mem_univ a)
    have hb:=(Finset.sum_eq_zero_iff_of_nonneg (fun j _=>by positivity : ∀ j ∈ Finset.univ, (0 : ℝ) ≤ (M a j).re ^ 2 + (M a j).im ^ 2)).mp ha b (Finset.mem_univ b)
    apply Complex.ext<;>simp<;>nlinarith
  calc v = g2Coord (g2FromCoord v):=(g2Coord_g2FromCoord v).symm
    _ = g2Coord 0:=by change g2Coord M = _;rw [hM0]
    _ = 0:=by funext k;fin_cases k<;>simp [g2Coord]
private lemma g2AdMatrix_pres_Gfrob {g : Matrix (Fin 7) (Fin 7) ℂ}
    (hg : IsG2 g) (ho : g.transpose * g = 1) :
    (g2AdMatrix g).transpose * G_frob * g2AdMatrix g = G_frob:=by
  have hgt : g * g.transpose = 1:=mul_eq_one_comm.mp ho
  have hinv : g⁻¹ = g.transpose:=Matrix.inv_eq_left_inv ho
  have htr : ∀ A B : Matrix (Fin 7) (Fin 7) ℂ,
      (∑ a : Fin 7, ∑ b : Fin 7, (g * A * g.transpose) a b * (g * B * g.transpose) a b) =
      ∑ a : Fin 7, ∑ b : Fin 7, A a b * B a b:=by
    intro A B
    have hl : ∀ X Y : Matrix (Fin 7) (Fin 7) ℂ,
        (∑ a, ∑ b, X a b * Y a b) = (X.transpose * Y).trace:=by
      intro X Y;simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply]
      exact Finset.sum_comm
    rw [hl,hl,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose]
    calc (g * (A.transpose * g.transpose) * (g * B * g.transpose)).trace
        = (g * (A.transpose * (g.transpose * g) * B) * g.transpose).trace:=by
          congr 1;simp only [Matrix.mul_assoc]
      _ = (g * (A.transpose * B) * g.transpose).trace:=by rw [ho,Matrix.mul_one]
      _ = (g.transpose * g * (A.transpose * B)).trace:=by
          rw [Matrix.trace_mul_comm];simp only [Matrix.mul_assoc]
      _ = (A.transpose * B).trace:=by rw [ho,Matrix.one_mul]
  ext i j
  have h2 : 2 * ((g2AdMatrix g).transpose * G_frob * g2AdMatrix g) i j = 2 * G_frob i j:=by
    rw [G_frob_eq_trace,← htr (g2B i) (g2B j)]
    have hgi : g * g2B i * g.transpose = g2FromCoord (fun r=>g2AdMatrix g r i):=by
      have:=g2FromCoord_g2Coord (conj_mem_g2 hg (g2B_mem i))
      rw [hinv] at this;simpa [g2AdMatrix,hinv] using this.symm
    have hgj : g * g2B j * g.transpose = g2FromCoord (fun r=>g2AdMatrix g r j):=by
      have:=g2FromCoord_g2Coord (conj_mem_g2 hg (g2B_mem j))
      rw [hinv] at this;simpa [g2AdMatrix,hinv] using this.symm
    rw [hgi,hgj]
    calc 2 * ((g2AdMatrix g).transpose * G_frob * g2AdMatrix g) i j
        = ∑ r, ∑ s, g2AdMatrix g r i * (2 * G_frob r s) * g2AdMatrix g s j:=by
          simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum,Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _=>Finset.sum_congr rfl fun s _=>by ring
      _ = ∑ r, ∑ s, ∑ a, ∑ b, g2AdMatrix g r i * g2B r a b * (g2AdMatrix g s j * g2B s a b):=by
          refine Finset.sum_congr rfl fun r _=>Finset.sum_congr rfl fun s _ => ?_
          rw [G_frob_eq_trace,Finset.mul_sum,Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum,Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _=>by ring
      _ = ∑ a, ∑ b, g2FromCoord (fun r=>g2AdMatrix g r i) a b *
                      g2FromCoord (fun s=>g2AdMatrix g s j) a b:=by
          have hsw4 : ∀ f : Fin 14 → Fin 14 → Fin 7 → Fin 7 → ℂ,
              (∑ r, ∑ s, ∑ a, ∑ b, f r s a b) = ∑ a, ∑ b, ∑ r, ∑ s, f r s a b:=by
            intro f
            calc (∑ r, ∑ s, ∑ a, ∑ b, f r s a b)
                = ∑ r, ∑ a, ∑ s, ∑ b, f r s a b:=Finset.sum_congr rfl fun _ _=>Finset.sum_comm
              _ = ∑ a, ∑ r, ∑ s, ∑ b, f r s a b:=Finset.sum_comm
              _ = ∑ a, ∑ r, ∑ b, ∑ s, f r s a b:=Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>Finset.sum_comm
              _ = ∑ a, ∑ b, ∑ r, ∑ s, f r s a b:=Finset.sum_congr rfl fun _ _=>Finset.sum_comm
          rw [hsw4]
          refine Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _ => ?_
          simp only [g2FromCoord, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
  exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) h2
/-- Convert a `G₂`-invariant subspace of `g2LieSubmodule` to a `g2AdMatrix`-invariant
subspace of `Fin 14 → ℂ` and apply `exists_herm_proj` with `G_frob`. -/
private lemma isAdIrreducible_of_comm_scalar (S : Set (Matrix (Fin 7) (Fin 7) ℂ))
    (hg2 : ∀ g ∈ S, IsG2 g)
    (hreal : ∀ g ∈ S, ∀ i j, starRingEnd ℂ (g i j) = g i j)
    (horth : ∀ g ∈ S, g.transpose * g = 1)
    (hcomm : ∀ P : Matrix (Fin 14) (Fin 14) ℂ,
      (∀ g ∈ S, g2AdMatrix g * P = P * g2AdMatrix g) → ∃ c : ℂ, P = c • 1) :
    ∀ L : Submodule ℂ (Matrix (Fin 7) (Fin 7) ℂ),
      L ≤ g2LieSubmodule →
      (∀ g ∈ S, ∀ X ∈ L, g * X * g⁻¹ ∈ L) →
      L = ⊥ ∨ L = g2LieSubmodule:=by
  intro L hL hLinv
  let W : Submodule ℂ (Fin 14 → ℂ) :=
    { carrier:={ v | g2FromCoord v ∈ L }
      zero_mem':=by simp [g2FromCoord,L.zero_mem]
      add_mem':=fun {u v} hu hv=>by
        show g2FromCoord (u + v) ∈ L;rw [g2FromCoord_add];exact L.add_mem hu hv
      smul_mem':=fun c {v} hv=>by
        show g2FromCoord (c • v) ∈ L;rw [g2FromCoord_smul];exact L.smul_mem c hv }
  have hWinv : ∀ g ∈ S, ∀ v ∈ W, (g2AdMatrix g).mulVec v ∈ W:=by
    intro g hg v hv
    show g2FromCoord ((g2AdMatrix g).mulVec v) ∈ L
    have hv' : v = g2Coord (g2FromCoord v):=(g2Coord_g2FromCoord v).symm
    rw [hv', g2AdMatrix_mulVec (hg2 g hg) (g2FromCoord_mem v),
        g2FromCoord_g2Coord (conj_mem_g2 (hg2 g hg) (g2FromCoord_mem v))]
    exact hLinv g hg _ hv
  obtain ⟨P, hP_idem, hP_mem, hP_fix, hP_comm⟩:=exists_herm_proj G_frob G_frob_herm G_frob_pos W
  obtain ⟨c, hc⟩:=hcomm P (fun g hg =>
    hP_comm (g2AdMatrix g) (g2AdMatrix_real (hreal g hg) (horth g hg))
      (g2AdMatrix_pres_Gfrob (hg2 g hg) (horth g hg)) (hWinv g hg))
  have hc2 : c * c = c:=by
    rw [hc,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul] at hP_idem
    simpa [Matrix.one_apply] using congr_arg (fun M=>M 0 0) hP_idem
  rcases mul_eq_zero.mp (show c * (c - 1) = 0 by linear_combination hc2) with h0 | h1
  · left;ext X;simp only [Submodule.mem_bot];constructor
    · intro hX
      have hv : g2Coord X ∈ W:=by
        show g2FromCoord (g2Coord X) ∈ L
        rw [g2FromCoord_g2Coord (hL hX)];exact hX
      have:=hP_fix _ hv;rw [hc,h0,zero_smul,Matrix.zero_mulVec] at this
      rw [← g2FromCoord_g2Coord (hL hX),← this];simp [g2FromCoord]
    · rintro rfl;exact L.zero_mem
  · right;have hc1 : c = 1:=sub_eq_zero.mp h1
    refine le_antisymm hL (fun X hX => ?_)
    have:=hP_mem (g2Coord X);rw [hc,hc1,one_smul,Matrix.one_mulVec] at this
    change g2FromCoord (g2Coord X) ∈ L at this
    rwa [g2FromCoord_g2Coord hX] at this
private def iso28 : Fin 28 → Fin 3 → F9:=fun i=>match i.1 with
  | 0=>![⟨0,0⟩,⟨1,0⟩,⟨1,2⟩]
  | 1=>![⟨0,0⟩,⟨1,0⟩,⟨2,2⟩]
  | 2=>![⟨0,0⟩,⟨1,0⟩,⟨1,1⟩]
  | 3=>![⟨0,0⟩,⟨1,0⟩,⟨2,1⟩]
  | 4=>![⟨1,0⟩,⟨0,0⟩,⟨1,2⟩]
  | 5=>![⟨1,0⟩,⟨0,0⟩,⟨2,2⟩]
  | 6=>![⟨1,0⟩,⟨0,0⟩,⟨1,1⟩]
  | 7=>![⟨1,0⟩,⟨0,0⟩,⟨2,1⟩]
  | 8=>![⟨1,0⟩,⟨1,0⟩,⟨1,0⟩]
  | 9=>![⟨1,0⟩,⟨1,0⟩,⟨2,0⟩]
  | 10=>![⟨1,0⟩,⟨1,0⟩,⟨0,2⟩]
  | 11=>![⟨1,0⟩,⟨1,0⟩,⟨0,1⟩]
  | 12=>![⟨1,0⟩,⟨2,0⟩,⟨1,0⟩]
  | 13=>![⟨1,0⟩,⟨2,0⟩,⟨2,0⟩]
  | 14=>![⟨1,0⟩,⟨2,0⟩,⟨0,2⟩]
  | 15=>![⟨1,0⟩,⟨2,0⟩,⟨0,1⟩]
  | 16=>![⟨1,0⟩,⟨0,2⟩,⟨1,0⟩]
  | 17=>![⟨1,0⟩,⟨0,2⟩,⟨2,0⟩]
  | 18=>![⟨1,0⟩,⟨0,2⟩,⟨0,2⟩]
  | 19=>![⟨1,0⟩,⟨0,2⟩,⟨0,1⟩]
  | 20=>![⟨1,0⟩,⟨1,2⟩,⟨0,0⟩]
  | 21=>![⟨1,0⟩,⟨2,2⟩,⟨0,0⟩]
  | 22=>![⟨1,0⟩,⟨0,1⟩,⟨1,0⟩]
  | 23=>![⟨1,0⟩,⟨0,1⟩,⟨2,0⟩]
  | 24=>![⟨1,0⟩,⟨0,1⟩,⟨0,2⟩]
  | 25=>![⟨1,0⟩,⟨0,1⟩,⟨0,1⟩]
  | 26=>![⟨1,0⟩,⟨1,1⟩,⟨0,0⟩]
  | _=>![⟨1,0⟩,⟨2,1⟩,⟨0,0⟩]
private def C7_int : Matrix (Fin 7) (Fin 28) ℤ:=Matrix.of ![
![1,1,1,1,-1,-1,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,1,1],
![1,-1,1,-1,0,0,0,0,1,-1,0,0,-1,1,0,0,0,0,1,-1,0,0,0,0,-1,1,0,0],
![-1,-1,1,1,0,0,0,0,0,0,-1,1,0,0,1,-1,1,-1,0,0,0,0,-1,1,0,0,0,0],
![0,0,0,0,1,-1,1,-1,1,-1,0,0,1,-1,0,0,1,-1,0,0,0,0,1,-1,0,0,0,0],
![0,0,0,0,1,1,-1,-1,0,0,1,-1,0,0,1,-1,0,0,1,-1,0,0,0,0,1,-1,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,-1,-1,-1,-1,1,1,1,1,1,1],
![0,0,0,0,0,0,0,0,1,1,1,1,-1,-1,-1,-1,0,0,0,0,1,-1,0,0,0,0,1,-1]
]
private def W28_int : Matrix (Fin 28) (Fin 28) ℤ:=Matrix.of ![
![0,-1,-1,1,1,1,1,1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,-1,-1,1,1,-1,-1,-1],
![-1,0,1,-1,1,1,1,1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,-1,-1,1,-1,1,-1,-1],
![-1,1,0,-1,1,1,1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1,1,-1,-1,1,-1,1,-1,-1,-1],
![1,-1,-1,0,1,1,1,1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1],
![1,1,1,1,0,-1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,1,1,-1,1,-1,1,1,1],
![1,1,1,1,-1,0,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1,-1,1,1,1,1,-1,-1,1,1,1],
![1,1,1,1,-1,1,0,-1,-1,1,1,-1,-1,1,1,-1,-1,1,1,-1,1,1,-1,1,1,-1,1,1],
![1,1,1,1,1,-1,-1,0,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,1,1,-1,1,-1,1,1],
![-1,1,-1,1,-1,1,-1,1,0,1,-1,-1,1,1,1,1,-1,1,-1,1,-1,1,-1,1,1,-1,-1,1],
![1,-1,1,-1,1,-1,1,-1,1,0,-1,-1,1,1,1,1,1,-1,1,-1,-1,1,1,-1,-1,1,-1,1],
![-1,-1,1,1,-1,-1,1,1,-1,-1,0,1,1,1,1,1,1,-1,-1,1,-1,1,-1,1,-1,1,-1,1],
![1,1,-1,-1,1,1,-1,-1,-1,-1,1,0,1,1,1,1,-1,1,1,-1,-1,1,1,-1,1,-1,-1,1],
![1,-1,1,-1,-1,1,-1,1,1,1,1,1,0,1,-1,-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1],
![-1,1,-1,1,1,-1,1,-1,1,1,1,1,1,0,-1,-1,1,-1,-1,1,1,-1,1,-1,1,-1,1,-1],
![1,1,-1,-1,-1,-1,1,1,1,1,1,1,-1,-1,0,1,-1,1,-1,1,1,-1,1,-1,-1,1,1,-1],
![-1,-1,1,1,1,1,-1,-1,1,1,1,1,-1,-1,1,0,1,-1,1,-1,1,-1,-1,1,1,-1,1,-1],
![1,1,-1,-1,-1,1,-1,1,-1,1,1,-1,-1,1,-1,1,0,1,-1,-1,-1,-1,1,1,1,1,1,1],
![-1,-1,1,1,1,-1,1,-1,1,-1,-1,1,1,-1,1,-1,1,0,-1,-1,-1,-1,1,1,1,1,1,1],
![-1,1,-1,1,-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,-1,-1,0,1,-1,-1,1,1,1,1,1,1],
![1,-1,1,-1,1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1,-1,1,0,-1,-1,1,1,1,1,1,1],
![-1,-1,-1,-1,1,1,1,1,-1,-1,-1,-1,1,1,1,1,-1,-1,-1,-1,0,-1,1,1,1,1,-1,1],
![-1,-1,-1,-1,1,1,1,1,1,1,1,1,-1,-1,-1,-1,-1,-1,-1,-1,-1,0,1,1,1,1,1,-1],
![-1,-1,1,1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1,1,1,1,1,1,1,0,1,-1,-1,-1,-1],
![1,1,-1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,-1,1,1,1,1,1,1,1,1,0,-1,-1,-1,-1],
![1,-1,1,-1,-1,-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1,1,1,1,1,-1,-1,0,1,-1,-1],
![-1,1,-1,1,1,1,-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1,1,1,1,-1,-1,1,0,-1,-1],
![-1,-1,-1,-1,1,1,1,1,-1,-1,-1,-1,1,1,1,1,1,1,1,1,-1,1,-1,-1,-1,-1,0,-1],
![-1,-1,-1,-1,1,1,1,1,1,1,1,1,-1,-1,-1,-1,1,1,1,1,1,-1,-1,-1,-1,-1,-1,0]
]
private def A_ref : Matrix (Fin 3) (Fin 3) F9:=Matrix.of ![
![⟨1,0⟩,⟨2,0⟩,⟨2,1⟩],
![⟨2,0⟩,⟨1,0⟩,⟨2,1⟩],
![⟨2,2⟩,⟨2,2⟩,⟨0,0⟩]
]
private def A_cyc : Matrix (Fin 3) (Fin 3) F9:=Matrix.of ![
![⟨0,0⟩,⟨1,0⟩,⟨0,0⟩],
![⟨0,0⟩,⟨0,0⟩,⟨1,0⟩],
![⟨1,0⟩,⟨0,0⟩,⟨0,0⟩]
]
private def A_diag : Matrix (Fin 3) (Fin 3) F9:=Matrix.of ![
![⟨0,1⟩,⟨0,0⟩,⟨0,0⟩],
![⟨0,0⟩,⟨0,2⟩,⟨0,0⟩],
![⟨0,0⟩,⟨0,0⟩,⟨1,0⟩]
]
private def M_ref2_int : Matrix (Fin 7) (Fin 7) ℤ:=Matrix.of ![
![0,1,1,-1,1,0,0],
![1,0,1,0,-1,-1,0],
![1,1,0,1,0,1,0],
![-1,0,1,0,-1,1,0],
![1,-1,0,-1,0,1,0],
![0,-1,1,1,1,0,0],
![0,0,0,0,0,0,-2]
]
private def M_cyc_int : Matrix (Fin 7) (Fin 7) ℤ:=Matrix.of ![
![1,0,0,0,0,0,0],
![0,0,0,1,0,0,0],
![0,0,0,0,1,0,0],
![0,0,0,0,0,0,1],
![0,0,0,0,0,1,0],
![0,0,1,0,0,0,0],
![0,1,0,0,0,0,0]
]
private def M_diag_int : Matrix (Fin 7) (Fin 7) ℤ:=Matrix.of ![
![1,0,0,0,0,0,0],
![0,0,-1,0,0,0,0],
![0,1,0,0,0,0,0],
![0,0,0,0,-1,0,0],
![0,0,0,1,0,0,0],
![0,0,0,0,0,-1,0],
![0,0,0,0,0,0,-1]
]
private def Ad_diag_int : Matrix (Fin 14) (Fin 14) ℤ:=Matrix.of ![
![1,0,0,0,0,0,0,0,0,0,0,0,-1,0],
![0,1,0,0,0,0,0,0,0,0,0,0,0,-1],
![0,0,0,1,0,0,0,0,0,0,0,1,0,0],
![0,0,-1,0,0,0,0,0,0,0,-1,0,0,0],
![0,0,0,0,1,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,1,0,0,-1,0,0,0,0],
![0,0,0,0,0,-1,0,0,1,0,0,0,0,0],
![0,0,0,0,0,0,0,1,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,-1,0,0,0,0],
![0,0,0,0,0,0,0,0,1,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,-1,0,0],
![0,0,0,0,0,0,0,0,0,0,1,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,-1,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,-1]
]
private def Ad_cyc_int : Matrix (Fin 14) (Fin 14) ℤ:=Matrix.of ![
![0,0,0,0,0,0,1,0,0,0,0,0,0,0],
![0,0,0,0,0,1,0,0,0,0,0,0,0,0],
![0,-1,0,0,0,0,0,0,0,0,0,0,0,0],
![1,0,0,0,0,0,0,0,0,0,0,0,-1,0],
![0,0,0,0,0,0,0,-1,0,0,0,0,0,0],
![0,0,-1,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,1,0,0,0,0,0,0,0,1,0,0],
![0,0,0,0,1,0,0,-1,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,1,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,1,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,1],
![0,0,0,0,0,0,0,0,0,0,0,0,1,0],
![0,0,0,0,0,0,0,0,0,1,0,0,0,0],
![0,0,0,0,0,0,0,0,1,0,0,0,0,0]
]
private def Ad_ref4_int : Matrix (Fin 14) (Fin 14) ℤ:=Matrix.of ![
![0,0,-1,-1,-2,1,-1,1,1,2,1,-2,1,0],
![0,0,0,-2,0,0,-2,0,-2,2,-2,-2,0,0],
![-2,2,-1,-1,0,-1,1,1,-1,0,1,0,1,-2],
![0,0,-2,0,0,-2,0,-2,2,0,-2,0,0,-2],
![0,0,1,-1,-2,-1,-1,1,1,0,1,0,-3,0],
![2,-2,-1,-1,0,-1,1,-1,-1,0,1,0,-1,2],
![0,0,2,0,0,2,0,-2,-2,0,2,0,0,-2],
![0,0,2,-2,0,-2,-2,0,2,0,2,0,0,0],
![2,-2,-1,1,0,-1,-1,1,-1,0,1,0,-1,0],
![2,2,1,-1,0,1,1,-1,-1,-2,1,-2,-1,-2],
![2,-2,1,-1,0,1,1,1,1,0,-1,0,-1,0],
![-2,-2,1,-1,0,1,1,1,-1,-2,1,-2,1,2],
![0,0,0,0,-4,0,0,2,0,0,0,0,2,0],
![0,0,-2,-2,0,2,-2,0,-2,0,-2,0,0,0]
]
private def f9Herm (u v : Fin 3 → F9) : F9 :=
  f9Conj (u 0) * v 0 + f9Conj (u 1) * v 1 + f9Conj (u 2) * v 2
private lemma f9Herm_eq_sum (u v : Fin 3 → F9) : f9Herm u v = ∑ i : Fin 3, f9Conj (u i) * v i:=by
  simp [f9Herm,Fin.sum_univ_three]
private def chi2 (z : F9) : ℤ :=
  if z = 0 then 0
  else if z.re = 0 ∨ z.im = 0 then 1
  else -1
private lemma chi2_mul (x y : F9) : chi2 (x * y) = chi2 x * chi2 y:=by
  revert x y;decide
private lemma chi2_conj (x : F9) : chi2 (f9Conj x) = chi2 x:=by
  revert x;decide
private lemma chi2_inv (x : F9) (hx : x ≠ 0) : chi2 (f9Inv x) = chi2 x:=by
  revert x;decide
private lemma chi2_sq (x : F9) (hx : x ≠ 0) : chi2 x * chi2 x = 1:=by
  revert x;decide
private def f9PsiIm (z : F9) : ℤ :=
  if z.im = 0 then 0 else if z.im = 1 then 1 else -1
private lemma f9_mul_conj_eq (x : F9) : x * f9Conj x = ⟨x.re * x.re + x.im * x.im, 0⟩:=by
  revert x;decide
private lemma f9PsiIm_mul_chi2 (x y : F9) (hx : x ≠ 0) :
    f9PsiIm (⟨x.re * x.re + x.im * x.im, 0⟩ * y) = chi2 x * f9PsiIm y:=by
  revert x y;decide
private lemma f9PsiIm_conj (z : F9) : f9PsiIm (f9Conj z) = -f9PsiIm z:=by
  revert z;decide
private def T28_fn (i j k : Fin 28) : ℤ :=
  let h1:=f9Herm (iso28 i) (iso28 j)
  let h2:=f9Herm (iso28 j) (iso28 k)
  let h3:=f9Herm (iso28 k) (iso28 i)
  f9PsiIm (h1 * h2 * h3)
private def firstNZ (v : Fin 3 → F9) : F9 :=
  if v 0 ≠ 0 then v 0 else if v 1 ≠ 0 then v 1 else v 2
private lemma firstNZ_ne_zero {v : Fin 3 → F9} (hv : v ≠ 0) : firstNZ v ≠ 0:=by
  unfold firstNZ
  by_cases h0 : v 0 ≠ 0
  · simp [h0]
  · simp only [h0,↓reduceIte]
    by_cases h1 : v 1 ≠ 0
    · simp [h1]
    · simp only [h1,↓reduceIte]
      intro h2;apply hv;funext i;fin_cases i<;>simp_all
private lemma firstNZ_smul (c : F9) (hc : c ≠ 0) (v : Fin 3 → F9) (hv : v ≠ 0) :
    firstNZ (c • v) = c * firstNZ v:=by
  unfold firstNZ;simp only [Pi.smul_apply,smul_eq_mul]
  by_cases h0 : v 0 ≠ 0
  · have hc0 : c * v 0 ≠ 0:=fun h=>(f9_mul_zero_eq c (v 0) h).elim hc h0
    simp [h0,hc0]
  · push_neg at h0;simp only [h0,mul_zero,ne_eq,not_true_eq_false,↓reduceIte]
    by_cases h1 : v 1 ≠ 0
    · have hc1 : c * v 1 ≠ 0:=fun h=>(f9_mul_zero_eq c (v 1) h).elim hc h1
      simp [h1,hc1]
    · push_neg at h1;simp [h1]
private lemma iso28_firstNZ_eq_one : ∀ i : Fin 28, firstNZ (iso28 i) = 1:=by
  decide
private lemma iso28_isIso : ∀ i : Fin 28, f9Herm (iso28 i) (iso28 i) = 0:=by
  decide
private lemma iso28_ne_zero : ∀ i : Fin 28, iso28 i ≠ 0:=by
  intro i h;have:=iso28_firstNZ_eq_one i;rw [h] at this;simp [firstNZ] at this
  exact absurd this (by decide)
private lemma iso28_injective : Function.Injective iso28:=by
  intro i j h
  have : ∀ a b : Fin 28, iso28 a = iso28 b → a = b:=by decide
  exact this i j h
private lemma iso28_surj (v : Fin 3 → F9) (hvnz : v ≠ 0) (hvis : f9Herm v v = 0)
    (hfnz : firstNZ v = 1) : ∃ i : Fin 28, iso28 i = v:=by
  have hall : ∀ a b c : F9,
      ¬(a = 0 ∧ b = 0 ∧ c = 0) →
      f9Conj a * a + f9Conj b * b + f9Conj c * c = 0 →
      (if a ≠ 0 then a else if b ≠ 0 then b else c) = 1 →
      ∃ i : Fin 28, iso28 i 0 = a ∧ iso28 i 1 = b ∧ iso28 i 2 = c:=by
    decide
  have h1 : ¬(v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0):=by
    rintro ⟨h0, h1, h2⟩;apply hvnz;funext i;fin_cases i<;>assumption
  have h2 : f9Conj (v 0) * v 0 + f9Conj (v 1) * v 1 + f9Conj (v 2) * v 2 = 0:=by
    simpa [f9Herm,Fin.sum_univ_three] using hvis
  obtain ⟨i, hi0, hi1, hi2⟩:=hall (v 0) (v 1) (v 2) h1 h2 hfnz
  exact ⟨i, by funext k;fin_cases k<;>assumption⟩
private lemma iso28_act_exists (A : SU33) (j : Fin 28) :
    ∃ k : Fin 28, iso28 k = f9Inv (firstNZ (A.1.1.mulVec (iso28 j))) • A.1.1.mulVec (iso28 j):=by
  have hnz : A.1.1.mulVec (iso28 j) ≠ 0:=by
    intro h
    have:=congr_arg (A.1⁻¹.1.mulVec) h
    rw [Matrix.mulVec_mulVec, show A.1⁻¹.1 * A.1.1 = 1 from congr_arg Units.val (inv_mul_cancel A.1),
        Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact iso28_ne_zero j this
  have hlam : firstNZ (A.1.1.mulVec (iso28 j)) ≠ 0:=firstNZ_ne_zero hnz
  have hinv_nz : f9Inv (firstNZ (A.1.1.mulVec (iso28 j))) ≠ 0:=fun h=>by
    have:=f9_mul_inv _ hlam;rw [h,mul_zero] at this;exact absurd this (by decide)
  set w:=f9Inv (firstNZ (A.1.1.mulVec (iso28 j))) • A.1.1.mulVec (iso28 j)
  have hwnz : w ≠ 0:=by
    intro h;apply hnz;funext i
    exact f9_sub_eq_zero_of_mul_eq hinv_nz (congr_fun h i)
  have hwis : f9Herm w w = 0:=by
    rw [f9Herm_eq_sum]
    simp only [w,Pi.smul_apply,smul_eq_mul,f9_conj_mul]
    have hfac : (∑ i : Fin 3, f9Conj (f9Inv (firstNZ (A.1.1.mulVec (iso28 j)))) *
        f9Conj (A.1.1.mulVec (iso28 j) i) * (f9Inv (firstNZ (A.1.1.mulVec (iso28 j))) *
        A.1.1.mulVec (iso28 j) i)) =
        (f9Conj (f9Inv (firstNZ (A.1.1.mulVec (iso28 j)))) * f9Inv (firstNZ (A.1.1.mulVec (iso28 j)))) *
        (∑ i : Fin 3, f9Conj (A.1.1.mulVec (iso28 j) i) * A.1.1.mulVec (iso28 j) i):=by
      rw [Finset.mul_sum];refine Finset.sum_congr rfl fun i _=>by ring
    rw [hfac,f9_herm_map A.1.1 A.2.1,← f9Herm_eq_sum,iso28_isIso j,mul_zero]
  have hwfnz : firstNZ w = 1:=by
    rw [firstNZ_smul _ hinv_nz _ hnz,f9_inv_mul _ hlam]
  exact iso28_surj w hwnz hwis hwfnz
private noncomputable def suPerm (A : SU33) (j : Fin 28) : Fin 28 :=
  Classical.choose (iso28_act_exists A j)
private noncomputable def suSgn (A : SU33) (j : Fin 28) : ℤ :=
  chi2 (firstNZ (A.1.1.mulVec (iso28 j)))
private lemma suPerm_spec (A : SU33) (j : Fin 28) :
    A.1.1.mulVec (iso28 j) = firstNZ (A.1.1.mulVec (iso28 j)) • iso28 (suPerm A j):=by
  have h:=Classical.choose_spec (iso28_act_exists A j)
  have hnz : A.1.1.mulVec (iso28 j) ≠ 0:=by
    intro h0
    have:=congr_arg (A.1⁻¹.1.mulVec) h0
    rw [Matrix.mulVec_mulVec, show A.1⁻¹.1 * A.1.1 = 1 from congr_arg Units.val (inv_mul_cancel A.1),
        Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact iso28_ne_zero j this
  have hlam:=firstNZ_ne_zero hnz
  calc A.1.1.mulVec (iso28 j)
      = (firstNZ (A.1.1.mulVec (iso28 j)) * f9Inv (firstNZ (A.1.1.mulVec (iso28 j)))) •
        A.1.1.mulVec (iso28 j):=by rw [f9_mul_inv _ hlam,one_smul]
    _ = firstNZ (A.1.1.mulVec (iso28 j)) • iso28 (suPerm A j):=by rw [mul_smul];exact congr_arg _ h.symm
private lemma suPerm_one (j : Fin 28) : suPerm 1 j = j:=by
  have h:=suPerm_spec 1 j
  have h1 : (1 : SU33).1.1.mulVec (iso28 j) = iso28 j:=Matrix.one_mulVec (iso28 j)
  rw [h1] at h
  rw [iso28_firstNZ_eq_one j,one_smul] at h
  exact (iso28_injective h).symm
private lemma suSgn_one (j : Fin 28) : suSgn 1 j = 1:=by
  simp [suSgn,iso28_firstNZ_eq_one];decide
private lemma suPerm_mul (A B : SU33) (j : Fin 28) :
    suPerm (A * B) j = suPerm A (suPerm B j):=by
  have hAB:=suPerm_spec (A * B) j
  have hB:=suPerm_spec B j
  have hA:=suPerm_spec A (suPerm B j)
  have h1 : (A * B).1.1.mulVec (iso28 j) =
      (firstNZ (B.1.1.mulVec (iso28 j)) * firstNZ (A.1.1.mulVec (iso28 (suPerm B j)))) •
      iso28 (suPerm A (suPerm B j)):=by
    calc (A * B).1.1.mulVec (iso28 j)
        = A.1.1.mulVec (B.1.1.mulVec (iso28 j)):=by
          show (A.1.1 * B.1.1).mulVec (iso28 j) = _
          rw [← Matrix.mulVec_mulVec]
      _ = A.1.1.mulVec (firstNZ (B.1.1.mulVec (iso28 j)) • iso28 (suPerm B j)) :=
          congr_arg A.1.1.mulVec hB
      _ = firstNZ (B.1.1.mulVec (iso28 j)) • (A.1.1.mulVec (iso28 (suPerm B j))):=Matrix.mulVec_smul _ _ _
      _ = firstNZ (B.1.1.mulVec (iso28 j)) • (firstNZ (A.1.1.mulVec (iso28 (suPerm B j))) • iso28 (suPerm A (suPerm B j))) :=
          congr_arg (firstNZ (B.1.1.mulVec (iso28 j)) • ·) hA
      _ = (firstNZ (B.1.1.mulVec (iso28 j)) * firstNZ (A.1.1.mulVec (iso28 (suPerm B j)))) • iso28 (suPerm A (suPerm B j)):=smul_smul _ _ _
  have hnz_eq:=hAB.symm.trans h1
  have hnzA : A.1.1.mulVec (iso28 (suPerm B j)) ≠ 0:=by
    intro h0;have:=congr_arg A.1⁻¹.1.mulVec h0
    rw [Matrix.mulVec_mulVec, show A.1⁻¹.1 * A.1.1 = 1 from congr_arg Units.val (inv_mul_cancel A.1),
        Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact iso28_ne_zero _ this
  have hnzB : B.1.1.mulVec (iso28 j) ≠ 0:=by
    intro h0;have:=congr_arg B.1⁻¹.1.mulVec h0
    rw [Matrix.mulVec_mulVec, show B.1⁻¹.1 * B.1.1 = 1 from congr_arg Units.val (inv_mul_cancel B.1),
        Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact iso28_ne_zero _ this
  have hlam_eq : firstNZ ((A * B).1.1.mulVec (iso28 j)) =
      firstNZ (B.1.1.mulVec (iso28 j)) * firstNZ (A.1.1.mulVec (iso28 (suPerm B j))):=by
    have:=congr_arg firstNZ h1
    rw [firstNZ_smul _ (fun h=>(f9_mul_zero_eq _ _ h).elim (firstNZ_ne_zero hnzB) (firstNZ_ne_zero hnzA))
          _ (iso28_ne_zero _), iso28_firstNZ_eq_one, mul_one] at this
    exact this
  rw [hlam_eq] at hnz_eq
  have hprod_nz : firstNZ (B.1.1.mulVec (iso28 j)) * firstNZ (A.1.1.mulVec (iso28 (suPerm B j))) ≠ 0 :=
    fun h=>(f9_mul_zero_eq _ _ h).elim (firstNZ_ne_zero hnzB) (firstNZ_ne_zero hnzA)
  apply iso28_injective;funext i
  exact f9_mul_left_cancel hprod_nz (congr_fun hnz_eq i)
private lemma suSgn_mul (A B : SU33) (j : Fin 28) :
    suSgn (A * B) j = suSgn A (suPerm B j) * suSgn B j:=by
  dsimp only [suSgn]
  have hB:=suPerm_spec B j
  have hnzA : A.1.1.mulVec (iso28 (suPerm B j)) ≠ 0:=by
    intro h0;have:=congr_arg A.1⁻¹.1.mulVec h0
    rw [Matrix.mulVec_mulVec, show A.1⁻¹.1 * A.1.1 = 1 from congr_arg Units.val (inv_mul_cancel A.1),
        Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact iso28_ne_zero _ this
  have hnzB : B.1.1.mulVec (iso28 j) ≠ 0:=by
    intro h0;have:=congr_arg B.1⁻¹.1.mulVec h0
    rw [Matrix.mulVec_mulVec, show B.1⁻¹.1 * B.1.1 = 1 from congr_arg Units.val (inv_mul_cancel B.1),
        Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact iso28_ne_zero _ this
  change chi2 (firstNZ ((A.1.1 * B.1.1).mulVec (iso28 j))) = _
  calc chi2 (firstNZ ((A.1.1 * B.1.1).mulVec (iso28 j)))
      = chi2 (firstNZ (A.1.1.mulVec (B.1.1.mulVec (iso28 j)))):=by rw [← Matrix.mulVec_mulVec]
    _ = chi2 (firstNZ (A.1.1.mulVec (firstNZ (B.1.1.mulVec (iso28 j)) • iso28 (suPerm B j)))) :=
        congr_arg (fun v=>chi2 (firstNZ (A.1.1.mulVec v))) hB
    _ = chi2 (firstNZ (firstNZ (B.1.1.mulVec (iso28 j)) • (A.1.1.mulVec (iso28 (suPerm B j))))):=by rw [Matrix.mulVec_smul]
    _ = chi2 (firstNZ (B.1.1.mulVec (iso28 j)) * firstNZ (A.1.1.mulVec (iso28 (suPerm B j)))):=by
        rw [firstNZ_smul _ (firstNZ_ne_zero hnzB) _ hnzA]
    _ = chi2 (firstNZ (A.1.1.mulVec (iso28 (suPerm B j)))) * chi2 (firstNZ (B.1.1.mulVec (iso28 j))):=by
        rw [chi2_mul,mul_comm]
private lemma suPerm_bijective (A : SU33) : Function.Bijective (suPerm A):=by
  refine Function.bijective_iff_has_inverse.mpr ⟨suPerm A⁻¹, ?_, ?_⟩
  · intro j;rw [← suPerm_mul,inv_mul_cancel,suPerm_one]
  · intro j;rw [← suPerm_mul,mul_inv_cancel,suPerm_one]
private lemma suSgn_sq (A : SU33) (j : Fin 28) : suSgn A j * suSgn A j = 1:=by
  apply chi2_sq;apply firstNZ_ne_zero
  intro h0;have:=congr_arg A.1⁻¹.1.mulVec h0
  rw [Matrix.mulVec_mulVec, show A.1⁻¹.1 * A.1.1 = 1 from congr_arg Units.val (inv_mul_cancel A.1),
      Matrix.one_mulVec, Matrix.mulVec_zero] at this
  exact iso28_ne_zero j this
private lemma suAct_pres_W28 (A : SU33) (i j : Fin 28) :
    suSgn A i * suSgn A j * W28_int (suPerm A i) (suPerm A j) = W28_int i j:=by
  have hi:=suPerm_spec A i;have hj:=suPerm_spec A j
  have hW_eq : ∀ a b : Fin 28, W28_int a b = chi2 (f9Herm (iso28 a) (iso28 b)):=by
    have h : ((List.finRange 28).all fun a=>(List.finRange 28).all fun b =>
      W28_int a b == chi2 (f9Herm (iso28 a) (iso28 b))) = true:=by decide
    intro a b;exact beq_iff_eq.mp ((List.all_eq_true.mp ((List.all_eq_true.mp h) a (List.mem_finRange a))) b (List.mem_finRange b))
  rw [hW_eq,hW_eq]
  have hherm : f9Herm (iso28 i) (iso28 j) =
      f9Conj (firstNZ (A.1.1.mulVec (iso28 i))) * firstNZ (A.1.1.mulVec (iso28 j)) *
      f9Herm (iso28 (suPerm A i)) (iso28 (suPerm A j)):=by
    calc f9Herm (iso28 i) (iso28 j)
        = f9Herm (A.1.1.mulVec (iso28 i)) (A.1.1.mulVec (iso28 j)):=by
          rw [f9Herm_eq_sum,f9Herm_eq_sum,(f9_herm_map A.1.1 A.2.1 _ _).symm]
      _ = f9Herm (firstNZ (A.1.1.mulVec (iso28 i)) • iso28 (suPerm A i))
                 (firstNZ (A.1.1.mulVec (iso28 j)) • iso28 (suPerm A j)) :=
          congr_arg₂ f9Herm hi hj
      _ = f9Conj (firstNZ (A.1.1.mulVec (iso28 i))) * firstNZ (A.1.1.mulVec (iso28 j)) *
          f9Herm (iso28 (suPerm A i)) (iso28 (suPerm A j)):=by
          simp only [f9Herm_eq_sum,Pi.smul_apply,smul_eq_mul,f9_conj_mul,Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _=>by ring
  rw [hherm,chi2_mul,chi2_mul,chi2_conj];simp only [suSgn]
private lemma suAct_pres_T28 (A : SU33) (i j k : Fin 28) :
    suSgn A i * suSgn A j * suSgn A k * T28_fn (suPerm A i) (suPerm A j) (suPerm A k) =
    T28_fn i j k:=by
  have hscale : ∀ a b : Fin 28,
      f9Herm (iso28 a) (iso28 b) =
      f9Conj (firstNZ (A.1.1.mulVec (iso28 a))) * firstNZ (A.1.1.mulVec (iso28 b)) *
      f9Herm (iso28 (suPerm A a)) (iso28 (suPerm A b)):=by
    intro a b
    calc f9Herm (iso28 a) (iso28 b)
        = f9Herm (A.1.1.mulVec (iso28 a)) (A.1.1.mulVec (iso28 b)):=by
          rw [f9Herm_eq_sum,f9Herm_eq_sum,(f9_herm_map A.1.1 A.2.1 _ _).symm]
      _ = f9Herm (firstNZ (A.1.1.mulVec (iso28 a)) • iso28 (suPerm A a))
                 (firstNZ (A.1.1.mulVec (iso28 b)) • iso28 (suPerm A b)) :=
          congr_arg₂ f9Herm (suPerm_spec A a) (suPerm_spec A b)
      _ = f9Conj (firstNZ (A.1.1.mulVec (iso28 a))) * firstNZ (A.1.1.mulVec (iso28 b)) *
          f9Herm (iso28 (suPerm A a)) (iso28 (suPerm A b)):=by
          simp only [f9Herm_eq_sum,Pi.smul_apply,smul_eq_mul,f9_conj_mul,Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _=>by ring
  unfold T28_fn
  dsimp only
  rw [hscale i j,hscale j k,hscale k i]
  set li:=firstNZ (A.1.1.mulVec (iso28 i))
  set lj:=firstNZ (A.1.1.mulVec (iso28 j))
  set lk:=firstNZ (A.1.1.mulVec (iso28 k))
  have hnz : ∀ r : Fin 28, firstNZ (A.1.1.mulVec (iso28 r)) ≠ 0:=fun r=>firstNZ_ne_zero fun h0=>by
    have:=congr_arg A.1⁻¹.1.mulVec h0
    rw [Matrix.mulVec_mulVec, show A.1⁻¹.1 * A.1.1 = 1 from congr_arg Units.val (inv_mul_cancel A.1),
        Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact iso28_ne_zero r this
  have hprod :
      (f9Conj li * lj * f9Herm (iso28 (suPerm A i)) (iso28 (suPerm A j))) *
      (f9Conj lj * lk * f9Herm (iso28 (suPerm A j)) (iso28 (suPerm A k))) *
      (f9Conj lk * li * f9Herm (iso28 (suPerm A k)) (iso28 (suPerm A i))) =
      (li * f9Conj li) * ((lj * f9Conj lj) * ((lk * f9Conj lk) *
      (f9Herm (iso28 (suPerm A i)) (iso28 (suPerm A j)) *
       f9Herm (iso28 (suPerm A j)) (iso28 (suPerm A k)) *
       f9Herm (iso28 (suPerm A k)) (iso28 (suPerm A i))))):=by ring
  rw [hprod, f9_mul_conj_eq li, f9_mul_conj_eq lj, f9_mul_conj_eq lk,
      f9PsiIm_mul_chi2 li _ (hnz i),
      f9PsiIm_mul_chi2 lj _ (hnz j),
      f9PsiIm_mul_chi2 lk _ (hnz k)]
  dsimp only [suSgn];ring
private lemma C7_CCT : C7_int * C7_int.transpose = (12 : ℤ) • 1 :=
  mat_mul_eq_of_list C7_int C7_int.transpose ((12 : ℤ) • 1) (by decide)
private lemma C7_CTC : C7_int.transpose * C7_int = (3 : ℤ) • 1 - W28_int :=
  mat_mul_eq_of_list C7_int.transpose C7_int ((3 : ℤ) • 1 - W28_int) (by decide)
private lemma T28_skew_12 (i j k : Fin 28) : T28_fn j i k = -T28_fn i j k:=by
  unfold T28_fn
  have h1 : f9Herm (iso28 j) (iso28 i) = f9Conj (f9Herm (iso28 i) (iso28 j)):=by
    simpa only [f9Herm_eq_sum] using f9_herm_comm (iso28 j) (iso28 i)
  have h2 : f9Herm (iso28 i) (iso28 k) = f9Conj (f9Herm (iso28 k) (iso28 i)):=by
    simpa only [f9Herm_eq_sum] using f9_herm_comm (iso28 i) (iso28 k)
  have h3 : f9Herm (iso28 k) (iso28 j) = f9Conj (f9Herm (iso28 j) (iso28 k)):=by
    simpa only [f9Herm_eq_sum] using f9_herm_comm (iso28 k) (iso28 j)
  rw [h1,h2,h3,← f9PsiIm_conj]
  congr 1;simp only [f9_conj_mul];ring
private lemma T28_cyc (i j k : Fin 28) : T28_fn j k i = T28_fn i j k:=by
  unfold T28_fn;congr 1;ring
private def C7_supp : Fin 7 → List (Fin 28)
  | ⟨0, _⟩=>[0,1,2,3,4,5,6,7,20,21,26,27]
  | ⟨1, _⟩=>[0,1,2,3,8,9,12,13,18,19,24,25]
  | ⟨2, _⟩=>[0,1,2,3,10,11,14,15,16,17,22,23]
  | ⟨3, _⟩=>[4,5,6,7,8,9,12,13,16,17,22,23]
  | ⟨4, _⟩=>[4,5,6,7,10,11,14,15,18,19,24,25]
  | ⟨5, _⟩=>[16,17,18,19,20,21,22,23,24,25,26,27]
  | ⟨6, _⟩=>[8,9,10,11,12,13,14,15,20,21,26,27]
private def octCross_int (a b c : Fin 7) : ℤ :=
  match a, b, c with
  | 0, 1, 2 | 1, 2, 0 | 2, 0, 1=>1  | 0, 2, 1 | 2, 1, 0 | 1, 0, 2 => -1
  | 0, 3, 4 | 3, 4, 0 | 4, 0, 3=>1  | 0, 4, 3 | 4, 3, 0 | 3, 0, 4 => -1
  | 0, 6, 5 | 6, 5, 0 | 5, 0, 6=>1  | 0, 5, 6 | 5, 6, 0 | 6, 0, 5 => -1
  | 1, 3, 5 | 3, 5, 1 | 5, 1, 3=>1  | 1, 5, 3 | 5, 3, 1 | 3, 1, 5 => -1
  | 1, 4, 6 | 4, 6, 1 | 6, 1, 4=>1  | 1, 6, 4 | 6, 4, 1 | 4, 1, 6 => -1
  | 2, 3, 6 | 3, 6, 2 | 6, 2, 3=>1  | 2, 6, 3 | 6, 3, 2 | 3, 2, 6 => -1
  | 2, 5, 4 | 5, 4, 2 | 4, 2, 5=>1  | 2, 4, 5 | 4, 5, 2 | 5, 2, 4 => -1
  | _, _, _=>0
private lemma octCross_int_cast (a b c : Fin 7) :
    ((octCross_int a b c : ℤ) : ℂ) =
    dotProduct (Pi.single a (1 : ℂ)) (octCross (Pi.single b 1) (Pi.single c 1)):=by
  have h1 : ∀ x y z : Fin 7, octCross_int x y z =
    match x with
    | 0=>(if y=1 ∧ z=2 then 1 else if y=2 ∧ z=1 then -1 else 0) +
           (if y=3 ∧ z=4 then 1 else if y=4 ∧ z=3 then -1 else 0) +
           (if y=6 ∧ z=5 then 1 else if y=5 ∧ z=6 then -1 else 0)
    | 1=>(if y=2 ∧ z=0 then 1 else if y=0 ∧ z=2 then -1 else 0) +
           (if y=3 ∧ z=5 then 1 else if y=5 ∧ z=3 then -1 else 0) +
           (if y=4 ∧ z=6 then 1 else if y=6 ∧ z=4 then -1 else 0)
    | 2=>(if y=0 ∧ z=1 then 1 else if y=1 ∧ z=0 then -1 else 0) +
           (if y=3 ∧ z=6 then 1 else if y=6 ∧ z=3 then -1 else 0) +
           (if y=5 ∧ z=4 then 1 else if y=4 ∧ z=5 then -1 else 0)
    | 3=>(if y=4 ∧ z=0 then 1 else if y=0 ∧ z=4 then -1 else 0) +
           (if y=5 ∧ z=1 then 1 else if y=1 ∧ z=5 then -1 else 0) +
           (if y=6 ∧ z=2 then 1 else if y=2 ∧ z=6 then -1 else 0)
    | 4=>(if y=0 ∧ z=3 then 1 else if y=3 ∧ z=0 then -1 else 0) +
           (if y=6 ∧ z=1 then 1 else if y=1 ∧ z=6 then -1 else 0) +
           (if y=2 ∧ z=5 then 1 else if y=5 ∧ z=2 then -1 else 0)
    | 5=>(if y=0 ∧ z=6 then 1 else if y=6 ∧ z=0 then -1 else 0) +
           (if y=1 ∧ z=3 then 1 else if y=3 ∧ z=1 then -1 else 0) +
           (if y=4 ∧ z=2 then 1 else if y=2 ∧ z=4 then -1 else 0)
    | 6=>(if y=5 ∧ z=0 then 1 else if y=0 ∧ z=5 then -1 else 0) +
           (if y=1 ∧ z=4 then 1 else if y=4 ∧ z=1 then -1 else 0) +
           (if y=2 ∧ z=3 then 1 else if y=3 ∧ z=2 then -1 else 0):=by decide
  have hsp : ∀ y z p q : Fin 7,
      ((Pi.single y (1 : ℂ) : Fin 7 → ℂ) p) * ((Pi.single z (1 : ℂ) : Fin 7 → ℂ) q) =
      if y = p ∧ z = q then (1 : ℂ) else 0:=by
    intro y z p q;by_cases h1 : y = p<;>by_cases h2 : z = q<;>simp [Pi.single_apply,h1,h2]
  have hdp : ∀ x : Fin 7, ∀ v : Fin 7 → ℂ, dotProduct (Pi.single x (1 : ℂ)) v = v x:=by
    intro x v;simp [dotProduct,Pi.single_apply]
  rw [h1,hdp]
  have hdisj : ∀ (y z p q : Fin 7), p ≠ q →
      ((if y = p ∧ z = q then (1 : ℤ) else if y = q ∧ z = p then -1 else 0 : ℤ) : ℂ) =
      (if y = p ∧ z = q then (1 : ℂ) else 0) - (if y = q ∧ z = p then (1 : ℂ) else 0):=by
    intro y z p q hpq
    by_cases h1 : y = p ∧ z = q
    · have h2 : ¬(y = q ∧ z = p):=fun h=>hpq (h1.1.symm.trans h.1)
      rw [if_pos h1,if_pos h1,if_neg h2];norm_num
    · by_cases h2 : y = q ∧ z = p
      · rw [if_neg h1,if_pos h2,if_neg h1,if_pos h2];norm_num
      · rw [if_neg h1,if_neg h2,if_neg h1,if_neg h2];norm_num
  have hcast3 : ∀ x y z : ℤ, ((x + y + z : ℤ) : ℂ) = (x : ℂ) + (y : ℂ) + (z : ℂ):=by
    intro x y z;push_cast;ring
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only;rw [hcast3,hdisj b c 1 2 (by decide),hdisj b c 3 4 (by decide),hdisj b c 6 5 (by decide)];simp only [octCross,hsp]
  · dsimp only;rw [hcast3,hdisj b c 2 0 (by decide),hdisj b c 3 5 (by decide),hdisj b c 4 6 (by decide)];simp only [octCross,hsp]
  · dsimp only;rw [hcast3,hdisj b c 0 1 (by decide),hdisj b c 3 6 (by decide),hdisj b c 5 4 (by decide)];simp only [octCross,hsp]
  · dsimp only;rw [hcast3,hdisj b c 4 0 (by decide),hdisj b c 5 1 (by decide),hdisj b c 6 2 (by decide)];simp only [octCross,hsp]
  · dsimp only;rw [hcast3,hdisj b c 0 3 (by decide),hdisj b c 6 1 (by decide),hdisj b c 2 5 (by decide)];simp only [octCross,hsp]
  · dsimp only;rw [hcast3,hdisj b c 0 6 (by decide),hdisj b c 1 3 (by decide),hdisj b c 4 2 (by decide)];simp only [octCross,hsp]
  · dsimp only;rw [hcast3,hdisj b c 5 0 (by decide),hdisj b c 1 4 (by decide),hdisj b c 2 3 (by decide)];simp only [octCross,hsp]
private def T28_sum (a b c : Fin 7) : ℤ :=
  ∑ i : Fin 28, ∑ j : Fin 28, ∑ k : Fin 28,
    C7_int a i * C7_int b j * C7_int c k * T28_fn i j k
private def T28_sum_fast (a b c : Fin 7) : ℤ :=
  (C7_supp a).foldl (fun acc i =>
    let ci:=C7_int a i
    acc + ci * (C7_supp b).foldl (fun acc2 j =>
      let cj:=C7_int b j
      let h1:=f9Herm (iso28 i) (iso28 j)
      if h1 = 0 then acc2
      else acc2 + cj * (C7_supp c).foldl (fun acc3 k =>
        let h2:=f9Herm (iso28 j) (iso28 k)
        let h3:=f9Herm (iso28 k) (iso28 i)
        acc3 + C7_int c k * f9PsiIm (h1 * h2 * h3)) 0) 0) 0
private lemma T28_sum_eq_fast (a b c : Fin 7) : T28_sum a b c = T28_sum_fast a b c:=by
  have hmem_bool : ((List.finRange 7).all fun r=>(List.finRange 28).all fun i =>
      (C7_supp r).contains i || (C7_int r i == 0)) = true:=by decide
  have hmem : ∀ r : Fin 7, ∀ i : Fin 28, i ∉ C7_supp r → C7_int r i = 0:=by
    intro r i hi
    have h1:=(List.all_eq_true.mp ((List.all_eq_true.mp hmem_bool) r (List.mem_finRange r))) i (List.mem_finRange i)
    simp only [Bool.or_eq_true,List.contains_eq_mem,decide_eq_true_eq,beq_iff_eq] at h1
    exact h1.resolve_left hi
  have hnd : ∀ r : Fin 7, (C7_supp r).Nodup:=by decide
  have hfold : ∀ (l : List (Fin 28)) (f : Fin 28 → ℤ) (init : ℤ),
      l.foldl (fun acc x=>acc + f x) init = init + (l.map f).sum:=by
    intro l f;induction l with
    | nil=>intro init;simp
    | cons x xs ih=>intro init;simp [List.foldl,ih,add_assoc]
  have hsum_list : ∀ (r : Fin 7) (f : Fin 28 → ℤ),
      (∑ i : Fin 28, C7_int r i * f i) = ((C7_supp r).map (fun i=>C7_int r i * f i)).sum:=by
    intro r f
    rw [← List.sum_toFinset (f:=fun i=>C7_int r i * f i) (hnd r)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    rw [List.mem_toFinset] at hi
    rw [hmem r i hi,zero_mul]
  unfold T28_sum T28_sum_fast
  rw [hfold];simp only [zero_add]
  have hstep1 : ∀ i : Fin 28,
      (∑ j : Fin 28, ∑ k : Fin 28, C7_int a i * C7_int b j * C7_int c k * T28_fn i j k) =
      C7_int a i * (∑ j : Fin 28, C7_int b j * (∑ k : Fin 28, C7_int c k * T28_fn i j k)):=by
    intro i;simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun k _=>by ring
  simp_rw [hstep1]
  rw [hsum_list a]
  congr 1;apply List.map_congr_left;intro i _
  congr 1
  have hif : ∀ (acc : ℤ) (j : Fin 28),
      (if f9Herm (iso28 i) (iso28 j) = 0 then acc
       else acc + C7_int b j * (C7_supp c).foldl (fun acc3 k =>
         acc3 + C7_int c k * f9PsiIm (f9Herm (iso28 i) (iso28 j) * f9Herm (iso28 j) (iso28 k) * f9Herm (iso28 k) (iso28 i))) 0) =
      acc + C7_int b j * (if f9Herm (iso28 i) (iso28 j) = 0 then 0
       else (C7_supp c).foldl (fun acc3 k =>
         acc3 + C7_int c k * f9PsiIm (f9Herm (iso28 i) (iso28 j) * f9Herm (iso28 j) (iso28 k) * f9Herm (iso28 k) (iso28 i))) 0):=by
    intro acc j;by_cases h1 : f9Herm (iso28 i) (iso28 j) = 0<;>simp [h1]
  simp_rw [hif]
  rw [hfold];simp only [zero_add]
  rw [hsum_list b]
  congr 1;apply List.map_congr_left;intro j _
  by_cases h1 : f9Herm (iso28 i) (iso28 j) = 0
  · have hzero : f9PsiIm 0 = 0:=by decide
    simp [h1,T28_fn,hzero]
  · simp only [h1,↓reduceIte]
    rw [hfold];simp only [zero_add]
    rw [hsum_list c]
    simp [T28_fn]
private lemma T28_sum_skew_ab (a b c : Fin 7) : T28_sum b a c = -T28_sum a b c:=by
  unfold T28_sum
  conv_lhs=>rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [T28_skew_12];ring
private lemma T28_sum_cyc (a b c : Fin 7) : T28_sum b c a = T28_sum a b c:=by
  unfold T28_sum
  conv_lhs=>arg 2;ext j;rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [T28_cyc];ring
private lemma T28_sum_rep_012 : T28_sum_fast 0 1 2 = 432:=by decide
private lemma T28_sum_rep_013 : T28_sum_fast 0 1 3 = 0:=by decide
private lemma T28_sum_rep_123 : T28_sum_fast 1 2 3 = 0:=by decide
private lemma T28_sum_rep_125 : T28_sum_fast 1 2 5 = 0:=by decide
private lemma T28_sum_rep_135 : T28_sum_fast 1 3 5 = 432:=by decide
private lemma T28_sum_rep_136 : T28_sum_fast 1 3 6 = 0:=by decide
private def A_diag_SU : SU33 :=
  ⟨⟨A_diag, f9CT A_diag, by decide, by decide⟩, ⟨by decide, by decide⟩⟩
private def A_cyc_SU : SU33 :=
  ⟨⟨A_cyc, f9CT A_cyc, by decide, by decide⟩, ⟨by decide, by decide⟩⟩
private noncomputable def suActMat (A : SU33) : Matrix (Fin 28) (Fin 28) ℤ :=
  Matrix.of fun k j=>if k = suPerm A j then suSgn A j else 0
private lemma suActMat_one : suActMat 1 = 1:=by
  ext k j;simp [suActMat,suPerm_one,suSgn_one,Matrix.one_apply]
private lemma suActMat_mul (A B : SU33) : suActMat (A * B) = suActMat A * suActMat B:=by
  ext k j
  simp only [suActMat,Matrix.of_apply,Matrix.mul_apply,suPerm_mul,suSgn_mul]
  rw [Finset.sum_eq_single (suPerm B j)]
  · simp
  · intro r _ hr;simp [hr]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma suActMat_orth (A : SU33) : (suActMat A).transpose * suActMat A = 1:=by
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,suActMat,Matrix.of_apply,Matrix.one_apply]
  have hbij:=suPerm_bijective A
  rw [Finset.sum_eq_single (suPerm A i)]
  · by_cases hij : i = j
    · subst hij;simp [suSgn_sq]
    · have hne : suPerm A i ≠ suPerm A j:=fun h=>hij (hbij.1 h)
      simp [hij,hne]
  · intro r _ hr;simp [hr]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma suActMat_comm_W28 (A : SU33) : suActMat A * W28_int = W28_int * suActMat A:=by
  have hpres : (suActMat A).transpose * W28_int * suActMat A = W28_int:=by
    ext i j
    simp only [Matrix.mul_apply,Matrix.transpose_apply,suActMat,Matrix.of_apply]
    have hsum : (∑ r : Fin 28, (∑ s : Fin 28, (if s = suPerm A i then suSgn A i else 0) * W28_int s r) *
        (if r = suPerm A j then suSgn A j else 0)) =
        suSgn A i * suSgn A j * W28_int (suPerm A i) (suPerm A j):=by
      rw [Finset.sum_eq_single (suPerm A j)]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single (suPerm A i)]
        · simp;ring
        · intro s _ hs;simp [hs]
        · intro h;exact absurd (Finset.mem_univ _) h
      · intro r _ hr;simp [hr]
      · intro h;exact absurd (Finset.mem_univ _) h
    rw [hsum,suAct_pres_W28]
  have hgt : suActMat A * (suActMat A).transpose = 1 :=
    mul_eq_one_comm.mp (suActMat_orth A)
  calc suActMat A * W28_int
      = suActMat A * ((suActMat A).transpose * W28_int * suActMat A):=by rw [hpres]
    _ = (suActMat A * (suActMat A).transpose) * W28_int * suActMat A:=by simp only [Matrix.mul_assoc]
    _ = W28_int * suActMat A:=by rw [hgt,Matrix.one_mul]
private lemma suActMat_comm_CTC (A : SU33) :
    suActMat A * (C7_int.transpose * C7_int) = (C7_int.transpose * C7_int) * suActMat A:=by
  rw [C7_CTC, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, suActMat_comm_W28]
private noncomputable def phiPSUMat (A : SU33) : Matrix (Fin 7) (Fin 7) ℂ :=
  ((12 : ℂ)⁻¹) • ((C7_int * suActMat A * C7_int.transpose).map (Int.cast : ℤ → ℂ))
private lemma C7_int_suActMat_intertwine (A : SU33) :
    (12 : ℤ) • (suActMat A * C7_int.transpose) =
    C7_int.transpose * (C7_int * suActMat A * C7_int.transpose):=by
  calc (12 : ℤ) • (suActMat A * C7_int.transpose)
      = suActMat A * C7_int.transpose * ((12 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ)):=by
        rw [Matrix.mul_smul,Matrix.mul_one]
    _ = suActMat A * C7_int.transpose * (C7_int * C7_int.transpose):=by rw [C7_CCT]
    _ = (suActMat A * (C7_int.transpose * C7_int)) * C7_int.transpose:=by simp only [Matrix.mul_assoc]
    _ = ((C7_int.transpose * C7_int) * suActMat A) * C7_int.transpose:=by rw [suActMat_comm_CTC]
    _ = C7_int.transpose * (C7_int * suActMat A * C7_int.transpose):=by simp only [Matrix.mul_assoc]
private lemma phiPSUMat_one : phiPSUMat 1 = 1:=by
  unfold phiPSUMat
  rw [suActMat_one,Matrix.mul_one]
  ext i j
  have hC:=congr_fun (congr_fun C7_CCT i) j
  simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] at hC
  simp only [Matrix.smul_apply,Matrix.map_apply,Matrix.one_apply,smul_eq_mul,hC]
  by_cases h : i = j<;>simp [h]
private lemma phiPSUMat_mul (A B : SU33) : phiPSUMat (A * B) = phiPSUMat A * phiPSUMat B:=by
  have hint : (12 : ℤ) • (C7_int * suActMat (A * B) * C7_int.transpose) =
      (C7_int * suActMat A * C7_int.transpose) * (C7_int * suActMat B * C7_int.transpose):=by
    rw [suActMat_mul]
    calc (12 : ℤ) • (C7_int * (suActMat A * suActMat B) * C7_int.transpose)
        = C7_int * suActMat A * ((12 : ℤ) • (suActMat B * C7_int.transpose)):=by
          simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
      _ = C7_int * suActMat A * (C7_int.transpose * (C7_int * suActMat B * C7_int.transpose)):=by
          rw [C7_int_suActMat_intertwine]
      _ = (C7_int * suActMat A * C7_int.transpose) * (C7_int * suActMat B * C7_int.transpose):=by
          simp only [Matrix.mul_assoc]
  unfold phiPSUMat
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have hcast : ((C7_int * suActMat A * C7_int.transpose).map (Int.cast : ℤ → ℂ)) *
      ((C7_int * suActMat B * C7_int.transpose).map (Int.cast : ℤ → ℂ)) =
      (12 : ℂ) • ((C7_int * suActMat (A * B) * C7_int.transpose).map (Int.cast : ℤ → ℂ)):=by
    ext i j
    have hij:=congr_fun (congr_fun hint i) j
    have hc:=congr_arg (Int.cast : ℤ → ℂ) hij
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul, Int.cast_ofNat] at hc ⊢
    exact hc.symm
  rw [hcast,smul_smul]
  congr 1;norm_num
private lemma phiPSUMat_orth (A : SU33) : (phiPSUMat A).transpose * phiPSUMat A = 1:=by
  have ht : (phiPSUMat A).transpose = phiPSUMat A⁻¹:=by
    unfold phiPSUMat
    have hP : (suActMat A).transpose = suActMat A⁻¹:=by
      have h1 : (suActMat A).transpose * suActMat A = 1:=suActMat_orth A
      have h2 : suActMat A⁻¹ * suActMat A = 1:=by rw [← suActMat_mul,inv_mul_cancel,suActMat_one]
      calc (suActMat A).transpose
          = (suActMat A).transpose * (suActMat A * suActMat A⁻¹):=by
            rw [← suActMat_mul,mul_inv_cancel,suActMat_one,Matrix.mul_one]
        _ = ((suActMat A).transpose * suActMat A) * suActMat A⁻¹:=(Matrix.mul_assoc _ _ _).symm
        _ = suActMat A⁻¹:=by rw [h1,Matrix.one_mul]
    ext i j
    simp only [Matrix.transpose_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul]
    congr 1
    have : (C7_int * suActMat A * C7_int.transpose).transpose =
        C7_int * suActMat A⁻¹ * C7_int.transpose:=by
      simp [Matrix.transpose_mul,hP,Matrix.mul_assoc]
    exact congr_arg (Int.cast : ℤ → ℂ) (congr_fun (congr_fun this i) j)
  rw [ht,← phiPSUMat_mul,inv_mul_cancel,phiPSUMat_one]
private lemma phiPSUMat_real (A : SU33) (i j : Fin 7) :
    starRingEnd ℂ (phiPSUMat A i j) = phiPSUMat A i j:=by
  simp [phiPSUMat,map_mul,map_inv₀,map_intCast,map_ofNat]
private noncomputable def phiPSU : SU33 →* Matrix.GeneralLinearGroup (Fin 7) ℂ where
  toFun:=fun A =>
    ⟨phiPSUMat A, phiPSUMat A⁻¹,
     by rw [← phiPSUMat_mul,mul_inv_cancel,phiPSUMat_one],
     by rw [← phiPSUMat_mul,inv_mul_cancel,phiPSUMat_one]⟩
  map_one':=Units.ext phiPSUMat_one
  map_mul':=fun A B=>Units.ext (phiPSUMat_mul A B)
private lemma phiPSU_A_diag : phiPSUMat A_diag_SU = M_diag_int.map (Int.cast : ℤ → ℂ):=by
  have hp : ∀ j : Fin 28, suPerm A_diag_SU j =
      (![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27] : Fin 28 → Fin 28) j ∨ True :=
    fun _=>Or.inr trivial
  have hval : C7_int * suActMat A_diag_SU * C7_int.transpose = (12 : ℤ) • M_diag_int:=by
    have hact : ∀ j : Fin 28, A_diag_SU.1.1.mulVec (iso28 j) =
        firstNZ (A_diag_SU.1.1.mulVec (iso28 j)) • iso28 (suPerm A_diag_SU j):=suPerm_spec A_diag_SU
    let pd : Fin 28 → Fin 28:=![2,0,3,1,5,7,4,6,14,15,13,12,10,11,9,8,24,25,23,22,27,26,18,19,17,16,21,20]
    let sd : Fin 28 → ℤ:=![1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
    have hperm : ∀ j : Fin 28, suPerm A_diag_SU j = pd j:=by
      intro j
      have hspec : A_diag.mulVec (iso28 j) = firstNZ (A_diag.mulVec (iso28 j)) • iso28 (pd j):=by
        revert j;decide
      have hnz : firstNZ (A_diag.mulVec (iso28 j)) ≠ 0:=by revert j;decide
      have heq:=(suPerm_spec A_diag_SU j).symm.trans hspec
      apply iso28_injective;funext i
      exact f9_mul_left_cancel hnz (congr_fun heq i)
    have hsgn : ∀ j : Fin 28, suSgn A_diag_SU j = sd j:=by
      intro j;unfold suSgn;change chi2 (firstNZ (A_diag.mulVec (iso28 j))) = sd j;revert j;decide
    have hM : suActMat A_diag_SU = Matrix.of fun k j=>if k = pd j then sd j else 0:=by
      ext k j;simp [suActMat,hperm,hsgn]
    rw [hM];exact mat_mul3_eq_of_list C7_int _ C7_int.transpose ((12 : ℤ) • M_diag_int) (by decide)
  unfold phiPSUMat
  ext i j
  have hij:=congr_fun (congr_fun hval i) j
  simp only [Matrix.smul_apply,smul_eq_mul] at hij
  simp only [Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,hij,Int.cast_mul,Int.cast_ofNat]
  ring
private lemma phiPSU_A_cyc : phiPSUMat A_cyc_SU = M_cyc_int.map (Int.cast : ℤ → ℂ):=by
  have hval : C7_int * suActMat A_cyc_SU * C7_int.transpose = (12 : ℤ) • M_cyc_int:=by
    let pc : Fin 28 → Fin 28:=![20,21,26,27,1,0,3,2,8,12,16,22,13,9,23,17,25,19,11,15,5,4,18,24,14,10,7,6]
    let sc : Fin 28 → ℤ:=![1,1,1,1,-1,-1,-1,-1,1,1,1,1,1,1,1,1,1,1,1,1,-1,-1,1,1,1,1,-1,-1]
    have hperm : ∀ j : Fin 28, suPerm A_cyc_SU j = pc j:=by
      intro j
      have hspec : A_cyc.mulVec (iso28 j) = firstNZ (A_cyc.mulVec (iso28 j)) • iso28 (pc j):=by
        revert j;decide
      have hnz : firstNZ (A_cyc.mulVec (iso28 j)) ≠ 0:=by revert j;decide
      have heq:=(suPerm_spec A_cyc_SU j).symm.trans hspec
      apply iso28_injective;funext i
      exact f9_mul_left_cancel hnz (congr_fun heq i)
    have hsgn : ∀ j : Fin 28, suSgn A_cyc_SU j = sc j:=by
      intro j;unfold suSgn;change chi2 (firstNZ (A_cyc.mulVec (iso28 j))) = sc j;revert j;decide
    have hM : suActMat A_cyc_SU = Matrix.of fun k j=>if k = pc j then sc j else 0:=by
      ext k j;simp [suActMat,hperm,hsgn]
    rw [hM];exact mat_mul3_eq_of_list C7_int _ C7_int.transpose ((12 : ℤ) • M_cyc_int) (by decide)
  unfold phiPSUMat
  ext i j
  have hij:=congr_fun (congr_fun hval i) j
  simp only [Matrix.smul_apply,smul_eq_mul] at hij
  simp only [Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,hij,Int.cast_mul,Int.cast_ofNat]
  ring
private def A_ref_SU : SU33 :=
  ⟨⟨A_ref, f9CT A_ref, by decide, by decide⟩, ⟨by decide, by decide⟩⟩
private lemma phiPSU_A_ref : phiPSUMat A_ref_SU = ((2 : ℂ)⁻¹) • (M_ref2_int.map (Int.cast : ℤ → ℂ)):=by
  have hval : C7_int * suActMat A_ref_SU * C7_int.transpose = (6 : ℤ) • M_ref2_int:=by
    let pr : Fin 28 → Fin 28:=![22,5,2,19,18,1,6,23,10,11,8,9,21,20,26,27,25,17,4,3,13,12,0,7,24,16,14,15]
    let sr : Fin 28 → ℤ:=![-1,1,1,-1,-1,1,1,-1,-1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1,1,-1,-1,-1,1,1,1,-1]
    have hperm : ∀ j : Fin 28, suPerm A_ref_SU j = pr j:=by
      intro j
      have hspec : A_ref.mulVec (iso28 j) = firstNZ (A_ref.mulVec (iso28 j)) • iso28 (pr j):=by
        revert j;decide
      have hnz : firstNZ (A_ref.mulVec (iso28 j)) ≠ 0:=by revert j;decide
      have heq:=(suPerm_spec A_ref_SU j).symm.trans hspec
      apply iso28_injective;funext i
      exact f9_mul_left_cancel hnz (congr_fun heq i)
    have hsgn : ∀ j : Fin 28, suSgn A_ref_SU j = sr j:=by
      intro j;unfold suSgn;change chi2 (firstNZ (A_ref.mulVec (iso28 j))) = sr j;revert j;decide
    have hM : suActMat A_ref_SU = Matrix.of fun k j=>if k = pr j then sr j else 0:=by
      ext k j;simp [suActMat,hperm,hsgn]
    rw [hM];exact mat_mul3_eq_of_list C7_int _ C7_int.transpose ((6 : ℤ) • M_ref2_int) (by decide)
  unfold phiPSUMat
  ext i j
  have hij:=congr_fun (congr_fun hval i) j
  simp only [Matrix.smul_apply,smul_eq_mul] at hij
  simp only [Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,hij,Int.cast_mul,Int.cast_ofNat]
  ring
private lemma sum_swap_3_3 {R : Type*} [AddCommMonoid R] {α β : Type*} [Fintype α] [Fintype β]
    (f : α → α → α → β → β → β → R) :
    (∑ x : α, ∑ y : α, ∑ z : α, ∑ i : β, ∑ j : β, ∑ k : β, f x y z i j k) =
    (∑ i : β, ∑ j : β, ∑ k : β, ∑ x : α, ∑ y : α, ∑ z : α, f x y z i j k):=by
  have swap13 : ∀ (g : α → α → α → β → R),
      (∑ x, ∑ y, ∑ z, ∑ i, g x y z i) = ∑ i, ∑ x, ∑ y, ∑ z, g x y z i:=fun g=>by
    calc (∑ x, ∑ y, ∑ z, ∑ i, g x y z i)
        = ∑ x, ∑ y, ∑ i, ∑ z, g x y z i :=
          Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>Finset.sum_comm
      _ = ∑ x, ∑ i, ∑ y, ∑ z, g x y z i:=Finset.sum_congr rfl fun _ _=>Finset.sum_comm
      _ = ∑ i, ∑ x, ∑ y, ∑ z, g x y z i:=Finset.sum_comm
  calc (∑ x, ∑ y, ∑ z, ∑ i, ∑ j, ∑ k, f x y z i j k)
      = ∑ i, ∑ x, ∑ y, ∑ z, ∑ j, ∑ k, f x y z i j k:=swap13 _
    _ = ∑ i, ∑ j, ∑ x, ∑ y, ∑ z, ∑ k, f x y z i j k :=
        Finset.sum_congr rfl fun i _=>swap13 _
    _ = ∑ i, ∑ j, ∑ k, ∑ x, ∑ y, ∑ z, f x y z i j k :=
        Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>swap13 _
private lemma T28_sum_act_signed (A : SU33) (M : Matrix (Fin 7) (Fin 7) ℤ)
    (hM : C7_int * suActMat A * C7_int.transpose = (12 : ℤ) • M)
    (a b c : Fin 7) :
    (∑ x : Fin 7, ∑ y : Fin 7, ∑ z : Fin 7,
      M x a * M y b * M z c * T28_sum x y z) = T28_sum a b c:=by
  have hMC : ∀ (r : Fin 7) (j : Fin 28),
      (∑ x : Fin 7, C7_int x (suPerm A j) * M x r) = suSgn A j * C7_int r j:=by
    intro r j
    have hint:=C7_int_suActMat_intertwine A
    rw [hM] at hint
    have h1:=congr_fun (congr_fun hint (suPerm A j)) r
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
      suActMat, Matrix.of_apply] at h1
    have hsumL : (∑ x : Fin 28, (if suPerm A j = suPerm A x then suSgn A x else 0) * C7_int r x) =
        suSgn A j * C7_int r j:=by
      rw [Finset.sum_eq_single j]
      · simp
      · intro x _ hx;simp [show suPerm A j ≠ suPerm A x from fun h=>hx ((suPerm_bijective A).1 h.symm)]
      · intro h;exact absurd (Finset.mem_univ _) h
    rw [hsumL] at h1
    have hsumR : (∑ x : Fin 7, C7_int x (suPerm A j) * (12 * M x r)) =
        12 * (∑ x : Fin 7, C7_int x (suPerm A j) * M x r):=by
      rw [Finset.mul_sum];refine Finset.sum_congr rfl fun x _=>by ring
    rw [hsumR] at h1
    exact mul_left_cancel₀ (by norm_num : (12 : ℤ) ≠ 0) h1.symm
  have hreidx : ∀ f : Fin 28 → Fin 28 → Fin 28 → ℤ,
      (∑ i, ∑ j, ∑ k, f i j k) =
      ∑ i, ∑ j, ∑ k, f (suPerm A i) (suPerm A j) (suPerm A k):=by
    intro f
    let e:=Equiv.ofBijective (suPerm A) (suPerm_bijective A)
    calc (∑ i, ∑ j, ∑ k, f i j k)
        = ∑ i, ∑ j, ∑ k, f (e i) j k:=(Equiv.sum_comp e _).symm
      _ = ∑ i, ∑ j, ∑ k, f (e i) (e j) k:=Finset.sum_congr rfl fun i _=>(Equiv.sum_comp e _).symm
      _ = ∑ i, ∑ j, ∑ k, f (e i) (e j) (e k) :=
          Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>(Equiv.sum_comp e _).symm
  calc (∑ x, ∑ y, ∑ z, M x a * M y b * M z c * T28_sum x y z)
      = ∑ i, ∑ j, ∑ k,
          (∑ x, C7_int x i * M x a) * (∑ y, C7_int y j * M y b) * (∑ z, C7_int z k * M z c) *
          T28_fn i j k:=by
        unfold T28_sum
        calc (∑ x, ∑ y, ∑ z, M x a * M y b * M z c *
              ∑ i, ∑ j, ∑ k, C7_int x i * C7_int y j * C7_int z k * T28_fn i j k)
            = ∑ x, ∑ y, ∑ z, ∑ i, ∑ j, ∑ k,
              (M x a * C7_int x i) * (M y b * C7_int y j) * (M z c * C7_int z k) * T28_fn i j k:=by
              refine Finset.sum_congr rfl fun x _=>Finset.sum_congr rfl fun y _ =>
                Finset.sum_congr rfl fun z _ => ?_
              simp only [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun k _=>by ring
          _ = ∑ i, ∑ j, ∑ k, ∑ x, ∑ y, ∑ z,
              (M x a * C7_int x i) * (M y b * C7_int y j) * (M z c * C7_int z k) * T28_fn i j k :=
              sum_swap_3_3 _
          _ = _:=by
              refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun k _ => ?_
              simp only [Finset.sum_mul,Finset.mul_sum]
              conv_rhs=>rw [Finset.sum_comm];arg 2;ext y;rw [Finset.sum_comm]
              conv_rhs=>arg 2;ext y;arg 2;ext z;skip
              rw [Finset.sum_comm]
              conv_lhs=>arg 2;ext y;rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _=>Finset.sum_congr rfl fun z _=>by ring
    _ = ∑ i, ∑ j, ∑ k,
          (suSgn A i * C7_int a i) * (suSgn A j * C7_int b j) * (suSgn A k * C7_int c k) *
          T28_fn (suPerm A i) (suPerm A j) (suPerm A k):=by
        rw [hreidx]
        refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun k _ => ?_
        rw [hMC a i,hMC b j,hMC c k]
    _ = T28_sum a b c:=by
        unfold T28_sum
        refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun k _ => ?_
        calc (suSgn A i * C7_int a i) * (suSgn A j * C7_int b j) * (suSgn A k * C7_int c k) *
              T28_fn (suPerm A i) (suPerm A j) (suPerm A k)
            = C7_int a i * C7_int b j * C7_int c k *
              (suSgn A i * suSgn A j * suSgn A k * T28_fn (suPerm A i) (suPerm A j) (suPerm A k)):=by ring
          _ = C7_int a i * C7_int b j * C7_int c k * T28_fn i j k:=by rw [suAct_pres_T28 A i j k]
private def pd7 : Fin 7 → Fin 7:=![0,2,1,4,3,5,6]
private def sd7 : Fin 7 → ℤ:=![1,1,-1,1,-1,-1,-1]
private def pc7 : Fin 7 → Fin 7:=![0,6,5,1,2,4,3]
private lemma T28_sum_M_diag (a b c : Fin 7) :
    sd7 a * sd7 b * sd7 c * T28_sum (pd7 a) (pd7 b) (pd7 c) = T28_sum a b c:=by
  have hM : C7_int * suActMat A_diag_SU * C7_int.transpose = (12 : ℤ) • M_diag_int:=by
    have:=phiPSU_A_diag
    unfold phiPSUMat at this
    ext i j
    have hij:=congr_fun (congr_fun this i) j
    simp only [Matrix.smul_apply,Matrix.map_apply,smul_eq_mul] at hij
    have h12 : ((C7_int * suActMat A_diag_SU * C7_int.transpose) i j : ℂ) = (12 * M_diag_int i j : ℂ):=by
      linear_combination (12 : ℂ) * hij
    exact_mod_cast h12
  have h:=T28_sum_act_signed A_diag_SU M_diag_int hM a b c
  have hent : ∀ x r : Fin 7, M_diag_int x r = if x = pd7 r then sd7 r else 0:=by
    intro x r;fin_cases x<;>fin_cases r<;>rfl
  simp only [hent] at h
  rw [Finset.sum_eq_single (pd7 a)] at h
  · rw [Finset.sum_eq_single (pd7 b)] at h
    · rw [Finset.sum_eq_single (pd7 c)] at h
      · simpa using h
      · intro z _ hz;simp [hz]
      · intro h';exact absurd (Finset.mem_univ _) h'
    · intro y _ hy;simp [hy]
    · intro h';exact absurd (Finset.mem_univ _) h'
  · intro x _ hx;simp [hx]
  · intro h';exact absurd (Finset.mem_univ _) h'
private lemma T28_sum_M_cyc (a b c : Fin 7) :
    T28_sum (pc7 a) (pc7 b) (pc7 c) = T28_sum a b c:=by
  have hM : C7_int * suActMat A_cyc_SU * C7_int.transpose = (12 : ℤ) • M_cyc_int:=by
    have:=phiPSU_A_cyc
    unfold phiPSUMat at this
    ext i j
    have hij:=congr_fun (congr_fun this i) j
    simp only [Matrix.smul_apply,Matrix.map_apply,smul_eq_mul] at hij
    have h12 : ((C7_int * suActMat A_cyc_SU * C7_int.transpose) i j : ℂ) = (12 * M_cyc_int i j : ℂ):=by
      linear_combination (12 : ℂ) * hij
    exact_mod_cast h12
  have h:=T28_sum_act_signed A_cyc_SU M_cyc_int hM a b c
  have hent : ∀ x r : Fin 7, M_cyc_int x r = if x = pc7 r then 1 else 0:=by
    intro x r;fin_cases x<;>fin_cases r<;>rfl
  simp only [hent] at h
  rw [Finset.sum_eq_single (pc7 a)] at h
  · rw [Finset.sum_eq_single (pc7 b)] at h
    · rw [Finset.sum_eq_single (pc7 c)] at h
      · simpa using h
      · intro z _ hz;simp [hz]
      · intro h';exact absurd (Finset.mem_univ _) h'
    · intro y _ hy;simp [hy]
    · intro h';exact absurd (Finset.mem_univ _) h'
  · intro x _ hx;simp [hx]
  · intro h';exact absurd (Finset.mem_univ _) h'
private lemma T28_sum_eq_octCross_lt (a b c : Fin 7) (hab : a < b) (hbc : b < c) :
    T28_sum a b c = 432 * octCross_int a b c:=by
  have h012 : T28_sum 0 1 2 = 432:=by rw [T28_sum_eq_fast];exact T28_sum_rep_012
  have h013 : T28_sum 0 1 3 = 0:=by rw [T28_sum_eq_fast];exact T28_sum_rep_013
  have h123 : T28_sum 1 2 3 = 0:=by rw [T28_sum_eq_fast];exact T28_sum_rep_123
  have h125 : T28_sum 1 2 5 = 0:=by rw [T28_sum_eq_fast];exact T28_sum_rep_125
  have h135 : T28_sum 1 3 5 = 432:=by rw [T28_sum_eq_fast];exact T28_sum_rep_135
  have h136 : T28_sum 1 3 6 = 0:=by rw [T28_sum_eq_fast];exact T28_sum_rep_136
  have hd:=T28_sum_M_diag
  have hc:=T28_sum_M_cyc
  have hs:=T28_sum_skew_ab
  have hcy:=T28_sum_cyc
  have hsw12 : ∀ x y z : Fin 7, T28_sum x z y = -T28_sum x y z:=fun x y z=>by rw [← hcy,hs,hcy]
  have t056 : T28_sum 0 5 6 = -432:=by have h0 : T28_sum 0 6 5 = 432:=(by have h':=hc 0 1 2;rw [show pc7 0 = 0 by rfl,show pc7 1 = 6 by rfl,show pc7 2 = 5 by rfl,h012] at h';exact h');rw [hsw12 0 5 6] at h0;have hneg:=congr_arg Neg.neg h0;simpa only [neg_neg,neg_zero] using hneg
  have t016 : T28_sum 0 1 6 = 0:=by have h0 : T28_sum 0 6 1 = 0:=(by have h':=hc 0 1 3;rw [show pc7 0 = 0 by rfl,show pc7 1 = 6 by rfl,show pc7 3 = 1 by rfl,h013] at h';exact h');rw [hsw12 0 1 6] at h0;have hneg:=congr_arg Neg.neg h0;simpa only [neg_neg,neg_zero] using hneg
  have t024 : T28_sum 0 2 4 = 0:=by have h0 : T28_sum 0 2 4 = 0:=(by have h':=hd 0 1 3;rw [show pd7 0 = 0 by rfl,show pd7 1 = 2 by rfl,show pd7 3 = 4 by rfl,show sd7 0 * sd7 1 * sd7 3 = 1 by rfl,one_mul,h013] at h';exact h');exact h0
  have t156 : T28_sum 1 5 6 = 0:=by have h0 : T28_sum 6 5 1 = 0:=(by have h':=hc 1 2 3;rw [show pc7 1 = 6 by rfl,show pc7 2 = 5 by rfl,show pc7 3 = 1 by rfl,h123] at h';exact h');rw [hs 5 6 1] at h0;rw [hsw12 5 1 6] at h0;rw [hs 1 5 6] at h0;have hneg:=congr_arg Neg.neg h0;simpa only [neg_neg,neg_zero] using hneg
  have t124 : T28_sum 1 2 4 = 0:=by have h0 : T28_sum 2 1 4 = 0:=(by have h':=hd 1 2 3;rw [show pd7 1 = 2 by rfl,show pd7 2 = 1 by rfl,show pd7 3 = 4 by rfl,show sd7 1 * sd7 2 * sd7 3 = -1 by rfl,neg_one_mul,h123] at h';have hneg:=congr_arg Neg.neg h';simpa only [neg_neg,neg_zero] using hneg);rw [hs 1 2 4] at h0;have hneg:=congr_arg Neg.neg h0;simpa only [neg_neg,neg_zero] using hneg
  have t456 : T28_sum 4 5 6 = 0:=by have h0 : T28_sum 6 5 4 = 0:=(by have h':=hc 1 2 5;rw [show pc7 1 = 6 by rfl,show pc7 2 = 5 by rfl,show pc7 5 = 4 by rfl,h125] at h';exact h');rw [hs 5 6 4] at h0;rw [hsw12 5 4 6] at h0;rw [hs 4 5 6] at h0;have hneg:=congr_arg Neg.neg h0;simpa only [neg_neg,neg_zero] using hneg
  have t146 : T28_sum 1 4 6 = 432:=by have h0 : T28_sum 6 1 4 = 432:=(by have h':=hc 1 3 5;rw [show pc7 1 = 6 by rfl,show pc7 3 = 1 by rfl,show pc7 5 = 4 by rfl,h135] at h';exact h');rw [hs 1 6 4] at h0;rw [hsw12 1 4 6] at h0;simpa only [neg_neg,neg_zero] using h0
  have t245 : T28_sum 2 4 5 = -432:=by have h0 : T28_sum 2 4 5 = -432:=(by have h':=hd 1 3 5;rw [show pd7 1 = 2 by rfl,show pd7 3 = 4 by rfl,show pd7 5 = 5 by rfl,show sd7 1 * sd7 3 * sd7 5 = -1 by rfl,neg_one_mul,h135] at h';have hneg:=congr_arg Neg.neg h';simpa only [neg_neg,neg_zero] using hneg);exact h0
  have t246 : T28_sum 2 4 6 = 0:=by have h0 : T28_sum 2 4 6 = 0:=(by have h':=hd 1 3 6;rw [show pd7 1 = 2 by rfl,show pd7 3 = 4 by rfl,show pd7 6 = 6 by rfl,show sd7 1 * sd7 3 * sd7 6 = -1 by rfl,neg_one_mul,h136] at h';have hneg:=congr_arg Neg.neg h';simpa only [neg_neg,neg_zero] using hneg);exact h0
  have t034 : T28_sum 0 3 4 = 432:=by have h0 : T28_sum 0 4 3 = -432:=(by have h':=hc 0 5 6;rw [show pc7 0 = 0 by rfl,show pc7 5 = 4 by rfl,show pc7 6 = 3 by rfl,t056] at h';exact h');rw [hsw12 0 3 4] at h0;have hneg:=congr_arg Neg.neg h0;simpa only [neg_neg,neg_zero] using hneg
  have t036 : T28_sum 0 3 6 = 0:=by have h0 : T28_sum 0 6 3 = 0:=(by have h':=hc 0 1 6;rw [show pc7 0 = 0 by rfl,show pc7 1 = 6 by rfl,show pc7 6 = 3 by rfl,t016] at h';exact h');rw [hsw12 0 3 6] at h0;have hneg:=congr_arg Neg.neg h0;simpa only [neg_neg,neg_zero] using hneg
  have t026 : T28_sum 0 2 6 = 0:=by have h0 : T28_sum 0 2 6 = 0:=(by have h':=hd 0 1 6;rw [show pd7 0 = 0 by rfl,show pd7 1 = 2 by rfl,show pd7 6 = 6 by rfl,show sd7 0 * sd7 1 * sd7 6 = -1 by rfl,neg_one_mul,t016] at h';have hneg:=congr_arg Neg.neg h';simpa only [neg_neg,neg_zero] using hneg);exact h0
  have t025 : T28_sum 0 2 5 = 0:=by have h0 : T28_sum 0 5 2 = 0:=(by have h':=hc 0 2 4;rw [show pc7 0 = 0 by rfl,show pc7 2 = 5 by rfl,show pc7 4 = 2 by rfl,t024] at h';exact h');rw [hsw12 0 2 5] at h0;have hneg:=congr_arg Neg.neg h0;simpa only [neg_neg,neg_zero] using hneg
  have t346 : T28_sum 3 4 6 = 0:=by have h0 : T28_sum 6 4 3 = 0:=(by have h':=hc 1 5 6;rw [show pc7 1 = 6 by rfl,show pc7 5 = 4 by rfl,show pc7 6 = 3 by rfl,t156] at h';exact h');rw [hs 4 6 3] at h0;rw [hsw12 4 3 6] at h0;rw [hs 3 4 6] at h0;have hneg:=congr_arg Neg.neg h0;simpa only [neg_neg,neg_zero] using hneg
  have t256 : T28_sum 2 5 6 = 0:=by have h0 : T28_sum 2 5 6 = 0:=(by have h':=hd 1 5 6;rw [show pd7 1 = 2 by rfl,show pd7 5 = 5 by rfl,show pd7 6 = 6 by rfl,show sd7 1 * sd7 5 * sd7 6 = 1 by rfl,one_mul,t156] at h';exact h');exact h0
  have t234 : T28_sum 2 3 4 = 0:=by have h0 : T28_sum 2 4 3 = 0:=(by have h':=hc 4 5 6;rw [show pc7 4 = 2 by rfl,show pc7 5 = 4 by rfl,show pc7 6 = 3 by rfl,t456] at h';exact h');rw [hsw12 2 3 4] at h0;have hneg:=congr_arg Neg.neg h0;simpa only [neg_neg,neg_zero] using hneg
  have t356 : T28_sum 3 5 6 = 0:=by have h0 : T28_sum 3 5 6 = 0:=(by have h':=hd 4 5 6;rw [show pd7 4 = 3 by rfl,show pd7 5 = 5 by rfl,show pd7 6 = 6 by rfl,show sd7 4 * sd7 5 * sd7 6 = -1 by rfl,neg_one_mul,t456] at h';have hneg:=congr_arg Neg.neg h';simpa only [neg_neg,neg_zero] using hneg);exact h0
  have t236 : T28_sum 2 3 6 = 432:=by have h0 : T28_sum 6 2 3 = 432:=(by have h':=hc 1 4 6;rw [show pc7 1 = 6 by rfl,show pc7 4 = 2 by rfl,show pc7 6 = 3 by rfl,t146] at h';exact h');rw [hs 2 6 3] at h0;rw [hsw12 2 3 6] at h0;simpa only [neg_neg,neg_zero] using h0
  have t235 : T28_sum 2 3 5 = 0:=by have h0 : T28_sum 5 2 3 = 0:=(by have h':=hc 2 4 6;rw [show pc7 2 = 5 by rfl,show pc7 4 = 2 by rfl,show pc7 6 = 3 by rfl,t246] at h';exact h');rw [hs 2 5 3] at h0;rw [hsw12 2 3 5] at h0;simpa only [neg_neg,neg_zero] using h0
  have t046 : T28_sum 0 4 6 = 0:=by have h0 : T28_sum 0 4 6 = 0:=(by have h':=hd 0 3 6;rw [show pd7 0 = 0 by rfl,show pd7 3 = 4 by rfl,show pd7 6 = 6 by rfl,show sd7 0 * sd7 3 * sd7 6 = -1 by rfl,neg_one_mul,t036] at h';have hneg:=congr_arg Neg.neg h';simpa only [neg_neg,neg_zero] using hneg);exact h0
  have t035 : T28_sum 0 3 5 = 0:=by have h0 : T28_sum 0 5 3 = 0:=(by have h':=hc 0 2 6;rw [show pc7 0 = 0 by rfl,show pc7 2 = 5 by rfl,show pc7 6 = 3 by rfl,t026] at h';exact h');rw [hsw12 0 3 5] at h0;have hneg:=congr_arg Neg.neg h0;simpa only [neg_neg,neg_zero] using hneg
  have t045 : T28_sum 0 4 5 = 0:=by have h0 : T28_sum 0 5 4 = 0:=(by have h':=hc 0 2 5;rw [show pc7 0 = 0 by rfl,show pc7 2 = 5 by rfl,show pc7 5 = 4 by rfl,t025] at h';exact h');rw [hsw12 0 4 5] at h0;have hneg:=congr_arg Neg.neg h0;simpa only [neg_neg,neg_zero] using hneg
  have t015 : T28_sum 0 1 5 = 0:=by have h0 : T28_sum 0 1 5 = 0:=(by have h':=hd 0 2 5;rw [show pd7 0 = 0 by rfl,show pd7 2 = 1 by rfl,show pd7 5 = 5 by rfl,show sd7 0 * sd7 2 * sd7 5 = 1 by rfl,one_mul,t025] at h';exact h');exact h0
  have t345 : T28_sum 3 4 5 = 0:=by have h0 : T28_sum 5 4 3 = 0:=(by have h':=hc 2 5 6;rw [show pc7 2 = 5 by rfl,show pc7 5 = 4 by rfl,show pc7 6 = 3 by rfl,t256] at h';exact h');rw [hs 4 5 3] at h0;rw [hsw12 4 3 5] at h0;rw [hs 3 4 5] at h0;have hneg:=congr_arg Neg.neg h0;simpa only [neg_neg,neg_zero] using hneg
  have t134 : T28_sum 1 3 4 = 0:=by have h0 : T28_sum 1 4 3 = 0:=(by have h':=hd 2 3 4;rw [show pd7 2 = 1 by rfl,show pd7 3 = 4 by rfl,show pd7 4 = 3 by rfl,show sd7 2 * sd7 3 * sd7 4 = 1 by rfl,one_mul,t234] at h';exact h');rw [hsw12 1 3 4] at h0;have hneg:=congr_arg Neg.neg h0;simpa only [neg_neg,neg_zero] using hneg
  have t145 : T28_sum 1 4 5 = 0:=by have h0 : T28_sum 5 1 4 = 0:=(by have h':=hc 2 3 5;rw [show pc7 2 = 5 by rfl,show pc7 3 = 1 by rfl,show pc7 5 = 4 by rfl,t235] at h';exact h');rw [hs 1 5 4] at h0;rw [hsw12 1 4 5] at h0;simpa only [neg_neg,neg_zero] using h0
  have t023 : T28_sum 0 2 3 = 0:=by have h0 : T28_sum 0 2 3 = 0:=(by have h':=hc 0 4 6;rw [show pc7 0 = 0 by rfl,show pc7 4 = 2 by rfl,show pc7 6 = 3 by rfl,t046] at h';exact h');exact h0
  have t014 : T28_sum 0 1 4 = 0:=by have h0 : T28_sum 0 1 4 = 0:=(by have h':=hc 0 3 5;rw [show pc7 0 = 0 by rfl,show pc7 3 = 1 by rfl,show pc7 5 = 4 by rfl,t035] at h';exact h');exact h0
  have t126 : T28_sum 1 2 6 = 0:=by have h0 : T28_sum 6 1 2 = 0:=(by have h':=hc 1 3 4;rw [show pc7 1 = 6 by rfl,show pc7 3 = 1 by rfl,show pc7 4 = 2 by rfl,t134] at h';exact h');rw [hs 1 6 2] at h0;rw [hsw12 1 2 6] at h0;simpa only [neg_neg,neg_zero] using h0
  have hdisj_all : ∀ x y z : Fin 7, x < y → y < z → T28_sum x y z = 432 * octCross_int x y z:=by
    intro x y z hxy hyz
    have hfin7 : ∀ u : Fin 7, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6:=by decide
    rcases hfin7 x with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases (by decide : ∀ y z : Fin 7, (0 : Fin 7) < y → y < z → y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5) y z hxy hyz with rfl | rfl | rfl | rfl | rfl
      · rcases (by decide : ∀ z : Fin 7, (1 : Fin 7) < z → z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6) z hyz with rfl | rfl | rfl | rfl | rfl
        · rw [h012];rfl
        · rw [h013];rfl
        · rw [t014];rfl
        · rw [t015];rfl
        · rw [t016];rfl
      · rcases (by decide : ∀ z : Fin 7, (2 : Fin 7) < z → z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6) z hyz with rfl | rfl | rfl | rfl
        · rw [t023];rfl
        · rw [t024];rfl
        · rw [t025];rfl
        · rw [t026];rfl
      · rcases (by decide : ∀ z : Fin 7, (3 : Fin 7) < z → z = 4 ∨ z = 5 ∨ z = 6) z hyz with rfl | rfl | rfl
        · rw [t034];rfl
        · rw [t035];rfl
        · rw [t036];rfl
      · rcases (by decide : ∀ z : Fin 7, (4 : Fin 7) < z → z = 5 ∨ z = 6) z hyz with rfl | rfl
        · rw [t045];rfl
        · rw [t046];rfl
      · have hz : z = 6:=(by decide : ∀ z : Fin 7, (5 : Fin 7) < z → z = 6) z hyz;subst hz;rw [t056];rfl
    · rcases (by decide : ∀ y z : Fin 7, (1 : Fin 7) < y → y < z → y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5) y z hxy hyz with rfl | rfl | rfl | rfl
      · rcases (by decide : ∀ z : Fin 7, (2 : Fin 7) < z → z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6) z hyz with rfl | rfl | rfl | rfl
        · rw [h123];rfl
        · rw [t124];rfl
        · rw [h125];rfl
        · rw [t126];rfl
      · rcases (by decide : ∀ z : Fin 7, (3 : Fin 7) < z → z = 4 ∨ z = 5 ∨ z = 6) z hyz with rfl | rfl | rfl
        · rw [t134];rfl
        · rw [h135];rfl
        · rw [h136];rfl
      · rcases (by decide : ∀ z : Fin 7, (4 : Fin 7) < z → z = 5 ∨ z = 6) z hyz with rfl | rfl
        · rw [t145];rfl
        · rw [t146];rfl
      · have hz : z = 6:=(by decide : ∀ z : Fin 7, (5 : Fin 7) < z → z = 6) z hyz;subst hz;rw [t156];rfl
    · rcases (by decide : ∀ y z : Fin 7, (2 : Fin 7) < y → y < z → y = 3 ∨ y = 4 ∨ y = 5) y z hxy hyz with rfl | rfl | rfl
      · rcases (by decide : ∀ z : Fin 7, (3 : Fin 7) < z → z = 4 ∨ z = 5 ∨ z = 6) z hyz with rfl | rfl | rfl
        · rw [t234];rfl
        · rw [t235];rfl
        · rw [t236];rfl
      · rcases (by decide : ∀ z : Fin 7, (4 : Fin 7) < z → z = 5 ∨ z = 6) z hyz with rfl | rfl
        · rw [t245];rfl
        · rw [t246];rfl
      · have hz : z = 6:=(by decide : ∀ z : Fin 7, (5 : Fin 7) < z → z = 6) z hyz;subst hz;rw [t256];rfl
    · rcases (by decide : ∀ y z : Fin 7, (3 : Fin 7) < y → y < z → y = 4 ∨ y = 5) y z hxy hyz with rfl | rfl
      · rcases (by decide : ∀ z : Fin 7, (4 : Fin 7) < z → z = 5 ∨ z = 6) z hyz with rfl | rfl
        · rw [t345];rfl
        · rw [t346];rfl
      · have hz : z = 6:=(by decide : ∀ z : Fin 7, (5 : Fin 7) < z → z = 6) z hyz;subst hz;rw [t356];rfl
    · have h5 : y = 5 ∧ z = 6:=(by decide : ∀ y z : Fin 7, (4 : Fin 7) < y → y < z → y = 5 ∧ z = 6) y z hxy hyz
      rcases h5 with ⟨rfl, rfl⟩;rw [t456];rfl
    · exact absurd ⟨hxy, hyz⟩ ((by decide : ∀ y z : Fin 7, ¬((5 : Fin 7) < y ∧ y < z)) y z)
    · exact absurd ⟨hxy, hyz⟩ ((by decide : ∀ y z : Fin 7, ¬((6 : Fin 7) < y ∧ y < z)) y z)
  exact hdisj_all a b c hab hbc
private lemma T28_sum_eq_octCross (a b c : Fin 7) :
    T28_sum a b c = 432 * octCross_int a b c:=by
  have hsw12 : ∀ x y z : Fin 7, T28_sum x z y = -T28_sum x y z:=fun x y z=>by rw [← T28_sum_cyc,T28_sum_skew_ab,T28_sum_cyc]
  have hdiag12 : ∀ x z : Fin 7, T28_sum x x z = 0:=fun x z=>by
    have h:=T28_sum_skew_ab x x z
    have h2 : (2 : ℤ) * T28_sum x x z = 0:=by rw [two_mul];exact add_eq_zero_iff_eq_neg.mpr h
    exact (mul_eq_zero.mp h2).resolve_left (by decide)
  have hdiag23 : ∀ x y : Fin 7, T28_sum x y y = 0:=fun x y=>by
    rw [← T28_sum_cyc];exact hdiag12 y x
  have hdiag13 : ∀ x y : Fin 7, T28_sum x y x = 0:=fun x y=>by
    rw [T28_sum_skew_ab y x x,hdiag23,neg_zero]
  by_cases h1 : a = b
  · subst h1;rw [hdiag12];fin_cases a<;>fin_cases c<;>rfl
  by_cases h2 : b = c
  · subst h2;rw [hdiag23];fin_cases a<;>fin_cases b<;>rfl
  by_cases h3 : a = c
  · subst h3;rw [hdiag13];fin_cases a<;>fin_cases b<;>rfl
  have hoc12 : ∀ x y z : Fin 7, octCross_int y x z = -octCross_int x y z:=by decide
  have hoc23 : ∀ x y z : Fin 7, octCross_int x z y = -octCross_int x y z:=by decide
  have hlt_all : ∀ x y z : Fin 7, x ≠ y → y ≠ z → x ≠ z → T28_sum x y z = 432 * octCross_int x y z:=by
    intro x y z hxy hyz hxz
    rcases lt_or_gt_of_ne hxy with h1 | h1 <;>
    rcases lt_or_gt_of_ne hyz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hxz with h3 | h3
    · exact T28_sum_eq_octCross_lt x y z h1 h2
    · exact absurd (lt_trans h1 h2) (not_lt.mpr h3.le)
    · have h:=T28_sum_eq_octCross_lt x z y h3 h2
      rw [hsw12 x y z,hoc23 x y z] at h
      have hneg:=congr_arg Neg.neg h;simpa only [mul_neg,neg_neg] using hneg
    · have h:=T28_sum_eq_octCross_lt z x y h3 h1
      have ht : T28_sum z x y = T28_sum x y z:=(T28_sum_cyc z x y).symm
      have hoc : octCross_int z x y = octCross_int x y z :=
        (by decide : ∀ p q r : Fin 7, octCross_int r p q = octCross_int p q r) x y z
      rw [ht,hoc] at h;exact h
    · have h:=T28_sum_eq_octCross_lt y x z h1 h3
      rw [T28_sum_skew_ab x y z,hoc12 x y z] at h
      have hneg:=congr_arg Neg.neg h;simpa only [mul_neg,neg_neg] using hneg
    · have h:=T28_sum_eq_octCross_lt y z x h2 h3
      have ht : T28_sum y z x = T28_sum x y z:=T28_sum_cyc x y z
      have hoc : octCross_int y z x = octCross_int x y z :=
        (by decide : ∀ p q r : Fin 7, octCross_int q r p = octCross_int p q r) x y z
      rw [ht,hoc] at h;exact h
    · exact absurd (lt_trans h2 h1) (not_lt.mpr h3.le)
    · have h:=T28_sum_eq_octCross_lt z y x h2 h1
      have ht : T28_sum z y x = -T28_sum x y z:=by rw [hsw12 z x y,← T28_sum_cyc z x y]
      have hoc : octCross_int z y x = -octCross_int x y z :=
        (by decide : ∀ p q r : Fin 7, octCross_int r q p = -octCross_int p q r) x y z
      rw [ht,hoc] at h
      have hneg:=congr_arg Neg.neg h;simpa only [mul_neg,neg_neg] using hneg
  exact hlt_all a b c h1 h2 h3
private lemma phiPSU_isG2 (A : SU33) : IsG2 (phiPSUMat A):=by
  refine isG2_of_orth_and_dot (phiPSUMat_orth A) fun u v w => ?_
  have hT_vec : ∀ x y z : Fin 7 → ℂ,
      (∑ i : Fin 28, ∑ j : Fin 28, ∑ k : Fin 28,
        ((C7_int.map (Int.cast : ℤ → ℂ)).transpose.mulVec x) i *
        ((C7_int.map (Int.cast : ℤ → ℂ)).transpose.mulVec y) j *
        ((C7_int.map (Int.cast : ℤ → ℂ)).transpose.mulVec z) k *
        (T28_fn i j k : ℂ)) =
      432 * dotProduct x (octCross y z):=by
    intro x y z
    have hdot_eq : dotProduct x (octCross y z) =
        ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, x a * y b * z c * (octCross_int a b c : ℂ):=by
      have hx : x = ∑ a : Fin 7, x a • Pi.single a (1 : ℂ):=by funext i;simp [Finset.sum_apply,Pi.single_apply]
      have hy : y = ∑ b : Fin 7, y b • Pi.single b (1 : ℂ):=by funext i;simp [Finset.sum_apply,Pi.single_apply]
      have hz : z = ∑ c : Fin 7, z c • Pi.single c (1 : ℂ):=by funext i;simp [Finset.sum_apply,Pi.single_apply]
      conv_lhs=>rw [hx,hy,hz]
      simp only [sum_dotProduct]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [octCross_sum_left,dotProduct_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [octCross_sum_right,dotProduct_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [octCross_smul_left, octCross_smul_right, smul_dotProduct, dotProduct_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, ← octCross_int_cast]
      ring
    rw [hdot_eq,Finset.mul_sum]
    have hmv : ∀ (w : Fin 7 → ℂ) (r : Fin 28),
        ((C7_int.map (Int.cast : ℤ → ℂ)).transpose.mulVec w) r = ∑ a : Fin 7, (C7_int a r : ℂ) * w a:=by
      intro w r;simp [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Matrix.map_apply]
    simp_rw [hmv]
    have hexp : ∀ i j k : Fin 28,
        (∑ a : Fin 7, (C7_int a i : ℂ) * x a) *
        (∑ b : Fin 7, (C7_int b j : ℂ) * y b) *
        (∑ c : Fin 7, (C7_int c k : ℂ) * z c) * (T28_fn i j k : ℂ) =
        ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7,
          (C7_int a i : ℂ) * x a * ((C7_int b j : ℂ) * y b) * ((C7_int c k : ℂ) * z c) * (T28_fn i j k : ℂ):=by
      intro i j k
      calc (∑ a : Fin 7, (C7_int a i : ℂ) * x a) * (∑ b : Fin 7, (C7_int b j : ℂ) * y b) *
             (∑ c : Fin 7, (C7_int c k : ℂ) * z c) * (T28_fn i j k : ℂ)
          = (∑ a : Fin 7, (C7_int a i : ℂ) * x a * (∑ b : Fin 7, (C7_int b j : ℂ) * y b)) *
             (∑ c : Fin 7, (C7_int c k : ℂ) * z c) * (T28_fn i j k : ℂ):=by rw [Finset.sum_mul]
        _ = (∑ a : Fin 7, (C7_int a i : ℂ) * x a * (∑ b : Fin 7, (C7_int b j : ℂ) * y b) *
             (∑ c : Fin 7, (C7_int c k : ℂ) * z c)) * (T28_fn i j k : ℂ):=by rw [Finset.sum_mul]
        _ = ∑ a : Fin 7, (C7_int a i : ℂ) * x a * (∑ b : Fin 7, (C7_int b j : ℂ) * y b) *
             (∑ c : Fin 7, (C7_int c k : ℂ) * z c) * (T28_fn i j k : ℂ):=by rw [Finset.sum_mul]
        _ = ∑ a : Fin 7, ∑ b : Fin 7, (C7_int a i : ℂ) * x a * ((C7_int b j : ℂ) * y b) *
             (∑ c : Fin 7, (C7_int c k : ℂ) * z c) * (T28_fn i j k : ℂ):=by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [show (C7_int a i : ℂ) * x a * (∑ b : Fin 7, (C7_int b j : ℂ) * y b) =
                ∑ b : Fin 7, (C7_int a i : ℂ) * x a * ((C7_int b j : ℂ) * y b) from Finset.mul_sum ..,
              Finset.sum_mul, Finset.sum_mul]
        _ = _:=by
            refine Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum,Finset.sum_mul]
    simp_rw [hexp]
    have hsw : ∀ (f : Fin 28 → Fin 28 → Fin 28 → Fin 7 → Fin 7 → Fin 7 → ℂ),
        (∑ i, ∑ j, ∑ k, ∑ a, ∑ b, ∑ c, f i j k a b c) =
        ∑ a, ∑ b, ∑ c, ∑ i, ∑ j, ∑ k, f i j k a b c:=by
      intro f
      have s1 : ∀ {γ₁ γ₂ γ₃ δ : Type} [Fintype γ₁] [Fintype γ₂] [Fintype γ₃] [Fintype δ]
          (g : γ₁ → γ₂ → γ₃ → δ → ℂ),
          (∑ x, ∑ y, ∑ z, ∑ t, g x y z t) = ∑ t, ∑ x, ∑ y, ∑ z, g x y z t:=by
        intro γ₁ γ₂ γ₃ δ _ _ _ _ g
        calc (∑ x, ∑ y, ∑ z, ∑ t, g x y z t)
            = ∑ x, ∑ y, ∑ t, ∑ z, g x y z t :=
              Finset.sum_congr rfl fun x _=>Finset.sum_congr rfl fun y _=>Finset.sum_comm
          _ = ∑ x, ∑ t, ∑ y, ∑ z, g x y z t:=Finset.sum_congr rfl fun x _=>Finset.sum_comm
          _ = ∑ t, ∑ x, ∑ y, ∑ z, g x y z t:=Finset.sum_comm
      calc (∑ i, ∑ j, ∑ k, ∑ a, ∑ b, ∑ c, f i j k a b c)
          = ∑ i, ∑ j, ∑ a, ∑ k, ∑ b, ∑ c, f i j k a b c :=
            Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>Finset.sum_comm
        _ = ∑ i, ∑ a, ∑ j, ∑ k, ∑ b, ∑ c, f i j k a b c :=
            Finset.sum_congr rfl fun _ _=>Finset.sum_comm
        _ = ∑ a, ∑ i, ∑ j, ∑ k, ∑ b, ∑ c, f i j k a b c:=Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ i, ∑ j, ∑ k, ∑ c, f i j k a b c:=Finset.sum_congr rfl fun _ _=>s1 _
        _ = ∑ a, ∑ b, ∑ c, ∑ i, ∑ j, ∑ k, f i j k a b c :=
            Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>s1 _
    rw [hsw]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    calc (∑ i, ∑ j, ∑ k, (C7_int a i : ℂ) * x a * ((C7_int b j : ℂ) * y b) * ((C7_int c k : ℂ) * z c) * (T28_fn i j k : ℂ))
        = x a * y b * z c * (T28_sum a b c : ℂ):=by
          unfold T28_sum;simp only [Int.cast_sum,Int.cast_mul,Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _=>by ring
      _ = 432 * (x a * y b * z c * (octCross_int a b c : ℂ)):=by
          rw [T28_sum_eq_octCross];push_cast;ring
  have hint_c : ∀ x : Fin 7 → ℂ,
      (C7_int.map (Int.cast : ℤ → ℂ)).transpose.mulVec ((phiPSUMat A).mulVec x) =
      ((suActMat A).map (Int.cast : ℤ → ℂ)).mulVec ((C7_int.map (Int.cast : ℤ → ℂ)).transpose.mulVec x):=by
    intro x
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
    congr 1
    have hint:=C7_int_suActMat_intertwine A
    unfold phiPSUMat
    rw [Matrix.mul_smul,mat_map_transpose,mat_map_mul,mat_map_mul,← hint]
    ext i j
    simp only [Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,Int.cast_mul,Int.cast_ofNat]
    ring
  have h432 : (432 : ℂ) * dotProduct ((phiPSUMat A).mulVec u) (octCross ((phiPSUMat A).mulVec v) ((phiPSUMat A).mulVec w)) =
      (432 : ℂ) * dotProduct u (octCross v w):=by
    rw [← hT_vec,← hT_vec,hint_c u,hint_c v,hint_c w]
    let e:=Equiv.ofBijective (suPerm A) (suPerm_bijective A)
    have hsmv : ∀ (y : Fin 28 → ℂ) (i : Fin 28),
        ((suActMat A).map (Int.cast : ℤ → ℂ)).mulVec y (e i) = (suSgn A i : ℂ) * y i:=by
      intro y i
      simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,suActMat,Matrix.of_apply]
      rw [Finset.sum_eq_single i]
      · change ((if suPerm A i = suPerm A i then suSgn A i else 0 : ℤ) : ℂ) * y i = _
        rw [if_pos rfl]
      · intro r _ hr
        have hne : suPerm A i ≠ suPerm A r:=fun h=>hr (e.injective h.symm)
        change ((if suPerm A i = suPerm A r then suSgn A r else 0 : ℤ) : ℂ) * y r = 0
        rw [if_neg hne,Int.cast_zero,zero_mul]
      · intro h;exact absurd (Finset.mem_univ _) h
    have hreidx : ∀ f : Fin 28 → Fin 28 → Fin 28 → ℂ,
        (∑ i, ∑ j, ∑ k, f i j k) = ∑ i, ∑ j, ∑ k, f (e i) (e j) (e k):=by
      intro f
      calc (∑ i, ∑ j, ∑ k, f i j k)
          = ∑ i, ∑ j, ∑ k, f (e i) j k:=(Equiv.sum_comp e _).symm
        _ = ∑ i, ∑ j, ∑ k, f (e i) (e j) k:=Finset.sum_congr rfl fun _ _=>(Equiv.sum_comp e _).symm
        _ = ∑ i, ∑ j, ∑ k, f (e i) (e j) (e k) :=
            Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>(Equiv.sum_comp e _).symm
    rw [hreidx]
    refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun k _ => ?_
    rw [hsmv _ i,hsmv _ j,hsmv _ k]
    have hT:=congr_arg (Int.cast : ℤ → ℂ) (suAct_pres_T28 A i j k)
    simp only [Int.cast_mul] at hT
    let xu:=((C7_int.map (Int.cast : ℤ → ℂ)).transpose.mulVec u) i
    let yv:=((C7_int.map (Int.cast : ℤ → ℂ)).transpose.mulVec v) j
    let zw:=((C7_int.map (Int.cast : ℤ → ℂ)).transpose.mulVec w) k
    change ((suSgn A i : ℂ) * xu) * ((suSgn A j : ℂ) * yv) * ((suSgn A k : ℂ) * zw) * (T28_fn (suPerm A i) (suPerm A j) (suPerm A k) : ℂ) =
      xu * yv * zw * (T28_fn i j k : ℂ)
    calc ((suSgn A i : ℂ) * xu) * ((suSgn A j : ℂ) * yv) * ((suSgn A k : ℂ) * zw) * (T28_fn (suPerm A i) (suPerm A j) (suPerm A k) : ℂ)
        = xu * yv * zw * ((suSgn A i : ℂ) * (suSgn A j : ℂ) * (suSgn A k : ℂ) * (T28_fn (suPerm A i) (suPerm A j) (suPerm A k) : ℂ)):=by ring
      _ = xu * yv * zw * (T28_fn i j k : ℂ):=by rw [hT]
  exact mul_left_cancel₀ (by norm_num : (432 : ℂ) ≠ 0) h432
private lemma phiPSU_injective : Function.Injective phiPSU:=by
  rw [injective_iff_map_eq_one]
  intro A hA
  have hM : C7_int * suActMat A * C7_int.transpose = (12 : ℤ) • 1:=by
    have h1 : phiPSUMat A = 1:=congr_arg Units.val hA
    unfold phiPSUMat at h1
    ext i j
    have hij:=congr_fun (congr_fun h1 i) j
    simp only [Matrix.smul_apply,Matrix.map_apply,Matrix.one_apply,smul_eq_mul] at hij
    have h12 : ((C7_int * suActMat A * C7_int.transpose) i j : ℂ) = (((12 * if i = j then (1 : ℤ) else 0) : ℤ) : ℂ):=by
      by_cases he : i = j
      · subst he;simp only [↓reduceIte,mul_one,Int.cast_ofNat] at hij ⊢;linear_combination (12 : ℂ) * hij
      · simp only [he,↓reduceIte,mul_zero,Int.cast_zero] at hij ⊢;linear_combination (12 : ℂ) * hij
    have : (C7_int * suActMat A * C7_int.transpose) i j = 12 * if i = j then 1 else 0:=by
      exact_mod_cast h12
    simpa [Matrix.one_apply] using this
  have htr : (∑ j : Fin 28, suSgn A j * (C7_int.transpose * C7_int) (suPerm A j) j) = 84:=by
    have h1 : (C7_int * suActMat A * C7_int.transpose).trace = ((12 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ)).trace :=
      congr_arg Matrix.trace hM
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc] at h1
    simp only [Matrix.trace, Matrix.diag, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h1
    calc (∑ j : Fin 28, suSgn A j * (C7_int.transpose * C7_int) (suPerm A j) j)
        = (C7_int.transpose * C7_int * suActMat A).trace:=by
          simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply,suActMat,Matrix.of_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single (suPerm A j)]
          · simp only [↓reduceIte,mul_comm (suSgn A j)]
            congr 1;refine Finset.sum_congr rfl fun x _=>mul_comm _ _
          · intro r _ hr;simp [hr]
          · intro h;exact absurd (Finset.mem_univ _) h
      _ = 84:=by change (∑ i : Fin 28, (C7_int.transpose * C7_int * suActMat A) i i) = 84;simpa using h1
  have hle3 : ∀ j : Fin 28, suSgn A j * (C7_int.transpose * C7_int) (suPerm A j) j ≤ 3:=by
    intro j
    have hs:=suSgn_sq A j
    have hbound_bool : ((List.finRange 28).all fun i=>(List.finRange 28).all fun k =>
      decide (|((3 : ℤ) • (1 : Matrix (Fin 28) (Fin 28) ℤ) - W28_int) i k| ≤ 3)) = true:=by decide
    have hbound : ∀ i k : Fin 28, |(C7_int.transpose * C7_int) i k| ≤ 3:=by
      intro i k;rw [C7_CTC]
      exact of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp hbound_bool) i (List.mem_finRange i))) k (List.mem_finRange k))
    have hsb : suSgn A j = 1 ∨ suSgn A j = -1:=by
      have : (suSgn A j - 1) * (suSgn A j + 1) = 0:=by linear_combination hs
      rcases mul_eq_zero.mp this with h | h<;>[exact Or.inl (by linarith);exact Or.inr (by linarith)]
    rcases hsb with h | h<;>rw [h]
    · have:=abs_le.mp (hbound (suPerm A j) j);omega
    · have:=abs_le.mp (hbound (suPerm A j) j);omega
  have heq3 : ∀ j : Fin 28, suSgn A j * (C7_int.transpose * C7_int) (suPerm A j) j = 3:=by
    by_contra hnot;push_neg at hnot;obtain ⟨j0, hj0⟩:=hnot
    have hlt : suSgn A j0 * (C7_int.transpose * C7_int) (suPerm A j0) j0 < 3 :=
      lt_of_le_of_ne (hle3 j0) hj0
    have hsum_lt : (∑ j : Fin 28, suSgn A j * (C7_int.transpose * C7_int) (suPerm A j) j) <
        ∑ _j : Fin 28, (3 : ℤ) :=
      Finset.sum_lt_sum (fun j _=>hle3 j) ⟨j0, Finset.mem_univ _, hlt⟩
    simp at hsum_lt;omega
  have hfix : ∀ j : Fin 28, suPerm A j = j:=by
    intro j;by_contra hne
    have hlt1 : ∀ i k : Fin 28, i ≠ k → |(C7_int.transpose * C7_int) i k| ≤ 1:=by
      intro i k hik;rw [C7_CTC]
      simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,hik,↓reduceIte,mul_zero,zero_sub,abs_neg]
      have : ∀ a b : Fin 28, |W28_int a b| ≤ 1:=by decide
      exact this i k
    have hs:=suSgn_sq A j
    have hsb : suSgn A j = 1 ∨ suSgn A j = -1:=by
      rcases mul_eq_zero.mp (show (suSgn A j - 1) * (suSgn A j + 1) = 0 by linear_combination hs) with h | h <;>
        [exact Or.inl (by linarith);exact Or.inr (by linarith)]
    have h3:=heq3 j;have h1:=abs_le.mp (hlt1 (suPerm A j) j hne)
    rcases hsb with h | h<;>rw [h] at h3<;>omega
  have hline : ∀ j : Fin 28, ∃ lam : F9, A.1.1.mulVec (iso28 j) = lam • iso28 j:=fun j=>by
    have h:=suPerm_spec A j;rw [hfix j] at h;exact ⟨_, h⟩
  obtain ⟨l0, hl0⟩:=hline 0
  obtain ⟨l1, hl1⟩:=hline 1
  obtain ⟨l4, hl4⟩:=hline 4
  obtain ⟨l5, hl5⟩:=hline 5
  have hi0_0 : iso28 0 0 = 0:=rfl;have hi0_1 : iso28 0 1 = 1:=rfl;have hi0_2 : iso28 0 2 = ⟨1, 2⟩:=rfl
  have hi1_0 : iso28 1 0 = 0:=rfl;have hi1_1 : iso28 1 1 = 1:=rfl;have hi1_2 : iso28 1 2 = ⟨2, 2⟩:=rfl
  have hi4_0 : iso28 4 0 = 1:=rfl;have hi4_1 : iso28 4 1 = 0:=rfl;have hi4_2 : iso28 4 2 = ⟨1, 2⟩:=rfl
  have hi5_0 : iso28 5 0 = 1:=rfl;have hi5_1 : iso28 5 1 = 0:=rfl;have hi5_2 : iso28 5 2 = ⟨2, 2⟩:=rfl
  have h00:=congr_fun hl0 0;have h01:=congr_fun hl0 1;have h02:=congr_fun hl0 2
  have h10:=congr_fun hl1 0;have h11:=congr_fun hl1 1;have h12:=congr_fun hl1 2
  have h40:=congr_fun hl4 0;have h41:=congr_fun hl4 1;have h42:=congr_fun hl4 2
  have h50:=congr_fun hl5 0;have h51:=congr_fun hl5 1;have h52:=congr_fun hl5 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
    hi0_0, hi0_1, hi0_2, hi1_0, hi1_1, hi1_2, hi4_0, hi4_1, hi4_2, hi5_0, hi5_1, hi5_2,
    mul_zero, mul_one, zero_add, add_zero] at h00 h01 h02 h10 h11 h12 h40 h41 h42 h50 h51 h52
  have hA_scalar : A.1.1 = l0 • 1:=by
    have hinv_diff : F9.mk 2 2 - F9.mk 1 2 = 1:=by decide
    have ha01 : A.1.1 0 1 = 0 ∧ A.1.1 0 2 = 0:=by
      have : A.1.1 0 2 = 0:=by
        have hsub : A.1.1 0 2 * (F9.mk 2 2 - F9.mk 1 2) = 0:=by linear_combination h10 - h00
        rw [hinv_diff,mul_one] at hsub;exact hsub
      exact ⟨by simpa [this] using h00, this⟩
    have ha10 : A.1.1 1 0 = 0 ∧ A.1.1 1 2 = 0:=by
      have : A.1.1 1 2 = 0:=by
        have hsub : A.1.1 1 2 * (F9.mk 2 2 - F9.mk 1 2) = 0:=by linear_combination h51 - h41
        rw [hinv_diff,mul_one] at hsub;exact hsub
      exact ⟨by simpa [this] using h41, this⟩
    have ha22 : A.1.1 2 2 = l0 ∧ A.1.1 2 1 = 0:=by
      have heq1 : A.1.1 1 1 = l0:=by simpa [ha10.2] using h01
      have heq2 : A.1.1 1 1 = l1:=by simpa [ha10.2] using h11
      have hl01 : l1 = l0:=by rw [← heq1,heq2]
      have hd : A.1.1 2 2 * (F9.mk 2 2 - F9.mk 1 2) = l0 * (F9.mk 2 2 - F9.mk 1 2):=by
        rw [hl01] at h12;linear_combination h12 - h02
      have h22 : A.1.1 2 2 = l0:=by rw [hinv_diff,mul_one,mul_one] at hd;exact hd
      have h21 : A.1.1 2 1 = 0:=by rw [h22] at h02;linear_combination h02
      exact ⟨h22, h21⟩
    have ha00 : A.1.1 0 0 = l0 ∧ A.1.1 2 0 = 0:=by
      have heq1 : A.1.1 0 0 = l4:=by simpa [ha01.2] using h40
      have heq2 : A.1.1 0 0 = l5:=by simpa [ha01.2] using h50
      have hl45 : l5 = l4:=by rw [← heq1,heq2]
      have hd : A.1.1 2 2 * (F9.mk 2 2 - F9.mk 1 2) = l4 * (F9.mk 2 2 - F9.mk 1 2):=by
        rw [hl45] at h52;linear_combination h52 - h42
      have h22' : A.1.1 2 2 = l4:=by rw [hinv_diff,mul_one,mul_one] at hd;exact hd
      have hl40 : l4 = l0:=by rw [← h22',ha22.1]
      have h00' : A.1.1 0 0 = l0:=by rw [heq1,hl40]
      have h20 : A.1.1 2 0 = 0:=by rw [hl40,ha22.1] at h42;linear_combination h42
      exact ⟨h00', h20⟩
    have ha11 : A.1.1 1 1 = l0:=by simpa [ha10.2] using h01
    ext i j;fin_cases i<;>fin_cases j <;>
      simp [Matrix.one_apply,ha00,ha01,ha10,ha11,ha22,mul_one,mul_zero]
  have hunit : l0 * f9Conj l0 = 1:=by
    have h:=congr_fun (congr_fun A.2.1 0) 0
    rw [hA_scalar] at h
    have hc1 : f9Conj (1 : F9) = 1:=rfl
    have hc0 : f9Conj (0 : F9) = 0:=rfl
    simpa [Matrix.mul_apply, f9CT, Matrix.transpose_apply, Matrix.map_apply, Matrix.one_apply,
      Fin.sum_univ_three, hc1, hc0, mul_comm] using h
  have hdet : l0 ^ 3 = 1:=by
    have h:=A.2.2;rw [hA_scalar,Matrix.det_smul,Fintype.card_fin,Matrix.det_one,mul_one] at h
    exact h
  have hl0_one : l0 = 1:=f9_center_triv l0 hunit hdet
  exact Subtype.ext (Units.ext (by show A.1.1 = 1;rw [hA_scalar,hl0_one,one_smul]))
private lemma phiPSU_isIrreducibleOn : IsIrreducibleOn (Set.range fun g=>(phiPSU g).1):=by
  refine isIrreducible_of_comm_scalar _
    (by rintro _ ⟨g, rfl⟩;exact phiPSUMat_real g)
    (by rintro _ ⟨g, rfl⟩;exact phiPSUMat_orth g)
    fun P hP => ?_
  have hMd : (M_diag_int.map (Int.cast : ℤ → ℂ)) * P = P * (M_diag_int.map (Int.cast : ℤ → ℂ)):=by
    rw [← phiPSU_A_diag];exact hP _ ⟨A_diag_SU, rfl⟩
  have hMc : (M_cyc_int.map (Int.cast : ℤ → ℂ)) * P = P * (M_cyc_int.map (Int.cast : ℤ → ℂ)):=by
    rw [← phiPSU_A_cyc];exact hP _ ⟨A_cyc_SU, rfl⟩
  have hMr : (M_ref2_int.map (Int.cast : ℤ → ℂ)) * P = P * (M_ref2_int.map (Int.cast : ℤ → ℂ)):=by
    have h:=hP _ ⟨A_ref_SU, rfl⟩
    change phiPSUMat A_ref_SU * P = P * phiPSUMat A_ref_SU at h
    rw [phiPSU_A_ref,Matrix.smul_mul,Matrix.mul_smul] at h
    exact smul_right_injective _ (by norm_num : (2 : ℂ)⁻¹ ≠ 0) h
  have hd : ∀ i j : Fin 7, (M_diag_int.map (Int.cast : ℤ → ℂ) * P) i j = (P * M_diag_int.map (Int.cast : ℤ → ℂ)) i j :=
    fun i j=>congr_fun (congr_fun hMd i) j
  have hc : ∀ i j : Fin 7, (M_cyc_int.map (Int.cast : ℤ → ℂ) * P) i j = (P * M_cyc_int.map (Int.cast : ℤ → ℂ)) i j :=
    fun i j=>congr_fun (congr_fun hMc i) j
  have hr : ∀ i j : Fin 7, (M_ref2_int.map (Int.cast : ℤ → ℂ) * P) i j = (P * M_ref2_int.map (Int.cast : ℤ → ℂ)) i j :=
    fun i j=>congr_fun (congr_fun hMr i) j
  have hMdL : ∀ i j : Fin 7, (M_diag_int.map (Int.cast : ℤ → ℂ) * P) i j =
      match i.1 with | 0=>P 0 j | 1 => -P 2 j | 2=>P 1 j | 3 => -P 4 j | 4=>P 3 j | 5 => -P 5 j | _ => -P 6 j:=by
    intro i j
    have hsp : ∀ (r k : Fin 7) (v : ℤ), (∀ t : Fin 7, t ≠ k → M_diag_int r t = 0) → M_diag_int r k = v →
        (M_diag_int.map (Int.cast : ℤ → ℂ) * P) r j = (v : ℂ) * P k j:=fun r k v hz hv=>by
      rw [Matrix.mul_apply,Finset.sum_eq_single k]
      · simp only [Matrix.map_apply,hv]
      · intro t _ ht;simp only [Matrix.map_apply,hz t ht,Int.cast_zero,zero_mul]
      · intro h;exact absurd (Finset.mem_univ _) h
    rcases (by decide : ∀ u : Fin 7, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6) i with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simpa using hsp 0 0 1 (by decide) rfl
    · simpa using hsp 1 2 (-1) (by decide) rfl
    · simpa using hsp 2 1 1 (by decide) rfl
    · simpa using hsp 3 4 (-1) (by decide) rfl
    · simpa using hsp 4 3 1 (by decide) rfl
    · simpa using hsp 5 5 (-1) (by decide) rfl
    · simpa using hsp 6 6 (-1) (by decide) rfl
  have hMdR : ∀ i j : Fin 7, (P * M_diag_int.map (Int.cast : ℤ → ℂ)) i j =
      match j.1 with | 0=>P i 0 | 1=>P i 2 | 2 => -P i 1 | 3=>P i 4 | 4 => -P i 3 | 5 => -P i 5 | _ => -P i 6:=by
    intro i j
    have hsp : ∀ (c k : Fin 7) (v : ℤ), (∀ t : Fin 7, t ≠ k → M_diag_int t c = 0) → M_diag_int k c = v →
        (P * M_diag_int.map (Int.cast : ℤ → ℂ)) i c = P i k * (v : ℂ):=fun c k v hz hv=>by
      rw [Matrix.mul_apply,Finset.sum_eq_single k]
      · simp only [Matrix.map_apply,hv]
      · intro t _ ht;simp only [Matrix.map_apply,hz t ht,Int.cast_zero,mul_zero]
      · intro h;exact absurd (Finset.mem_univ _) h
    rcases (by decide : ∀ u : Fin 7, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6) j with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simpa using hsp 0 0 1 (by decide) rfl
    · simpa using hsp 1 2 1 (by decide) rfl
    · simpa using hsp 2 1 (-1) (by decide) rfl
    · simpa using hsp 3 4 1 (by decide) rfl
    · simpa using hsp 4 3 (-1) (by decide) rfl
    · simpa using hsp 5 5 (-1) (by decide) rfl
    · simpa using hsp 6 6 (-1) (by decide) rfl
  have hMcL : ∀ i j : Fin 7, (M_cyc_int.map (Int.cast : ℤ → ℂ) * P) i j =
      match i.1 with | 0=>P 0 j | 1=>P 3 j | 2=>P 4 j | 3=>P 6 j | 4=>P 5 j | 5=>P 2 j | _=>P 1 j:=by
    intro i j
    have hsp : ∀ (r k : Fin 7), (∀ t : Fin 7, t ≠ k → M_cyc_int r t = 0) → M_cyc_int r k = 1 →
        (M_cyc_int.map (Int.cast : ℤ → ℂ) * P) r j = P k j:=fun r k hz hv=>by
      rw [Matrix.mul_apply,Finset.sum_eq_single k]
      · simp only [Matrix.map_apply,hv,Int.cast_one,one_mul]
      · intro t _ ht;simp only [Matrix.map_apply,hz t ht,Int.cast_zero,zero_mul]
      · intro h;exact absurd (Finset.mem_univ _) h
    rcases (by decide : ∀ u : Fin 7, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6) i with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hsp 0 0 (by decide) rfl
    · exact hsp 1 3 (by decide) rfl
    · exact hsp 2 4 (by decide) rfl
    · exact hsp 3 6 (by decide) rfl
    · exact hsp 4 5 (by decide) rfl
    · exact hsp 5 2 (by decide) rfl
    · exact hsp 6 1 (by decide) rfl
  have hMcR : ∀ i j : Fin 7, (P * M_cyc_int.map (Int.cast : ℤ → ℂ)) i j =
      match j.1 with | 0=>P i 0 | 1=>P i 6 | 2=>P i 5 | 3=>P i 1 | 4=>P i 2 | 5=>P i 4 | _=>P i 3:=by
    intro i j
    have hsp : ∀ (c k : Fin 7), (∀ t : Fin 7, t ≠ k → M_cyc_int t c = 0) → M_cyc_int k c = 1 →
        (P * M_cyc_int.map (Int.cast : ℤ → ℂ)) i c = P i k:=fun c k hz hv=>by
      rw [Matrix.mul_apply,Finset.sum_eq_single k]
      · simp only [Matrix.map_apply,hv,Int.cast_one,mul_one]
      · intro t _ ht;simp only [Matrix.map_apply,hz t ht,Int.cast_zero,mul_zero]
      · intro h;exact absurd (Finset.mem_univ _) h
    rcases (by decide : ∀ u : Fin 7, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6) j with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact hsp 0 0 (by decide) rfl
    · exact hsp 1 6 (by decide) rfl
    · exact hsp 2 5 (by decide) rfl
    · exact hsp 3 1 (by decide) rfl
    · exact hsp 4 2 (by decide) rfl
    · exact hsp 5 4 (by decide) rfl
    · exact hsp 6 3 (by decide) rfl
  have hdd : ∀ i j : Fin 7, (match i.1 with | 0=>P 0 j | 1 => -P 2 j | 2=>P 1 j | 3 => -P 4 j | 4=>P 3 j | 5 => -P 5 j | _ => -P 6 j) =
      (match j.1 with | 0=>P i 0 | 1=>P i 2 | 2 => -P i 1 | 3=>P i 4 | 4 => -P i 3 | 5 => -P i 5 | _ => -P i 6) :=
    fun i j=>by rw [← hMdL,← hMdR,hd]
  have hcc : ∀ i j : Fin 7, (match i.1 with | 0=>P 0 j | 1=>P 3 j | 2=>P 4 j | 3=>P 6 j | 4=>P 5 j | 5=>P 2 j | _=>P 1 j) =
      (match j.1 with | 0=>P i 0 | 1=>P i 6 | 2=>P i 5 | 3=>P i 1 | 4=>P i 2 | 5=>P i 4 | _=>P i 3) :=
    fun i j=>by rw [← hMcL,← hMcR,hc]
  have hd:=fun (i j : Fin 7)=>hdd i j
  have hc:=fun (i j : Fin 7)=>hcc i j
  have h01 : P 0 1 = 0:=by have a : P 0 1 = P 0 2:=hdd 0 1;have b : P 0 2 = -P 0 1:=hdd 0 2;linear_combination (a + b) / 2
  have h02 : P 0 2 = 0:=by have a : P 0 1 = P 0 2:=hdd 0 1;have b : P 0 2 = -P 0 1:=hdd 0 2;linear_combination (-a + b) / 2
  have h03 : P 0 3 = 0:=by have a : P 0 3 = P 0 4:=hdd 0 3;have b : P 0 4 = -P 0 3:=hdd 0 4;linear_combination (a + b) / 2
  have h04 : P 0 4 = 0:=by have a : P 0 3 = P 0 4:=hdd 0 3;have b : P 0 4 = -P 0 3:=hdd 0 4;linear_combination (-a + b) / 2
  have h05 : P 0 5 = 0:=by have a : P 0 5 = -P 0 5:=hdd 0 5;linear_combination a / 2
  have h06 : P 0 6 = 0:=by have a : P 0 6 = -P 0 6:=hdd 0 6;linear_combination a / 2
  have h10 : P 1 0 = 0:=by have a : -P 2 0 = P 1 0:=hdd 1 0;have b : P 1 0 = P 2 0:=hdd 2 0;linear_combination (-a + b) / 2
  have h20 : P 2 0 = 0:=by have a : -P 2 0 = P 1 0:=hdd 1 0;have b : P 1 0 = P 2 0:=hdd 2 0;linear_combination (-a - b) / 2
  have h30 : P 3 0 = 0:=by have a : -P 4 0 = P 3 0:=hdd 3 0;have b : P 3 0 = P 4 0:=hdd 4 0;linear_combination (-a + b) / 2
  have h40 : P 4 0 = 0:=by have a : -P 4 0 = P 3 0:=hdd 3 0;have b : P 3 0 = P 4 0:=hdd 4 0;linear_combination (-a - b) / 2
  have h50 : P 5 0 = 0:=by have a : -P 5 0 = P 5 0:=hdd 5 0;linear_combination -a / 2
  have h60 : P 6 0 = 0:=by have a : -P 6 0 = P 6 0:=hdd 6 0;linear_combination -a / 2
  have h15 : P 1 5 = 0:=by have a : -P 2 5 = -P 1 5:=hdd 1 5;have b : P 1 5 = -P 2 5:=hdd 2 5;linear_combination (a + b) / 2
  have h25 : P 2 5 = 0:=by have a : -P 2 5 = -P 1 5:=hdd 1 5;have b : P 1 5 = -P 2 5:=hdd 2 5;linear_combination (-a + b) / 2
  have h16 : P 1 6 = 0:=by have a : -P 2 6 = -P 1 6:=hdd 1 6;have b : P 1 6 = -P 2 6:=hdd 2 6;linear_combination (a + b) / 2
  have h26 : P 2 6 = 0:=by have a : -P 2 6 = -P 1 6:=hdd 1 6;have b : P 1 6 = -P 2 6:=hdd 2 6;linear_combination (-a + b) / 2
  have h35 : P 3 5 = 0:=by have a : -P 4 5 = -P 3 5:=hdd 3 5;have b : P 3 5 = -P 4 5:=hdd 4 5;linear_combination (a + b) / 2
  have h45 : P 4 5 = 0:=by have a : -P 4 5 = -P 3 5:=hdd 3 5;have b : P 3 5 = -P 4 5:=hdd 4 5;linear_combination (-a + b) / 2
  have h36 : P 3 6 = 0:=by have a : -P 4 6 = -P 3 6:=hdd 3 6;have b : P 3 6 = -P 4 6:=hdd 4 6;linear_combination (a + b) / 2
  have h46 : P 4 6 = 0:=by have a : -P 4 6 = -P 3 6:=hdd 3 6;have b : P 3 6 = -P 4 6:=hdd 4 6;linear_combination (-a + b) / 2
  have h51 : P 5 1 = 0:=by have a : -P 5 1 = P 5 2:=hdd 5 1;have b : -P 5 2 = -P 5 1:=hdd 5 2;linear_combination (-a + b) / 2
  have h52 : P 5 2 = 0:=by have a : -P 5 1 = P 5 2:=hdd 5 1;have b : -P 5 2 = -P 5 1:=hdd 5 2;linear_combination (-a - b) / 2
  have h61 : P 6 1 = 0:=by have a : -P 6 1 = P 6 2:=hdd 6 1;have b : -P 6 2 = -P 6 1:=hdd 6 2;linear_combination (-a + b) / 2
  have h62 : P 6 2 = 0:=by have a : -P 6 1 = P 6 2:=hdd 6 1;have b : -P 6 2 = -P 6 1:=hdd 6 2;linear_combination (-a - b) / 2
  have h53 : P 5 3 = 0:=by have a : -P 5 3 = P 5 4:=hdd 5 3;have b : -P 5 4 = -P 5 3:=hdd 5 4;linear_combination (-a + b) / 2
  have h54 : P 5 4 = 0:=by have a : -P 5 3 = P 5 4:=hdd 5 3;have b : -P 5 4 = -P 5 3:=hdd 5 4;linear_combination (-a - b) / 2
  have h63 : P 6 3 = 0:=by have a : -P 6 3 = P 6 4:=hdd 6 3;have b : -P 6 4 = -P 6 3:=hdd 6 4;linear_combination (-a + b) / 2
  have h64 : P 6 4 = 0:=by have a : -P 6 3 = P 6 4:=hdd 6 3;have b : -P 6 4 = -P 6 3:=hdd 6 4;linear_combination (-a - b) / 2
  have h13 : P 1 3 = 0:=by have a : P 3 6 = P 1 3:=hcc 1 6;linear_combination -a + h36
  have h14 : P 1 4 = 0:=by have a : P 3 5 = P 1 4:=hcc 1 5;linear_combination -a + h35
  have h23 : P 2 3 = 0:=by have a : -P 2 3 = P 1 4:=hdd 1 3;linear_combination -a - h14
  have h24 : P 2 4 = 0:=by have a : -P 2 4 = -P 1 3:=hdd 1 4;linear_combination -a + h13
  have h31 : P 3 1 = 0:=by have a : P 3 1 = P 1 6:=hcc 1 1;linear_combination a + h16
  have h32 : P 3 2 = 0:=by have a : P 3 2 = P 1 5:=hcc 1 2;linear_combination a + h15
  have h41 : P 4 1 = 0:=by have a : -P 4 1 = P 3 2:=hdd 3 1;linear_combination -a - h32
  have h42 : P 4 2 = 0:=by have a : -P 4 2 = -P 3 1:=hdd 3 2;linear_combination -a + h31
  have h33 : P 3 3 = P 6 6:=by have a : P 6 6 = P 3 3:=hcc 3 6;linear_combination -a
  have h44 : P 4 4 = P 6 6:=by have a : -P 4 4 = -P 3 3:=hdd 3 4;linear_combination -a + h33
  have h11 : P 1 1 = P 6 6:=by have a : P 3 3 = P 1 1:=hcc 1 3;linear_combination -a + h33
  have h22 : P 2 2 = P 6 6:=by have a : -P 2 2 = -P 1 1:=hdd 1 2;linear_combination -a + h11
  have h55 : P 5 5 = P 6 6:=by have a : P 2 2 = P 5 5:=hcc 5 2;linear_combination -a + h22
  have h34 : P 3 4 = P 6 5:=by have a : P 6 5 = P 3 4:=hcc 3 5;linear_combination -a
  have h43 : P 4 3 = -P 6 5:=by have a : -P 4 3 = P 3 4:=hdd 3 3;linear_combination -a - h34
  have h12 : P 1 2 = P 6 5:=by have a : P 3 4 = P 1 2:=hcc 1 4;linear_combination -a + h34
  have h21 : P 2 1 = -P 6 5:=by have a : -P 2 1 = P 1 2:=hdd 1 1;linear_combination -a - h12
  have h56 : P 5 6 = -P 6 5:=by have a : P 2 1 = P 5 6:=hcc 5 1;linear_combination -a + h21
  have hP_form : P = Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then P 0 0
      else if i = j then P 6 6
      else if (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨ (i = 6 ∧ j = 5) then P 6 5
      else if (i = 2 ∧ j = 1) ∨ (i = 4 ∧ j = 3) ∨ (i = 5 ∧ j = 6) then -P 6 5
      else 0:=by
    ext i j
    rcases (by decide : ∀ u : Fin 7, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6) i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases (by decide : ∀ u : Fin 7, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6) j with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Matrix.of_apply,Fin.reduceEq,and_self,and_false,false_and,or_self,or_false,false_or,↓reduceIte] <;>
    first | exact h01 | exact h02 | exact h03 | exact h04 | exact h05 | exact h06
          | exact h10 | exact h20 | exact h30 | exact h40 | exact h50 | exact h60
          | exact h15 | exact h25 | exact h16 | exact h26 | exact h35 | exact h45
          | exact h36 | exact h46 | exact h51 | exact h52 | exact h61 | exact h62
          | exact h53 | exact h54 | exact h63 | exact h64 | exact h13 | exact h14
          | exact h23 | exact h24 | exact h31 | exact h32 | exact h41 | exact h42
          | exact h11 | exact h22 | exact h33 | exact h44 | exact h55 | exact h12
          | exact h21 | exact h34 | exact h43 | exact h56 | rfl
  have hMr0 : ∀ j : Fin 7, (M_ref2_int.map (Int.cast : ℤ → ℂ) * P) 0 j = P 1 j + P 2 j - P 3 j + P 4 j:=fun j=>by
    rw [Matrix.mul_apply,Fin.sum_univ_seven]
    simp only [Matrix.map_apply,
      show M_ref2_int 0 0 = 0 from rfl, show M_ref2_int 0 1 = 1 from rfl, show M_ref2_int 0 2 = 1 from rfl,
      show M_ref2_int 0 3 = -1 from rfl, show M_ref2_int 0 4 = 1 from rfl, show M_ref2_int 0 5 = 0 from rfl,
      show M_ref2_int 0 6 = 0 from rfl]
    push_cast;ring
  have hMrC1 : ∀ i : Fin 7, (P * M_ref2_int.map (Int.cast : ℤ → ℂ)) i 1 = P i 0 + P i 2 - P i 4 - P i 5:=fun i=>by
    rw [Matrix.mul_apply,Fin.sum_univ_seven]
    simp only [Matrix.map_apply,
      show M_ref2_int 0 1 = 1 from rfl, show M_ref2_int 1 1 = 0 from rfl, show M_ref2_int 2 1 = 1 from rfl,
      show M_ref2_int 3 1 = 0 from rfl, show M_ref2_int 4 1 = -1 from rfl, show M_ref2_int 5 1 = -1 from rfl,
      show M_ref2_int 6 1 = 0 from rfl]
    push_cast;ring
  have hMrC2 : ∀ i : Fin 7, (P * M_ref2_int.map (Int.cast : ℤ → ℂ)) i 2 = P i 0 + P i 1 + P i 3 + P i 5:=fun i=>by
    rw [Matrix.mul_apply,Fin.sum_univ_seven]
    simp only [Matrix.map_apply,
      show M_ref2_int 0 2 = 1 from rfl, show M_ref2_int 1 2 = 1 from rfl, show M_ref2_int 2 2 = 0 from rfl,
      show M_ref2_int 3 2 = 1 from rfl, show M_ref2_int 4 2 = 0 from rfl, show M_ref2_int 5 2 = 1 from rfl,
      show M_ref2_int 6 2 = 0 from rfl]
    push_cast;ring
  have h1_r : P 6 6 - P 6 5 = P 0 0:=by
    have h:=hr 0 1;rw [hMr0,hMrC1,hP_form] at h
    simp only [Matrix.of_apply,Fin.reduceEq,and_self,and_false,false_and,or_self,or_false,false_or,↓reduceIte] at h
    linear_combination h
  have h2_r : P 6 6 + P 6 5 = P 0 0:=by
    have h:=hr 0 2;rw [hMr0,hMrC2,hP_form] at h
    simp only [Matrix.of_apply,Fin.reduceEq,and_self,and_false,false_and,or_self,or_false,false_or,↓reduceIte] at h
    linear_combination h
  have hp65 : P 6 5 = 0:=by linear_combination (h2_r - h1_r) / 2
  have hp66 : P 6 6 = P 0 0:=by linear_combination (h1_r + h2_r) / 2
  refine ⟨P 0 0, ?_⟩
  rw [hP_form];ext i j;fin_cases i<;>fin_cases j<;>simp [Matrix.one_apply,hp65,hp66]
private lemma g2AdMatrix_eq_of_int {M : Matrix (Fin 7) (Fin 7) ℤ} {A : Matrix (Fin 14) (Fin 14) ℤ}
    {s t d : ℤ} (hs : s ≠ 0) (ht : t ≠ 0)
    (horth : M * M.transpose = (s * s) • (1 : Matrix (Fin 7) (Fin 7) ℤ))
    (hconj : ((List.finRange 14).all fun j=>(List.finRange 7).all fun r=>(List.finRange 7).all fun c =>
      ((List.finRange 7).foldl (fun acc2 y=>acc2 +
        ((List.finRange 7).foldl (fun acc1 x=>acc1 + M r x * g2B_int j x y) 0) * M c y) 0) ==
      (List.finRange 14).foldl (fun acc i=>acc + A i j * g2B_int i r c) 0 * d) = true)
    (hscale : (d : ℂ) * (t : ℂ) = (s : ℂ) * (s : ℂ)) :
    g2AdMatrix (((s : ℂ)⁻¹) • M.map (Int.cast : ℤ → ℂ)) = ((t : ℂ)⁻¹) • A.map (Int.cast : ℤ → ℂ):=by
  have hg_orth : (((s : ℂ)⁻¹) • M.map (Int.cast : ℤ → ℂ)).transpose * (((s : ℂ)⁻¹) • M.map (Int.cast : ℤ → ℂ)) = 1:=by
    have hMM : M.transpose * M = (s * s) • (1 : Matrix (Fin 7) (Fin 7) ℤ):=by
      have h1 : (s * s : ℚ) • (1 : Matrix (Fin 7) (Fin 7) ℚ) = (M.map (Int.cast : ℤ → ℚ)) * (M.map (Int.cast : ℤ → ℚ)).transpose:=by
        ext i j;have hij:=congr_arg (Int.cast : ℤ → ℚ) (congr_fun (congr_fun horth i) j)
        simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
          smul_eq_mul, Int.cast_mul, Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero] at hij ⊢
        exact hij.symm
      have hsq : (s : ℚ) * (s : ℚ) ≠ 0:=mul_ne_zero (by exact_mod_cast hs) (by exact_mod_cast hs)
      have hinv : (((s : ℚ) * (s : ℚ))⁻¹ • (M.map (Int.cast : ℤ → ℚ)).transpose) * (M.map (Int.cast : ℤ → ℚ)) = 1:=by
        apply mul_eq_one_comm.mp
        rw [Matrix.mul_smul,← h1,smul_smul,inv_mul_cancel₀ hsq,one_smul]
      ext i j
      have hij:=congr_fun (congr_fun hinv i) j
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.map_apply,
        Matrix.one_apply, smul_eq_mul] at hij
      have hq : ((M.transpose * M) i j : ℚ) = ((s * s) * (if i = j then (1 : ℤ) else 0) : ℚ):=by
        have:=congr_arg (fun z=>((s : ℚ) * (s : ℚ)) * z) hij
        simp only [Finset.mul_sum] at this
        have hl : (∑ k, (s : ℚ) * (s : ℚ) * (((s : ℚ) * (s : ℚ))⁻¹ * (M k i : ℚ) * (M k j : ℚ))) =
            ∑ k, (M k i : ℚ) * (M k j : ℚ):=Finset.sum_congr rfl fun k _=>by
          rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ hsq,one_mul]
        rw [hl] at this
        simpa [Matrix.mul_apply,Matrix.transpose_apply] using this
      simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
      exact_mod_cast hq
    rw [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mat_map_transpose,mat_map_mul,hMM]
    ext i j;simp only [Matrix.smul_apply,Matrix.map_apply,Matrix.one_apply,smul_eq_mul]
    by_cases h : i = j
    · subst h;have hsc : (s : ℂ) ≠ 0:=(by exact_mod_cast hs);simp only [↓reduceIte,Int.cast_mul,Int.cast_one,mul_one];field_simp [hsc]
    · simp only [h,↓reduceIte,Int.cast_zero,mul_zero]
  rw [g2AdMatrix_of_orth hg_orth]
  ext i j
  have hMconj : ∀ r c : Fin 7,
      (M * g2B_int j * M.transpose) r c = d * (∑ k : Fin 14, A k j * g2B_int k r c):=by
    intro r c
    have hj:=(List.all_eq_true.mp hconj) j (List.mem_finRange j)
    have hr:=(List.all_eq_true.mp hj) r (List.mem_finRange r)
    have hc:=beq_iff_eq.mp ((List.all_eq_true.mp hr) c (List.mem_finRange c))
    rw [Matrix.mul_apply,sum_eq_foldl_fin]
    have hinner : ∀ y : Fin 7, (M * g2B_int j) r y = (List.finRange 7).foldl (fun acc1 x=>acc1 + M r x * g2B_int j x y) 0:=by
      intro y;rw [Matrix.mul_apply,sum_eq_foldl_fin]
    simp_rw [hinner,Matrix.transpose_apply]
    rw [hc,sum_eq_foldl_fin,mul_comm]
  have hcast_eq : (((s : ℂ)⁻¹) • M.map (Int.cast : ℤ → ℂ)) * g2B j * (((s : ℂ)⁻¹) • M.map (Int.cast : ℤ → ℂ)).transpose =
      g2FromCoord (fun k=>(t : ℂ)⁻¹ * (A k j : ℂ)):=by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        mat_map_transpose, g2B, mat_map_mul, mat_map_mul]
    ext r c
    have hrc:=congr_arg (Int.cast : ℤ → ℂ) (hMconj r c)
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, g2FromCoord, Matrix.sum_apply, g2B,
      Int.cast_mul, Int.cast_sum] at hrc ⊢
    have hsc : (s : ℂ) ≠ 0:=by exact_mod_cast hs
    have htc : (t : ℂ) ≠ 0:=by exact_mod_cast ht
    rw [hrc];simp only [mul_assoc,← Finset.mul_sum]
    field_simp [hsc,htc]
    linear_combination (∑ k : Fin 14, (A k j : ℂ) * (g2B_int k r c : ℂ)) * hscale
  dsimp only [Matrix.of_apply]
  rw [hcast_eq]
  simpa [Matrix.smul_apply,Matrix.map_apply] using congr_fun (g2Coord_g2FromCoord (fun k=>(t : ℂ)⁻¹ * (A k j : ℂ))) i
private lemma g2AdMatrix_A_diag : g2AdMatrix (phiPSUMat A_diag_SU) = Ad_diag_int.map (Int.cast : ℤ → ℂ):=by
  rw [phiPSU_A_diag]
  have:=g2AdMatrix_eq_of_int (M:=M_diag_int) (A:=Ad_diag_int) (s:=1) (t:=1) (d:=1)
    (by norm_num) (by norm_num) (mat_mul_eq_of_list _ _ _ (by decide)) (by decide) (by norm_num)
  simpa using this
private lemma g2AdMatrix_A_cyc : g2AdMatrix (phiPSUMat A_cyc_SU) = Ad_cyc_int.map (Int.cast : ℤ → ℂ):=by
  rw [phiPSU_A_cyc]
  have:=g2AdMatrix_eq_of_int (M:=M_cyc_int) (A:=Ad_cyc_int) (s:=1) (t:=1) (d:=1)
    (by norm_num) (by norm_num) (mat_mul_eq_of_list _ _ _ (by decide)) (by decide) (by norm_num)
  simpa using this
private lemma g2AdMatrix_A_ref : g2AdMatrix (phiPSUMat A_ref_SU) = ((4 : ℂ)⁻¹) • (Ad_ref4_int.map (Int.cast : ℤ → ℂ)):=by
  rw [phiPSU_A_ref]
  exact g2AdMatrix_eq_of_int (M:=M_ref2_int) (A:=Ad_ref4_int) (s:=2) (t:=4) (d:=1)
    (by norm_num) (by norm_num) (mat_mul_eq_of_list _ _ _ (by decide)) (by decide) (by norm_num)
private lemma hdL_0 (M : Matrix (Fin 14) (Fin 14) ℂ) (j : Fin 14) : (Ad_diag_int.map (Int.cast : ℤ → ℂ) * M) 0 j = M 0 j + (-M 12 j):=by
  have hz : ∀ k : Fin 14, k ≠ 0 → k ≠ 12 → Ad_diag_int 0 k = 0:=by decide
  rw [Matrix.mul_apply,← Finset.sum_subset (s₁:={0,12}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair (by decide : (0 : Fin 14) ≠ 12)];simp only [Matrix.map_apply,show Ad_diag_int 0 0 = 1 from rfl,show Ad_diag_int 0 12 = -1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk;simp only [Matrix.map_apply,hz k hk.1 hk.2,Int.cast_zero,zero_mul]
private lemma hdL_1 (M : Matrix (Fin 14) (Fin 14) ℂ) (j : Fin 14) : (Ad_diag_int.map (Int.cast : ℤ → ℂ) * M) 1 j = M 1 j + (-M 13 j):=by
  have hz : ∀ k : Fin 14, k ≠ 1 → k ≠ 13 → Ad_diag_int 1 k = 0:=by decide
  rw [Matrix.mul_apply,← Finset.sum_subset (s₁:={1,13}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair (by decide : (1 : Fin 14) ≠ 13)];simp only [Matrix.map_apply,show Ad_diag_int 1 1 = 1 from rfl,show Ad_diag_int 1 13 = -1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk;simp only [Matrix.map_apply,hz k hk.1 hk.2,Int.cast_zero,zero_mul]
private lemma hdL_2 (M : Matrix (Fin 14) (Fin 14) ℂ) (j : Fin 14) : (Ad_diag_int.map (Int.cast : ℤ → ℂ) * M) 2 j = M 3 j + M 11 j:=by
  have hz : ∀ k : Fin 14, k ≠ 3 → k ≠ 11 → Ad_diag_int 2 k = 0:=by decide
  rw [Matrix.mul_apply,← Finset.sum_subset (s₁:={3,11}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair (by decide : (3 : Fin 14) ≠ 11)];simp only [Matrix.map_apply,show Ad_diag_int 2 3 = 1 from rfl,show Ad_diag_int 2 11 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk;simp only [Matrix.map_apply,hz k hk.1 hk.2,Int.cast_zero,zero_mul]
private lemma hdL_3 (M : Matrix (Fin 14) (Fin 14) ℂ) (j : Fin 14) : (Ad_diag_int.map (Int.cast : ℤ → ℂ) * M) 3 j = (-M 2 j) + (-M 10 j):=by
  have hz : ∀ k : Fin 14, k ≠ 2 → k ≠ 10 → Ad_diag_int 3 k = 0:=by decide
  rw [Matrix.mul_apply,← Finset.sum_subset (s₁:={2,10}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair (by decide : (2 : Fin 14) ≠ 10)];simp only [Matrix.map_apply,show Ad_diag_int 3 2 = -1 from rfl,show Ad_diag_int 3 10 = -1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk;simp only [Matrix.map_apply,hz k hk.1 hk.2,Int.cast_zero,zero_mul]
private lemma hdL_4 (M : Matrix (Fin 14) (Fin 14) ℂ) (j : Fin 14) : (Ad_diag_int.map (Int.cast : ℤ → ℂ) * M) 4 j = M 4 j:=by
  have hz : ∀ k : Fin 14, k ≠ 4 → Ad_diag_int 4 k = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (4 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_diag_int 4 4 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,zero_mul]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hdL_5 (M : Matrix (Fin 14) (Fin 14) ℂ) (j : Fin 14) : (Ad_diag_int.map (Int.cast : ℤ → ℂ) * M) 5 j = M 6 j + (-M 9 j):=by
  have hz : ∀ k : Fin 14, k ≠ 6 → k ≠ 9 → Ad_diag_int 5 k = 0:=by decide
  rw [Matrix.mul_apply,← Finset.sum_subset (s₁:={6,9}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair (by decide : (6 : Fin 14) ≠ 9)];simp only [Matrix.map_apply,show Ad_diag_int 5 6 = 1 from rfl,show Ad_diag_int 5 9 = -1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk;simp only [Matrix.map_apply,hz k hk.1 hk.2,Int.cast_zero,zero_mul]
private lemma hdL_6 (M : Matrix (Fin 14) (Fin 14) ℂ) (j : Fin 14) : (Ad_diag_int.map (Int.cast : ℤ → ℂ) * M) 6 j = (-M 5 j) + M 8 j:=by
  have hz : ∀ k : Fin 14, k ≠ 5 → k ≠ 8 → Ad_diag_int 6 k = 0:=by decide
  rw [Matrix.mul_apply,← Finset.sum_subset (s₁:={5,8}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair (by decide : (5 : Fin 14) ≠ 8)];simp only [Matrix.map_apply,show Ad_diag_int 6 5 = -1 from rfl,show Ad_diag_int 6 8 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk;simp only [Matrix.map_apply,hz k hk.1 hk.2,Int.cast_zero,zero_mul]
private lemma hdL_7 (M : Matrix (Fin 14) (Fin 14) ℂ) (j : Fin 14) : (Ad_diag_int.map (Int.cast : ℤ → ℂ) * M) 7 j = M 7 j:=by
  have hz : ∀ k : Fin 14, k ≠ 7 → Ad_diag_int 7 k = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (7 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_diag_int 7 7 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,zero_mul]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hdL_8 (M : Matrix (Fin 14) (Fin 14) ℂ) (j : Fin 14) : (Ad_diag_int.map (Int.cast : ℤ → ℂ) * M) 8 j = (-M 9 j):=by
  have hz : ∀ k : Fin 14, k ≠ 9 → Ad_diag_int 8 k = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (9 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_diag_int 8 9 = -1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,zero_mul]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hdL_9 (M : Matrix (Fin 14) (Fin 14) ℂ) (j : Fin 14) : (Ad_diag_int.map (Int.cast : ℤ → ℂ) * M) 9 j = M 8 j:=by
  have hz : ∀ k : Fin 14, k ≠ 8 → Ad_diag_int 9 k = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (8 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_diag_int 9 8 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,zero_mul]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hdL_10 (M : Matrix (Fin 14) (Fin 14) ℂ) (j : Fin 14) : (Ad_diag_int.map (Int.cast : ℤ → ℂ) * M) 10 j = (-M 11 j):=by
  have hz : ∀ k : Fin 14, k ≠ 11 → Ad_diag_int 10 k = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (11 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_diag_int 10 11 = -1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,zero_mul]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hdL_11 (M : Matrix (Fin 14) (Fin 14) ℂ) (j : Fin 14) : (Ad_diag_int.map (Int.cast : ℤ → ℂ) * M) 11 j = M 10 j:=by
  have hz : ∀ k : Fin 14, k ≠ 10 → Ad_diag_int 11 k = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (10 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_diag_int 11 10 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,zero_mul]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hdL_12 (M : Matrix (Fin 14) (Fin 14) ℂ) (j : Fin 14) : (Ad_diag_int.map (Int.cast : ℤ → ℂ) * M) 12 j = (-M 12 j):=by
  have hz : ∀ k : Fin 14, k ≠ 12 → Ad_diag_int 12 k = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (12 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_diag_int 12 12 = -1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,zero_mul]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hdL_13 (M : Matrix (Fin 14) (Fin 14) ℂ) (j : Fin 14) : (Ad_diag_int.map (Int.cast : ℤ → ℂ) * M) 13 j = (-M 13 j):=by
  have hz : ∀ k : Fin 14, k ≠ 13 → Ad_diag_int 13 k = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (13 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_diag_int 13 13 = -1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,zero_mul]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hdR_0 (M : Matrix (Fin 14) (Fin 14) ℂ) (i : Fin 14) : (M * Ad_diag_int.map (Int.cast : ℤ → ℂ)) i 0 = M i 0:=by
  have hz : ∀ k : Fin 14, k ≠ 0 → Ad_diag_int k 0 = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (0 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_diag_int 0 0 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,mul_zero]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hdR_1 (M : Matrix (Fin 14) (Fin 14) ℂ) (i : Fin 14) : (M * Ad_diag_int.map (Int.cast : ℤ → ℂ)) i 1 = M i 1:=by
  have hz : ∀ k : Fin 14, k ≠ 1 → Ad_diag_int k 1 = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (1 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_diag_int 1 1 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,mul_zero]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hdR_2 (M : Matrix (Fin 14) (Fin 14) ℂ) (i : Fin 14) : (M * Ad_diag_int.map (Int.cast : ℤ → ℂ)) i 2 = (-M i 3):=by
  have hz : ∀ k : Fin 14, k ≠ 3 → Ad_diag_int k 2 = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (3 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_diag_int 3 2 = -1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,mul_zero]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hdR_3 (M : Matrix (Fin 14) (Fin 14) ℂ) (i : Fin 14) : (M * Ad_diag_int.map (Int.cast : ℤ → ℂ)) i 3 = M i 2:=by
  have hz : ∀ k : Fin 14, k ≠ 2 → Ad_diag_int k 3 = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (2 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_diag_int 2 3 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,mul_zero]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hdR_4 (M : Matrix (Fin 14) (Fin 14) ℂ) (i : Fin 14) : (M * Ad_diag_int.map (Int.cast : ℤ → ℂ)) i 4 = M i 4:=by
  have hz : ∀ k : Fin 14, k ≠ 4 → Ad_diag_int k 4 = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (4 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_diag_int 4 4 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,mul_zero]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hdR_5 (M : Matrix (Fin 14) (Fin 14) ℂ) (i : Fin 14) : (M * Ad_diag_int.map (Int.cast : ℤ → ℂ)) i 5 = (-M i 6):=by
  have hz : ∀ k : Fin 14, k ≠ 6 → Ad_diag_int k 5 = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (6 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_diag_int 6 5 = -1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,mul_zero]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hdR_6 (M : Matrix (Fin 14) (Fin 14) ℂ) (i : Fin 14) : (M * Ad_diag_int.map (Int.cast : ℤ → ℂ)) i 6 = M i 5:=by
  have hz : ∀ k : Fin 14, k ≠ 5 → Ad_diag_int k 6 = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (5 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_diag_int 5 6 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,mul_zero]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hdR_7 (M : Matrix (Fin 14) (Fin 14) ℂ) (i : Fin 14) : (M * Ad_diag_int.map (Int.cast : ℤ → ℂ)) i 7 = M i 7:=by
  have hz : ∀ k : Fin 14, k ≠ 7 → Ad_diag_int k 7 = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (7 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_diag_int 7 7 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,mul_zero]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hdR_8 (M : Matrix (Fin 14) (Fin 14) ℂ) (i : Fin 14) : (M * Ad_diag_int.map (Int.cast : ℤ → ℂ)) i 8 = M i 6 + M i 9:=by
  have hz : ∀ k : Fin 14, k ≠ 6 → k ≠ 9 → Ad_diag_int k 8 = 0:=by decide
  rw [Matrix.mul_apply,← Finset.sum_subset (s₁:={6,9}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair (by decide : (6 : Fin 14) ≠ 9)];simp only [Matrix.map_apply,show Ad_diag_int 6 8 = 1 from rfl,show Ad_diag_int 9 8 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk;simp only [Matrix.map_apply,hz k hk.1 hk.2,Int.cast_zero,mul_zero]
private lemma hdR_9 (M : Matrix (Fin 14) (Fin 14) ℂ) (i : Fin 14) : (M * Ad_diag_int.map (Int.cast : ℤ → ℂ)) i 9 = (-M i 5) + (-M i 8):=by
  have hz : ∀ k : Fin 14, k ≠ 5 → k ≠ 8 → Ad_diag_int k 9 = 0:=by decide
  rw [Matrix.mul_apply,← Finset.sum_subset (s₁:={5,8}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair (by decide : (5 : Fin 14) ≠ 8)];simp only [Matrix.map_apply,show Ad_diag_int 5 9 = -1 from rfl,show Ad_diag_int 8 9 = -1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk;simp only [Matrix.map_apply,hz k hk.1 hk.2,Int.cast_zero,mul_zero]
private lemma hdR_10 (M : Matrix (Fin 14) (Fin 14) ℂ) (i : Fin 14) : (M * Ad_diag_int.map (Int.cast : ℤ → ℂ)) i 10 = (-M i 3) + M i 11:=by
  have hz : ∀ k : Fin 14, k ≠ 3 → k ≠ 11 → Ad_diag_int k 10 = 0:=by decide
  rw [Matrix.mul_apply,← Finset.sum_subset (s₁:={3,11}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair (by decide : (3 : Fin 14) ≠ 11)];simp only [Matrix.map_apply,show Ad_diag_int 3 10 = -1 from rfl,show Ad_diag_int 11 10 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk;simp only [Matrix.map_apply,hz k hk.1 hk.2,Int.cast_zero,mul_zero]
private lemma hdR_11 (M : Matrix (Fin 14) (Fin 14) ℂ) (i : Fin 14) : (M * Ad_diag_int.map (Int.cast : ℤ → ℂ)) i 11 = M i 2 + (-M i 10):=by
  have hz : ∀ k : Fin 14, k ≠ 2 → k ≠ 10 → Ad_diag_int k 11 = 0:=by decide
  rw [Matrix.mul_apply,← Finset.sum_subset (s₁:={2,10}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair (by decide : (2 : Fin 14) ≠ 10)];simp only [Matrix.map_apply,show Ad_diag_int 2 11 = 1 from rfl,show Ad_diag_int 10 11 = -1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk;simp only [Matrix.map_apply,hz k hk.1 hk.2,Int.cast_zero,mul_zero]
private lemma hdR_12 (M : Matrix (Fin 14) (Fin 14) ℂ) (i : Fin 14) : (M * Ad_diag_int.map (Int.cast : ℤ → ℂ)) i 12 = (-M i 0) + (-M i 12):=by
  have hz : ∀ k : Fin 14, k ≠ 0 → k ≠ 12 → Ad_diag_int k 12 = 0:=by decide
  rw [Matrix.mul_apply,← Finset.sum_subset (s₁:={0,12}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair (by decide : (0 : Fin 14) ≠ 12)];simp only [Matrix.map_apply,show Ad_diag_int 0 12 = -1 from rfl,show Ad_diag_int 12 12 = -1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk;simp only [Matrix.map_apply,hz k hk.1 hk.2,Int.cast_zero,mul_zero]
private lemma hdR_13 (M : Matrix (Fin 14) (Fin 14) ℂ) (i : Fin 14) : (M * Ad_diag_int.map (Int.cast : ℤ → ℂ)) i 13 = (-M i 1) + (-M i 13):=by
  have hz : ∀ k : Fin 14, k ≠ 1 → k ≠ 13 → Ad_diag_int k 13 = 0:=by decide
  rw [Matrix.mul_apply,← Finset.sum_subset (s₁:={1,13}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair (by decide : (1 : Fin 14) ≠ 13)];simp only [Matrix.map_apply,show Ad_diag_int 1 13 = -1 from rfl,show Ad_diag_int 13 13 = -1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk;simp only [Matrix.map_apply,hz k hk.1 hk.2,Int.cast_zero,mul_zero]
private lemma hcL_0 (M : Matrix (Fin 14) (Fin 14) ℂ) (j : Fin 14) : (Ad_cyc_int.map (Int.cast : ℤ → ℂ) * M) 0 j = M 6 j:=by
  have hz : ∀ k : Fin 14, k ≠ 6 → Ad_cyc_int 0 k = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (6 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_cyc_int 0 6 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,zero_mul]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hcL_1 (M : Matrix (Fin 14) (Fin 14) ℂ) (j : Fin 14) : (Ad_cyc_int.map (Int.cast : ℤ → ℂ) * M) 1 j = M 5 j:=by
  have hz : ∀ k : Fin 14, k ≠ 5 → Ad_cyc_int 1 k = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (5 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_cyc_int 1 5 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,zero_mul]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hcL_2 (M : Matrix (Fin 14) (Fin 14) ℂ) (j : Fin 14) : (Ad_cyc_int.map (Int.cast : ℤ → ℂ) * M) 2 j = (-M 1 j):=by
  have hz : ∀ k : Fin 14, k ≠ 1 → Ad_cyc_int 2 k = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (1 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_cyc_int 2 1 = -1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,zero_mul]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hcL_3 (M : Matrix (Fin 14) (Fin 14) ℂ) (j : Fin 14) : (Ad_cyc_int.map (Int.cast : ℤ → ℂ) * M) 3 j = M 0 j + (-M 12 j):=by
  have hz : ∀ k : Fin 14, k ≠ 0 → k ≠ 12 → Ad_cyc_int 3 k = 0:=by decide
  rw [Matrix.mul_apply,← Finset.sum_subset (s₁:={0,12}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair (by decide : (0 : Fin 14) ≠ 12)];simp only [Matrix.map_apply,show Ad_cyc_int 3 0 = 1 from rfl,show Ad_cyc_int 3 12 = -1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk;simp only [Matrix.map_apply,hz k hk.1 hk.2,Int.cast_zero,zero_mul]
private lemma hcL_4 (M : Matrix (Fin 14) (Fin 14) ℂ) (j : Fin 14) : (Ad_cyc_int.map (Int.cast : ℤ → ℂ) * M) 4 j = (-M 7 j):=by
  have hz : ∀ k : Fin 14, k ≠ 7 → Ad_cyc_int 4 k = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (7 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_cyc_int 4 7 = -1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,zero_mul]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hcL_5 (M : Matrix (Fin 14) (Fin 14) ℂ) (j : Fin 14) : (Ad_cyc_int.map (Int.cast : ℤ → ℂ) * M) 5 j = (-M 2 j):=by
  have hz : ∀ k : Fin 14, k ≠ 2 → Ad_cyc_int 5 k = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (2 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_cyc_int 5 2 = -1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,zero_mul]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hcL_6 (M : Matrix (Fin 14) (Fin 14) ℂ) (j : Fin 14) : (Ad_cyc_int.map (Int.cast : ℤ → ℂ) * M) 6 j = M 3 j + M 11 j:=by
  have hz : ∀ k : Fin 14, k ≠ 3 → k ≠ 11 → Ad_cyc_int 6 k = 0:=by decide
  rw [Matrix.mul_apply,← Finset.sum_subset (s₁:={3,11}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair (by decide : (3 : Fin 14) ≠ 11)];simp only [Matrix.map_apply,show Ad_cyc_int 6 3 = 1 from rfl,show Ad_cyc_int 6 11 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk;simp only [Matrix.map_apply,hz k hk.1 hk.2,Int.cast_zero,zero_mul]
private lemma hcL_7 (M : Matrix (Fin 14) (Fin 14) ℂ) (j : Fin 14) : (Ad_cyc_int.map (Int.cast : ℤ → ℂ) * M) 7 j = M 4 j + (-M 7 j):=by
  have hz : ∀ k : Fin 14, k ≠ 4 → k ≠ 7 → Ad_cyc_int 7 k = 0:=by decide
  rw [Matrix.mul_apply,← Finset.sum_subset (s₁:={4,7}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair (by decide : (4 : Fin 14) ≠ 7)];simp only [Matrix.map_apply,show Ad_cyc_int 7 4 = 1 from rfl,show Ad_cyc_int 7 7 = -1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk;simp only [Matrix.map_apply,hz k hk.1 hk.2,Int.cast_zero,zero_mul]
private lemma hcL_8 (M : Matrix (Fin 14) (Fin 14) ℂ) (j : Fin 14) : (Ad_cyc_int.map (Int.cast : ℤ → ℂ) * M) 8 j = M 10 j:=by
  have hz : ∀ k : Fin 14, k ≠ 10 → Ad_cyc_int 8 k = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (10 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_cyc_int 8 10 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,zero_mul]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hcL_9 (M : Matrix (Fin 14) (Fin 14) ℂ) (j : Fin 14) : (Ad_cyc_int.map (Int.cast : ℤ → ℂ) * M) 9 j = M 11 j:=by
  have hz : ∀ k : Fin 14, k ≠ 11 → Ad_cyc_int 9 k = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (11 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_cyc_int 9 11 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,zero_mul]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hcL_10 (M : Matrix (Fin 14) (Fin 14) ℂ) (j : Fin 14) : (Ad_cyc_int.map (Int.cast : ℤ → ℂ) * M) 10 j = M 13 j:=by
  have hz : ∀ k : Fin 14, k ≠ 13 → Ad_cyc_int 10 k = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (13 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_cyc_int 10 13 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,zero_mul]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hcL_11 (M : Matrix (Fin 14) (Fin 14) ℂ) (j : Fin 14) : (Ad_cyc_int.map (Int.cast : ℤ → ℂ) * M) 11 j = M 12 j:=by
  have hz : ∀ k : Fin 14, k ≠ 12 → Ad_cyc_int 11 k = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (12 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_cyc_int 11 12 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,zero_mul]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hcL_12 (M : Matrix (Fin 14) (Fin 14) ℂ) (j : Fin 14) : (Ad_cyc_int.map (Int.cast : ℤ → ℂ) * M) 12 j = M 9 j:=by
  have hz : ∀ k : Fin 14, k ≠ 9 → Ad_cyc_int 12 k = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (9 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_cyc_int 12 9 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,zero_mul]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hcL_13 (M : Matrix (Fin 14) (Fin 14) ℂ) (j : Fin 14) : (Ad_cyc_int.map (Int.cast : ℤ → ℂ) * M) 13 j = M 8 j:=by
  have hz : ∀ k : Fin 14, k ≠ 8 → Ad_cyc_int 13 k = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (8 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_cyc_int 13 8 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,zero_mul]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hcR_0 (M : Matrix (Fin 14) (Fin 14) ℂ) (i : Fin 14) : (M * Ad_cyc_int.map (Int.cast : ℤ → ℂ)) i 0 = M i 3:=by
  have hz : ∀ k : Fin 14, k ≠ 3 → Ad_cyc_int k 0 = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (3 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_cyc_int 3 0 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,mul_zero]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hcR_1 (M : Matrix (Fin 14) (Fin 14) ℂ) (i : Fin 14) : (M * Ad_cyc_int.map (Int.cast : ℤ → ℂ)) i 1 = (-M i 2):=by
  have hz : ∀ k : Fin 14, k ≠ 2 → Ad_cyc_int k 1 = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (2 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_cyc_int 2 1 = -1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,mul_zero]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hcR_2 (M : Matrix (Fin 14) (Fin 14) ℂ) (i : Fin 14) : (M * Ad_cyc_int.map (Int.cast : ℤ → ℂ)) i 2 = (-M i 5):=by
  have hz : ∀ k : Fin 14, k ≠ 5 → Ad_cyc_int k 2 = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (5 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_cyc_int 5 2 = -1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,mul_zero]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hcR_3 (M : Matrix (Fin 14) (Fin 14) ℂ) (i : Fin 14) : (M * Ad_cyc_int.map (Int.cast : ℤ → ℂ)) i 3 = M i 6:=by
  have hz : ∀ k : Fin 14, k ≠ 6 → Ad_cyc_int k 3 = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (6 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_cyc_int 6 3 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,mul_zero]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hcR_4 (M : Matrix (Fin 14) (Fin 14) ℂ) (i : Fin 14) : (M * Ad_cyc_int.map (Int.cast : ℤ → ℂ)) i 4 = M i 7:=by
  have hz : ∀ k : Fin 14, k ≠ 7 → Ad_cyc_int k 4 = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (7 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_cyc_int 7 4 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,mul_zero]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hcR_5 (M : Matrix (Fin 14) (Fin 14) ℂ) (i : Fin 14) : (M * Ad_cyc_int.map (Int.cast : ℤ → ℂ)) i 5 = M i 1:=by
  have hz : ∀ k : Fin 14, k ≠ 1 → Ad_cyc_int k 5 = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (1 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_cyc_int 1 5 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,mul_zero]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hcR_6 (M : Matrix (Fin 14) (Fin 14) ℂ) (i : Fin 14) : (M * Ad_cyc_int.map (Int.cast : ℤ → ℂ)) i 6 = M i 0:=by
  have hz : ∀ k : Fin 14, k ≠ 0 → Ad_cyc_int k 6 = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (0 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_cyc_int 0 6 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,mul_zero]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hcR_7 (M : Matrix (Fin 14) (Fin 14) ℂ) (i : Fin 14) : (M * Ad_cyc_int.map (Int.cast : ℤ → ℂ)) i 7 = (-M i 4) + (-M i 7):=by
  have hz : ∀ k : Fin 14, k ≠ 4 → k ≠ 7 → Ad_cyc_int k 7 = 0:=by decide
  rw [Matrix.mul_apply,← Finset.sum_subset (s₁:={4,7}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair (by decide : (4 : Fin 14) ≠ 7)];simp only [Matrix.map_apply,show Ad_cyc_int 4 7 = -1 from rfl,show Ad_cyc_int 7 7 = -1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk;simp only [Matrix.map_apply,hz k hk.1 hk.2,Int.cast_zero,mul_zero]
private lemma hcR_8 (M : Matrix (Fin 14) (Fin 14) ℂ) (i : Fin 14) : (M * Ad_cyc_int.map (Int.cast : ℤ → ℂ)) i 8 = M i 13:=by
  have hz : ∀ k : Fin 14, k ≠ 13 → Ad_cyc_int k 8 = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (13 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_cyc_int 13 8 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,mul_zero]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hcR_9 (M : Matrix (Fin 14) (Fin 14) ℂ) (i : Fin 14) : (M * Ad_cyc_int.map (Int.cast : ℤ → ℂ)) i 9 = M i 12:=by
  have hz : ∀ k : Fin 14, k ≠ 12 → Ad_cyc_int k 9 = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (12 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_cyc_int 12 9 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,mul_zero]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hcR_10 (M : Matrix (Fin 14) (Fin 14) ℂ) (i : Fin 14) : (M * Ad_cyc_int.map (Int.cast : ℤ → ℂ)) i 10 = M i 8:=by
  have hz : ∀ k : Fin 14, k ≠ 8 → Ad_cyc_int k 10 = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (8 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_cyc_int 8 10 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,mul_zero]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma hcR_11 (M : Matrix (Fin 14) (Fin 14) ℂ) (i : Fin 14) : (M * Ad_cyc_int.map (Int.cast : ℤ → ℂ)) i 11 = M i 6 + M i 9:=by
  have hz : ∀ k : Fin 14, k ≠ 6 → k ≠ 9 → Ad_cyc_int k 11 = 0:=by decide
  rw [Matrix.mul_apply,← Finset.sum_subset (s₁:={6,9}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair (by decide : (6 : Fin 14) ≠ 9)];simp only [Matrix.map_apply,show Ad_cyc_int 6 11 = 1 from rfl,show Ad_cyc_int 9 11 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk;simp only [Matrix.map_apply,hz k hk.1 hk.2,Int.cast_zero,mul_zero]
private lemma hcR_12 (M : Matrix (Fin 14) (Fin 14) ℂ) (i : Fin 14) : (M * Ad_cyc_int.map (Int.cast : ℤ → ℂ)) i 12 = (-M i 3) + M i 11:=by
  have hz : ∀ k : Fin 14, k ≠ 3 → k ≠ 11 → Ad_cyc_int k 12 = 0:=by decide
  rw [Matrix.mul_apply,← Finset.sum_subset (s₁:={3,11}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair (by decide : (3 : Fin 14) ≠ 11)];simp only [Matrix.map_apply,show Ad_cyc_int 3 12 = -1 from rfl,show Ad_cyc_int 11 12 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk;simp only [Matrix.map_apply,hz k hk.1 hk.2,Int.cast_zero,mul_zero]
private lemma hcR_13 (M : Matrix (Fin 14) (Fin 14) ℂ) (i : Fin 14) : (M * Ad_cyc_int.map (Int.cast : ℤ → ℂ)) i 13 = M i 10:=by
  have hz : ∀ k : Fin 14, k ≠ 10 → Ad_cyc_int k 13 = 0:=by decide
  rw [Matrix.mul_apply,Finset.sum_eq_single (10 : Fin 14)]
  · simp only [Matrix.map_apply,show Ad_cyc_int 10 13 = 1 from rfl];push_cast;ring
  · intro k _ hk;simp only [Matrix.map_apply,hz k hk,Int.cast_zero,mul_zero]
  · intro h;exact absurd (Finset.mem_univ _) h
private lemma comm_Ad_diag_cyc_zero (Q : Matrix (Fin 14) (Fin 14) ℂ)
    (hQd : ∀ i j : Fin 14, (Ad_diag_int.map (Int.cast : ℤ → ℂ) * Q) i j = (Q * Ad_diag_int.map (Int.cast : ℤ → ℂ)) i j)
    (hQc : ∀ i j : Fin 14, (Ad_cyc_int.map (Int.cast : ℤ → ℂ) * Q) i j = (Q * Ad_cyc_int.map (Int.cast : ℤ → ℂ)) i j)
    (hQ_free : Q 6 8 = 0 ∧ Q 6 9 = 0 ∧ Q 7 4 = 0 ∧ Q 7 7 = 0 ∧ Q 13 12 = 0 ∧ Q 13 13 = 0) : Q = 0:=by
  have q_6_8 : Q 6 8 = 0:=hQ_free.1
  have q_6_9 : Q 6 9 = 0:=hQ_free.2.1
  have q_7_4 : Q 7 4 = 0:=hQ_free.2.2.1
  have q_7_7 : Q 7 7 = 0:=hQ_free.2.2.2.1
  have q_13_12 : Q 13 12 = 0:=hQ_free.2.2.2.2.1
  have q_13_13 : Q 13 13 = 0:=hQ_free.2.2.2.2.2
  have q_12_0 : Q 12 0 = 0:=by have e0:=hQd 0 0;rw [hdL_0 Q 0,hdR_0 Q 0] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_12_1 : Q 12 1 = 0:=by have e0:=hQd 0 1;rw [hdL_0 Q 1,hdR_1 Q 0] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_12_4 : Q 12 4 = 0:=by have e0:=hQd 0 4;rw [hdL_0 Q 4,hdR_4 Q 0] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_12_7 : Q 12 7 = 0:=by have e0:=hQd 0 7;rw [hdL_0 Q 7,hdR_7 Q 0] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_0_13 : Q 0 13 = 0:=by have e0:=hQc 0 8;rw [hcL_0 Q 8,hcR_8 Q 0,q_6_8] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_0_12 : Q 0 12 = 0:=by have e0:=hQc 0 9;rw [hcL_0 Q 9,hcR_9 Q 0,q_6_9] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_13_0 : Q 13 0 = 0:=by have e0:=hQd 1 0;rw [hdL_1 Q 0,hdR_0 Q 1] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_13_1 : Q 13 1 = 0:=by have e0:=hQd 1 1;rw [hdL_1 Q 1,hdR_1 Q 1] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_13_4 : Q 13 4 = 0:=by have e0:=hQd 1 4;rw [hdL_1 Q 4,hdR_4 Q 1] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_13_7 : Q 13 7 = 0:=by have e0:=hQd 1 7;rw [hdL_1 Q 7,hdR_7 Q 1] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_4_7 : Q 4 7 = 0:=by have e0:=hQc 4 4;rw [hcL_4 Q 4,hcR_4 Q 4,q_7_4] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_4_4 : Q 4 4 = 0:=by have e0:=hQc 4 7;rw [hcL_4 Q 7,hcR_7 Q 4,q_7_7,q_4_7] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_10_3 : Q 10 3 = 0:=by have e0:=hQc 10 0;rw [hcL_10 Q 0,hcR_0 Q 10,q_13_0] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_10_2 : Q 10 2 = 0:=by have e0:=hQc 10 1;rw [hcL_10 Q 1,hcR_1 Q 10,q_13_1] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_11_2 : Q 11 2 = 0:=by have e0:=hQd 10 2;rw [hdL_10 Q 2,hdR_2 Q 10,q_10_3] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_11_3 : Q 11 3 = 0:=by have e0:=hQd 10 3;rw [hdL_10 Q 3,hdR_3 Q 10,q_10_2] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_10_7 : Q 10 7 = 0:=by have e0:=hQc 10 4;rw [hcL_10 Q 4,hcR_4 Q 10,q_13_4] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_11_7 : Q 11 7 = 0:=by have e0:=hQd 10 7;rw [hdL_10 Q 7,hdR_7 Q 10,q_10_7] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_10_4 : Q 10 4 = 0:=by have e0:=hQc 10 7;rw [hcL_10 Q 7,hcR_7 Q 10,q_10_7,q_13_7] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_10_11 : Q 10 11 = 0:=by have e0:=hQc 10 12;rw [hcL_10 Q 12,hcR_12 Q 10,q_10_3,q_13_12] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_10_10 : Q 10 10 = 0:=by have e0:=hQc 10 13;rw [hcL_10 Q 13,hcR_13 Q 10,q_13_13] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_11_4 : Q 11 4 = 0:=by have e0:=hQd 11 4;rw [hdL_11 Q 4,hdR_4 Q 11,q_10_4] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_11_11 : Q 11 11 = 0:=by have e0:=hQd 11 10;rw [hdL_11 Q 10,hdR_10 Q 11,q_11_3,q_10_10] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_11_10 : Q 11 10 = 0:=by have e0:=hQd 11 11;rw [hdL_11 Q 11,hdR_11 Q 11,q_11_2,q_10_11] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_12_12 : Q 12 12 = 0:=by have e0:=hQc 11 12;rw [hcL_11 Q 12,hcR_12 Q 11,q_11_3,q_11_11] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_12_13 : Q 12 13 = 0:=by have e0:=hQc 11 13;rw [hcL_11 Q 13,hcR_13 Q 11,q_11_10] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_9_4 : Q 9 4 = 0:=by have e0:=hQc 12 4;rw [hcL_12 Q 4,hcR_4 Q 12,q_12_7] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_9_5 : Q 9 5 = 0:=by have e0:=hQc 12 5;rw [hcL_12 Q 5,hcR_5 Q 12,q_12_1] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_9_6 : Q 9 6 = 0:=by have e0:=hQc 12 6;rw [hcL_12 Q 6,hcR_6 Q 12,q_12_0] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_9_7 : Q 9 7 = 0:=by have e0:=hQc 12 7;rw [hcL_12 Q 7,hcR_7 Q 12,q_12_4,q_12_7] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_9_8 : Q 9 8 = 0:=by have e0:=hQc 12 8;rw [hcL_12 Q 8,hcR_8 Q 12,q_12_13] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_9_9 : Q 9 9 = 0:=by have e0:=hQc 12 9;rw [hcL_12 Q 9,hcR_9 Q 12,q_12_12] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_8_4 : Q 8 4 = 0:=by have e0:=hQc 13 4;rw [hcL_13 Q 4,hcR_4 Q 13,q_13_7] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_8_5 : Q 8 5 = 0:=by have e0:=hQc 13 5;rw [hcL_13 Q 5,hcR_5 Q 13,q_13_1] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_8_6 : Q 8 6 = 0:=by have e0:=hQc 13 6;rw [hcL_13 Q 6,hcR_6 Q 13,q_13_0] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_8_7 : Q 8 7 = 0:=by have e0:=hQc 13 7;rw [hcL_13 Q 7,hcR_7 Q 13,q_13_4,q_13_7] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_8_8 : Q 8 8 = 0:=by have e0:=hQc 13 8;rw [hcL_13 Q 8,hcR_8 Q 13,q_13_13] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_8_9 : Q 8 9 = 0:=by have e0:=hQc 13 9;rw [hcL_13 Q 9,hcR_9 Q 13,q_13_12] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_0_0 : Q 0 0 = 0:=by have e0:=hQd 0 12;rw [hdL_0 Q 12,hdR_12 Q 0,q_0_12,q_12_12] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_0_1 : Q 0 1 = 0:=by have e0:=hQd 0 13;rw [hdL_0 Q 13,hdR_13 Q 0,q_0_13,q_12_13] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_3_3 : Q 3 3 = 0:=by have e0:=hQc 3 0;rw [hcL_3 Q 0,hcR_0 Q 3,q_0_0,q_12_0] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_3_2 : Q 3 2 = 0:=by have e0:=hQc 3 1;rw [hcL_3 Q 1,hcR_1 Q 3,q_0_1,q_12_1] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_2_2 : Q 2 2 = 0:=by have e0:=hQd 3 2;rw [hdL_3 Q 2,hdR_2 Q 3,q_3_3,q_10_2] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_2_3 : Q 2 3 = 0:=by have e0:=hQd 3 3;rw [hdL_3 Q 3,hdR_3 Q 3,q_3_2,q_10_3] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_3_11 : Q 3 11 = 0:=by have e0:=hQc 3 12;rw [hcL_3 Q 12,hcR_12 Q 3,q_0_12,q_3_3,q_12_12] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_3_10 : Q 3 10 = 0:=by have e0:=hQc 3 13;rw [hcL_3 Q 13,hcR_13 Q 3,q_0_13,q_12_13] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_5_5 : Q 5 5 = 0:=by have e0:=hQc 5 2;rw [hcL_5 Q 2,hcR_2 Q 5,q_2_2] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_5_6 : Q 5 6 = 0:=by have e0:=hQc 5 3;rw [hcL_5 Q 3,hcR_3 Q 5,q_2_3] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_6_5 : Q 6 5 = 0:=by have e0:=hQd 5 5;rw [hdL_5 Q 5,hdR_5 Q 5,q_5_6,q_9_5] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_6_6 : Q 6 6 = 0:=by have e0:=hQd 5 6;rw [hdL_5 Q 6,hdR_6 Q 5,q_5_5,q_9_6] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_5_9 : Q 5 9 = 0:=by have e0:=hQd 5 8;rw [hdL_5 Q 8,hdR_8 Q 5,q_6_8,q_5_6,q_9_8] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_5_8 : Q 5 8 = 0:=by have e0:=hQd 5 9;rw [hdL_5 Q 9,hdR_9 Q 5,q_5_5,q_6_9,q_9_9] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_2_10 : Q 2 10 = 0:=by have e0:=hQc 5 10;rw [hcL_5 Q 10,hcR_10 Q 5,q_5_8] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_2_11 : Q 2 11 = 0:=by have e0:=hQc 5 11;rw [hcL_5 Q 11,hcR_11 Q 5,q_5_6,q_5_9] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_1_1 : Q 1 1 = 0:=by have e0:=hQc 1 5;rw [hcL_1 Q 5,hcR_5 Q 1,q_5_5] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_1_0 : Q 1 0 = 0:=by have e0:=hQc 1 6;rw [hcL_1 Q 6,hcR_6 Q 1,q_5_6] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_1_13 : Q 1 13 = 0:=by have e0:=hQc 1 8;rw [hcL_1 Q 8,hcR_8 Q 1,q_5_8] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_1_12 : Q 1 12 = 0:=by have e0:=hQc 1 9;rw [hcL_1 Q 9,hcR_9 Q 1,q_5_9] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_2_4 : Q 2 4 = 0:=by have e0:=hQd 2 4;rw [hdL_2 Q 4,hdR_4 Q 2,q_11_4] at e0;have e1:=hQd 3 4;rw [hdL_3 Q 4,hdR_4 Q 3,q_10_4] at e1;linear_combination ((-1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_3_4 : Q 3 4 = 0:=by have e0:=hQd 2 4;rw [hdL_2 Q 4,hdR_4 Q 2,q_2_4,q_11_4] at e0;have e1:=hQd 3 4;rw [hdL_3 Q 4,hdR_4 Q 3,q_2_4,q_10_4] at e1;linear_combination ((1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_2_7 : Q 2 7 = 0:=by have e0:=hQd 2 7;rw [hdL_2 Q 7,hdR_7 Q 2,q_11_7] at e0;have e1:=hQd 3 7;rw [hdL_3 Q 7,hdR_7 Q 3,q_10_7] at e1;linear_combination ((-1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_3_7 : Q 3 7 = 0:=by have e0:=hQd 2 7;rw [hdL_2 Q 7,hdR_7 Q 2,q_2_7,q_11_7] at e0;have e1:=hQd 3 7;rw [hdL_3 Q 7,hdR_7 Q 3,q_2_7,q_10_7] at e1;linear_combination ((1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_4_2 : Q 4 2 = 0:=by have e0:=hQd 4 2;rw [hdL_4 Q 2,hdR_2 Q 4] at e0;have e1:=hQd 4 3;rw [hdL_4 Q 3,hdR_3 Q 4] at e1;linear_combination ((1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_4_3 : Q 4 3 = 0:=by have e0:=hQd 4 2;rw [hdL_4 Q 2,hdR_2 Q 4,q_4_2] at e0;have e1:=hQd 4 3;rw [hdL_4 Q 3,hdR_3 Q 4,q_4_2] at e1;linear_combination ((1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_4_5 : Q 4 5 = 0:=by have e0:=hQd 4 5;rw [hdL_4 Q 5,hdR_5 Q 4] at e0;have e1:=hQd 4 6;rw [hdL_4 Q 6,hdR_6 Q 4] at e1;linear_combination ((1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_4_6 : Q 4 6 = 0:=by have e0:=hQd 4 5;rw [hdL_4 Q 5,hdR_5 Q 4,q_4_5] at e0;have e1:=hQd 4 6;rw [hdL_4 Q 6,hdR_6 Q 4,q_4_5] at e1;linear_combination ((1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_5_4 : Q 5 4 = 0:=by have e0:=hQd 5 4;rw [hdL_5 Q 4,hdR_4 Q 5,q_9_4] at e0;have e1:=hQd 6 4;rw [hdL_6 Q 4,hdR_4 Q 6,q_8_4] at e1;linear_combination ((-1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_6_4 : Q 6 4 = 0:=by have e0:=hQd 5 4;rw [hdL_5 Q 4,hdR_4 Q 5,q_5_4,q_9_4] at e0;have e1:=hQd 6 4;rw [hdL_6 Q 4,hdR_4 Q 6,q_5_4,q_8_4] at e1;linear_combination ((1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_5_7 : Q 5 7 = 0:=by have e0:=hQd 5 7;rw [hdL_5 Q 7,hdR_7 Q 5,q_9_7] at e0;have e1:=hQd 6 7;rw [hdL_6 Q 7,hdR_7 Q 6,q_8_7] at e1;linear_combination ((-1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_6_7 : Q 6 7 = 0:=by have e0:=hQd 5 7;rw [hdL_5 Q 7,hdR_7 Q 5,q_5_7,q_9_7] at e0;have e1:=hQd 6 7;rw [hdL_6 Q 7,hdR_7 Q 6,q_5_7,q_8_7] at e1;linear_combination ((1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_7_2 : Q 7 2 = 0:=by have e0:=hQd 7 2;rw [hdL_7 Q 2,hdR_2 Q 7] at e0;have e1:=hQd 7 3;rw [hdL_7 Q 3,hdR_3 Q 7] at e1;linear_combination ((1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_7_3 : Q 7 3 = 0:=by have e0:=hQd 7 2;rw [hdL_7 Q 2,hdR_2 Q 7,q_7_2] at e0;have e1:=hQd 7 3;rw [hdL_7 Q 3,hdR_3 Q 7,q_7_2] at e1;linear_combination ((1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_7_5 : Q 7 5 = 0:=by have e0:=hQd 7 5;rw [hdL_7 Q 5,hdR_5 Q 7] at e0;have e1:=hQd 7 6;rw [hdL_7 Q 6,hdR_6 Q 7] at e1;linear_combination ((1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_7_6 : Q 7 6 = 0:=by have e0:=hQd 7 5;rw [hdL_7 Q 5,hdR_5 Q 7,q_7_5] at e0;have e1:=hQd 7 6;rw [hdL_7 Q 6,hdR_6 Q 7,q_7_5] at e1;linear_combination ((1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_8_0 : Q 8 0 = 0:=by have e0:=hQd 8 0;rw [hdL_8 Q 0,hdR_0 Q 8] at e0;have e1:=hQd 9 0;rw [hdL_9 Q 0,hdR_0 Q 9] at e1;linear_combination ((-1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_9_0 : Q 9 0 = 0:=by have e0:=hQd 8 0;rw [hdL_8 Q 0,hdR_0 Q 8,q_8_0] at e0;have e1:=hQd 9 0;rw [hdL_9 Q 0,hdR_0 Q 9,q_8_0] at e1;linear_combination ((-1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_8_1 : Q 8 1 = 0:=by have e0:=hQd 8 1;rw [hdL_8 Q 1,hdR_1 Q 8] at e0;have e1:=hQd 9 1;rw [hdL_9 Q 1,hdR_1 Q 9] at e1;linear_combination ((-1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_9_1 : Q 9 1 = 0:=by have e0:=hQd 8 1;rw [hdL_8 Q 1,hdR_1 Q 8,q_8_1] at e0;have e1:=hQd 9 1;rw [hdL_9 Q 1,hdR_1 Q 9,q_8_1] at e1;linear_combination ((-1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_10_0 : Q 10 0 = 0:=by have e0:=hQd 10 0;rw [hdL_10 Q 0,hdR_0 Q 10] at e0;have e1:=hQd 11 0;rw [hdL_11 Q 0,hdR_0 Q 11] at e1;linear_combination ((-1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_11_0 : Q 11 0 = 0:=by have e0:=hQd 10 0;rw [hdL_10 Q 0,hdR_0 Q 10,q_10_0] at e0;have e1:=hQd 11 0;rw [hdL_11 Q 0,hdR_0 Q 11,q_10_0] at e1;linear_combination ((-1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_10_1 : Q 10 1 = 0:=by have e0:=hQd 10 1;rw [hdL_10 Q 1,hdR_1 Q 10] at e0;have e1:=hQd 11 1;rw [hdL_11 Q 1,hdR_1 Q 11] at e1;linear_combination ((-1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_11_1 : Q 11 1 = 0:=by have e0:=hQd 10 1;rw [hdL_10 Q 1,hdR_1 Q 10,q_10_1] at e0;have e1:=hQd 11 1;rw [hdL_11 Q 1,hdR_1 Q 11,q_10_1] at e1;linear_combination ((-1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_12_2 : Q 12 2 = 0:=by have e0:=hQd 12 2;rw [hdL_12 Q 2,hdR_2 Q 12] at e0;have e1:=hQd 12 3;rw [hdL_12 Q 3,hdR_3 Q 12] at e1;linear_combination ((-1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_12_3 : Q 12 3 = 0:=by have e0:=hQd 12 2;rw [hdL_12 Q 2,hdR_2 Q 12,q_12_2] at e0;have e1:=hQd 12 3;rw [hdL_12 Q 3,hdR_3 Q 12,q_12_2] at e1;linear_combination ((1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_12_5 : Q 12 5 = 0:=by have e0:=hQd 12 5;rw [hdL_12 Q 5,hdR_5 Q 12] at e0;have e1:=hQd 12 6;rw [hdL_12 Q 6,hdR_6 Q 12] at e1;linear_combination ((-1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_12_6 : Q 12 6 = 0:=by have e0:=hQd 12 5;rw [hdL_12 Q 5,hdR_5 Q 12,q_12_5] at e0;have e1:=hQd 12 6;rw [hdL_12 Q 6,hdR_6 Q 12,q_12_5] at e1;linear_combination ((1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_13_2 : Q 13 2 = 0:=by have e0:=hQd 13 2;rw [hdL_13 Q 2,hdR_2 Q 13] at e0;have e1:=hQd 13 3;rw [hdL_13 Q 3,hdR_3 Q 13] at e1;linear_combination ((-1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_13_3 : Q 13 3 = 0:=by have e0:=hQd 13 2;rw [hdL_13 Q 2,hdR_2 Q 13,q_13_2] at e0;have e1:=hQd 13 3;rw [hdL_13 Q 3,hdR_3 Q 13,q_13_2] at e1;linear_combination ((1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_13_5 : Q 13 5 = 0:=by have e0:=hQd 13 5;rw [hdL_13 Q 5,hdR_5 Q 13] at e0;have e1:=hQd 13 6;rw [hdL_13 Q 6,hdR_6 Q 13] at e1;linear_combination ((-1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_13_6 : Q 13 6 = 0:=by have e0:=hQd 13 5;rw [hdL_13 Q 5,hdR_5 Q 13,q_13_5] at e0;have e1:=hQd 13 6;rw [hdL_13 Q 6,hdR_6 Q 13,q_13_5] at e1;linear_combination ((1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_0_7 : Q 0 7 = 0:=by have e0:=hQc 0 4;rw [hcL_0 Q 4,hcR_4 Q 0,q_6_4] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_0_4 : Q 0 4 = 0:=by have e0:=hQc 0 7;rw [hcL_0 Q 7,hcR_7 Q 0,q_6_7,q_0_7] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_1_7 : Q 1 7 = 0:=by have e0:=hQc 1 4;rw [hcL_1 Q 4,hcR_4 Q 1,q_5_4] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_1_4 : Q 1 4 = 0:=by have e0:=hQc 1 7;rw [hcL_1 Q 7,hcR_7 Q 1,q_5_7,q_1_7] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_7_0 : Q 7 0 = 0:=by have e0:=hQc 4 0;rw [hcL_4 Q 0,hcR_0 Q 4,q_4_3] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_7_1 : Q 7 1 = 0:=by have e0:=hQc 4 1;rw [hcL_4 Q 1,hcR_1 Q 4,q_4_2] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_4_1 : Q 4 1 = 0:=by have e0:=hQc 4 5;rw [hcL_4 Q 5,hcR_5 Q 4,q_7_5] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_4_0 : Q 4 0 = 0:=by have e0:=hQc 4 6;rw [hcL_4 Q 6,hcR_6 Q 4,q_7_6] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_4_12 : Q 4 12 = 0:=by have e0:=hQd 4 12;rw [hdL_4 Q 12,hdR_12 Q 4,q_4_0] at e0;linear_combination ((1 : ℂ) * e0) / (2 : ℂ)
  have q_4_13 : Q 4 13 = 0:=by have e0:=hQd 4 13;rw [hdL_4 Q 13,hdR_13 Q 4,q_4_1] at e0;linear_combination ((1 : ℂ) * e0) / (2 : ℂ)
  have q_7_12 : Q 7 12 = 0:=by have e0:=hQd 7 12;rw [hdL_7 Q 12,hdR_12 Q 7,q_7_0] at e0;linear_combination ((1 : ℂ) * e0) / (2 : ℂ)
  have q_7_11 : Q 7 11 = 0:=by have e0:=hQc 7 12;rw [hcL_7 Q 12,hcR_12 Q 7,q_7_3,q_4_12,q_7_12] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_7_13 : Q 7 13 = 0:=by have e0:=hQd 7 13;rw [hdL_7 Q 13,hdR_13 Q 7,q_7_1] at e0;linear_combination ((1 : ℂ) * e0) / (2 : ℂ)
  have q_7_10 : Q 7 10 = 0:=by have e0:=hQc 7 13;rw [hcL_7 Q 13,hcR_13 Q 7,q_4_13,q_7_13] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_8_3 : Q 8 3 = 0:=by have e0:=hQc 8 0;rw [hcL_8 Q 0,hcR_0 Q 8,q_10_0] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_8_2 : Q 8 2 = 0:=by have e0:=hQc 8 1;rw [hcL_8 Q 1,hcR_1 Q 8,q_10_1] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_9_2 : Q 9 2 = 0:=by have e0:=hQd 8 2;rw [hdL_8 Q 2,hdR_2 Q 8,q_8_3] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_9_3 : Q 9 3 = 0:=by have e0:=hQd 8 3;rw [hdL_8 Q 3,hdR_3 Q 8,q_8_2] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_10_5 : Q 10 5 = 0:=by have e0:=hQc 8 5;rw [hcL_8 Q 5,hcR_5 Q 8,q_8_1] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_10_6 : Q 10 6 = 0:=by have e0:=hQc 8 6;rw [hcL_8 Q 6,hcR_6 Q 8,q_8_0] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_11_5 : Q 11 5 = 0:=by have e0:=hQc 9 5;rw [hcL_9 Q 5,hcR_5 Q 9,q_9_1] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_11_6 : Q 11 6 = 0:=by have e0:=hQc 9 6;rw [hcL_9 Q 6,hcR_6 Q 9,q_9_0] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_7_8 : Q 7 8 = 0:=by have e0:=hQc 4 8;rw [hcL_4 Q 8,hcR_8 Q 4,q_4_13] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_7_9 : Q 7 9 = 0:=by have e0:=hQc 4 9;rw [hcL_4 Q 9,hcR_9 Q 4,q_4_12] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_4_8 : Q 4 8 = 0:=by have e0:=hQc 4 10;rw [hcL_4 Q 10,hcR_10 Q 4,q_7_10] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_4_9 : Q 4 9 = 0:=by have e0:=hQc 4 11;rw [hcL_4 Q 11,hcR_11 Q 4,q_4_6,q_7_11] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_4_11 : Q 4 11 = 0:=by have e0:=hQc 4 12;rw [hcL_4 Q 12,hcR_12 Q 4,q_4_3,q_7_12] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_4_10 : Q 4 10 = 0:=by have e0:=hQc 4 13;rw [hcL_4 Q 13,hcR_13 Q 4,q_7_13] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_0_2 : Q 0 2 = 0:=by have e0:=hQd 0 2;rw [hdL_0 Q 2,hdR_2 Q 0,q_12_2] at e0;have e1:=hQd 0 3;rw [hdL_0 Q 3,hdR_3 Q 0,q_12_3] at e1;linear_combination ((1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_0_3 : Q 0 3 = 0:=by have e0:=hQd 0 2;rw [hdL_0 Q 2,hdR_2 Q 0,q_0_2,q_12_2] at e0;have e1:=hQd 0 3;rw [hdL_0 Q 3,hdR_3 Q 0,q_0_2,q_12_3] at e1;linear_combination ((1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_0_5 : Q 0 5 = 0:=by have e0:=hQd 0 5;rw [hdL_0 Q 5,hdR_5 Q 0,q_12_5] at e0;have e1:=hQd 0 6;rw [hdL_0 Q 6,hdR_6 Q 0,q_12_6] at e1;linear_combination ((1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_0_6 : Q 0 6 = 0:=by have e0:=hQd 0 5;rw [hdL_0 Q 5,hdR_5 Q 0,q_0_5,q_12_5] at e0;have e1:=hQd 0 6;rw [hdL_0 Q 6,hdR_6 Q 0,q_0_5,q_12_6] at e1;linear_combination ((1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_1_2 : Q 1 2 = 0:=by have e0:=hQd 1 2;rw [hdL_1 Q 2,hdR_2 Q 1,q_13_2] at e0;have e1:=hQd 1 3;rw [hdL_1 Q 3,hdR_3 Q 1,q_13_3] at e1;linear_combination ((1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_1_3 : Q 1 3 = 0:=by have e0:=hQd 1 2;rw [hdL_1 Q 2,hdR_2 Q 1,q_1_2,q_13_2] at e0;have e1:=hQd 1 3;rw [hdL_1 Q 3,hdR_3 Q 1,q_1_2,q_13_3] at e1;linear_combination ((1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_1_5 : Q 1 5 = 0:=by have e0:=hQd 1 5;rw [hdL_1 Q 5,hdR_5 Q 1,q_13_5] at e0;have e1:=hQd 1 6;rw [hdL_1 Q 6,hdR_6 Q 1,q_13_6] at e1;linear_combination ((1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_1_6 : Q 1 6 = 0:=by have e0:=hQd 1 5;rw [hdL_1 Q 5,hdR_5 Q 1,q_1_5,q_13_5] at e0;have e1:=hQd 1 6;rw [hdL_1 Q 6,hdR_6 Q 1,q_1_5,q_13_6] at e1;linear_combination ((1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_2_0 : Q 2 0 = 0:=by have e0:=hQd 2 0;rw [hdL_2 Q 0,hdR_0 Q 2,q_11_0] at e0;have e1:=hQd 3 0;rw [hdL_3 Q 0,hdR_0 Q 3,q_10_0] at e1;linear_combination ((-1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_3_0 : Q 3 0 = 0:=by have e0:=hQd 2 0;rw [hdL_2 Q 0,hdR_0 Q 2,q_2_0,q_11_0] at e0;have e1:=hQd 3 0;rw [hdL_3 Q 0,hdR_0 Q 3,q_2_0,q_10_0] at e1;linear_combination ((1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_2_1 : Q 2 1 = 0:=by have e0:=hQd 2 1;rw [hdL_2 Q 1,hdR_1 Q 2,q_11_1] at e0;have e1:=hQd 3 1;rw [hdL_3 Q 1,hdR_1 Q 3,q_10_1] at e1;linear_combination ((-1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_3_1 : Q 3 1 = 0:=by have e0:=hQd 2 1;rw [hdL_2 Q 1,hdR_1 Q 2,q_2_1,q_11_1] at e0;have e1:=hQd 3 1;rw [hdL_3 Q 1,hdR_1 Q 3,q_2_1,q_10_1] at e1;linear_combination ((1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_5_0 : Q 5 0 = 0:=by have e0:=hQd 5 0;rw [hdL_5 Q 0,hdR_0 Q 5,q_9_0] at e0;have e1:=hQd 6 0;rw [hdL_6 Q 0,hdR_0 Q 6,q_8_0] at e1;linear_combination ((-1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_6_0 : Q 6 0 = 0:=by have e0:=hQd 5 0;rw [hdL_5 Q 0,hdR_0 Q 5,q_5_0,q_9_0] at e0;have e1:=hQd 6 0;rw [hdL_6 Q 0,hdR_0 Q 6,q_5_0,q_8_0] at e1;linear_combination ((1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_5_1 : Q 5 1 = 0:=by have e0:=hQd 5 1;rw [hdL_5 Q 1,hdR_1 Q 5,q_9_1] at e0;have e1:=hQd 6 1;rw [hdL_6 Q 1,hdR_1 Q 6,q_8_1] at e1;linear_combination ((-1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_6_1 : Q 6 1 = 0:=by have e0:=hQd 5 1;rw [hdL_5 Q 1,hdR_1 Q 5,q_5_1,q_9_1] at e0;have e1:=hQd 6 1;rw [hdL_6 Q 1,hdR_1 Q 6,q_5_1,q_8_1] at e1;linear_combination ((1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_8_12 : Q 8 12 = 0:=by have e0:=hQd 8 12;rw [hdL_8 Q 12,hdR_12 Q 8,q_8_0] at e0;have e1:=hQd 9 12;rw [hdL_9 Q 12,hdR_12 Q 9,q_9_0] at e1;linear_combination ((1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_9_12 : Q 9 12 = 0:=by have e0:=hQd 8 12;rw [hdL_8 Q 12,hdR_12 Q 8,q_8_0,q_8_12] at e0;have e1:=hQd 9 12;rw [hdL_9 Q 12,hdR_12 Q 9,q_9_0,q_8_12] at e1;linear_combination ((-1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_8_13 : Q 8 13 = 0:=by have e0:=hQd 8 13;rw [hdL_8 Q 13,hdR_13 Q 8,q_8_1] at e0;have e1:=hQd 9 13;rw [hdL_9 Q 13,hdR_13 Q 9,q_9_1] at e1;linear_combination ((1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_9_13 : Q 9 13 = 0:=by have e0:=hQd 8 13;rw [hdL_8 Q 13,hdR_13 Q 8,q_8_1,q_8_13] at e0;have e1:=hQd 9 13;rw [hdL_9 Q 13,hdR_13 Q 9,q_9_1,q_8_13] at e1;linear_combination ((-1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_10_12 : Q 10 12 = 0:=by have e0:=hQd 10 12;rw [hdL_10 Q 12,hdR_12 Q 10,q_10_0] at e0;have e1:=hQd 11 12;rw [hdL_11 Q 12,hdR_12 Q 11,q_11_0] at e1;linear_combination ((1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_11_12 : Q 11 12 = 0:=by have e0:=hQd 10 12;rw [hdL_10 Q 12,hdR_12 Q 10,q_10_0,q_10_12] at e0;have e1:=hQd 11 12;rw [hdL_11 Q 12,hdR_12 Q 11,q_11_0,q_10_12] at e1;linear_combination ((-1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_10_13 : Q 10 13 = 0:=by have e0:=hQd 10 13;rw [hdL_10 Q 13,hdR_13 Q 10,q_10_1] at e0;have e1:=hQd 11 13;rw [hdL_11 Q 13,hdR_13 Q 11,q_11_1] at e1;linear_combination ((1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_11_13 : Q 11 13 = 0:=by have e0:=hQd 10 13;rw [hdL_10 Q 13,hdR_13 Q 10,q_10_1,q_10_13] at e0;have e1:=hQd 11 13;rw [hdL_11 Q 13,hdR_13 Q 11,q_11_1,q_10_13] at e1;linear_combination ((-1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_12_8 : Q 12 8 = 0:=by have e0:=hQd 12 8;rw [hdL_12 Q 8,hdR_8 Q 12,q_12_6] at e0;have e1:=hQd 12 9;rw [hdL_12 Q 9,hdR_9 Q 12,q_12_5] at e1;linear_combination ((-1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_12_9 : Q 12 9 = 0:=by have e0:=hQd 12 8;rw [hdL_12 Q 8,hdR_8 Q 12,q_12_6,q_12_8] at e0;have e1:=hQd 12 9;rw [hdL_12 Q 9,hdR_9 Q 12,q_12_5,q_12_8] at e1;linear_combination ((-1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_12_10 : Q 12 10 = 0:=by have e0:=hQd 12 10;rw [hdL_12 Q 10,hdR_10 Q 12,q_12_3] at e0;have e1:=hQd 12 11;rw [hdL_12 Q 11,hdR_11 Q 12,q_12_2] at e1;linear_combination ((-1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_12_11 : Q 12 11 = 0:=by have e0:=hQd 12 10;rw [hdL_12 Q 10,hdR_10 Q 12,q_12_3,q_12_10] at e0;have e1:=hQd 12 11;rw [hdL_12 Q 11,hdR_11 Q 12,q_12_2,q_12_10] at e1;linear_combination ((-1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_13_8 : Q 13 8 = 0:=by have e0:=hQd 13 8;rw [hdL_13 Q 8,hdR_8 Q 13,q_13_6] at e0;have e1:=hQd 13 9;rw [hdL_13 Q 9,hdR_9 Q 13,q_13_5] at e1;linear_combination ((-1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_13_9 : Q 13 9 = 0:=by have e0:=hQd 13 8;rw [hdL_13 Q 8,hdR_8 Q 13,q_13_6,q_13_8] at e0;have e1:=hQd 13 9;rw [hdL_13 Q 9,hdR_9 Q 13,q_13_5,q_13_8] at e1;linear_combination ((-1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_13_10 : Q 13 10 = 0:=by have e0:=hQd 13 10;rw [hdL_13 Q 10,hdR_10 Q 13,q_13_3] at e0;have e1:=hQd 13 11;rw [hdL_13 Q 11,hdR_11 Q 13,q_13_2] at e1;linear_combination ((-1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_13_11 : Q 13 11 = 0:=by have e0:=hQd 13 10;rw [hdL_13 Q 10,hdR_10 Q 13,q_13_3,q_13_10] at e0;have e1:=hQd 13 11;rw [hdL_13 Q 11,hdR_11 Q 13,q_13_2,q_13_10] at e1;linear_combination ((-1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_6_2 : Q 6 2 = 0:=by have e0:=hQc 0 2;rw [hcL_0 Q 2,hcR_2 Q 0,q_0_5] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_6_3 : Q 6 3 = 0:=by have e0:=hQc 0 3;rw [hcL_0 Q 3,hcR_3 Q 0,q_0_6] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_5_2 : Q 5 2 = 0:=by have e0:=hQc 1 2;rw [hcL_1 Q 2,hcR_2 Q 1,q_1_5] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_5_3 : Q 5 3 = 0:=by have e0:=hQc 1 3;rw [hcL_1 Q 3,hcR_3 Q 1,q_1_6] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_2_5 : Q 2 5 = 0:=by have e0:=hQc 2 2;rw [hcL_2 Q 2,hcR_2 Q 2,q_1_2] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_2_6 : Q 2 6 = 0:=by have e0:=hQc 2 3;rw [hcL_2 Q 3,hcR_3 Q 2,q_1_3] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_3_5 : Q 3 5 = 0:=by have e0:=hQd 2 5;rw [hdL_2 Q 5,hdR_5 Q 2,q_2_6,q_11_5] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_3_6 : Q 3 6 = 0:=by have e0:=hQd 2 6;rw [hdL_2 Q 6,hdR_6 Q 2,q_2_5,q_11_6] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_10_8 : Q 10 8 = 0:=by have e0:=hQc 8 8;rw [hcL_8 Q 8,hcR_8 Q 8,q_8_13] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_10_9 : Q 10 9 = 0:=by have e0:=hQc 8 9;rw [hcL_8 Q 9,hcR_9 Q 8,q_8_12] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_8_11 : Q 8 11 = 0:=by have e0:=hQc 8 12;rw [hcL_8 Q 12,hcR_12 Q 8,q_8_3,q_10_12] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_8_10 : Q 8 10 = 0:=by have e0:=hQc 8 13;rw [hcL_8 Q 13,hcR_13 Q 8,q_10_13] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_11_8 : Q 11 8 = 0:=by have e0:=hQc 9 8;rw [hcL_9 Q 8,hcR_8 Q 9,q_9_13] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_11_9 : Q 11 9 = 0:=by have e0:=hQc 9 9;rw [hcL_9 Q 9,hcR_9 Q 9,q_9_12] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_9_11 : Q 9 11 = 0:=by have e0:=hQd 9 10;rw [hdL_9 Q 10,hdR_10 Q 9,q_9_3,q_8_10] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_9_10 : Q 9 10 = 0:=by have e0:=hQd 9 11;rw [hdL_9 Q 11,hdR_11 Q 9,q_9_2,q_8_11] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_0_8 : Q 0 8 = 0:=by have e0:=hQd 0 8;rw [hdL_0 Q 8,hdR_8 Q 0,q_0_6,q_12_8] at e0;have e1:=hQd 0 9;rw [hdL_0 Q 9,hdR_9 Q 0,q_0_5,q_12_9] at e1;linear_combination ((1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_0_9 : Q 0 9 = 0:=by have e0:=hQd 0 8;rw [hdL_0 Q 8,hdR_8 Q 0,q_0_8,q_0_6,q_12_8] at e0;have e1:=hQd 0 9;rw [hdL_0 Q 9,hdR_9 Q 0,q_0_5,q_0_8,q_12_9] at e1;linear_combination ((-1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_0_10 : Q 0 10 = 0:=by have e0:=hQd 0 10;rw [hdL_0 Q 10,hdR_10 Q 0,q_0_3,q_12_10] at e0;have e1:=hQd 0 11;rw [hdL_0 Q 11,hdR_11 Q 0,q_0_2,q_12_11] at e1;linear_combination ((1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_0_11 : Q 0 11 = 0:=by have e0:=hQd 0 10;rw [hdL_0 Q 10,hdR_10 Q 0,q_0_10,q_0_3,q_12_10] at e0;have e1:=hQd 0 11;rw [hdL_0 Q 11,hdR_11 Q 0,q_0_2,q_0_10,q_12_11] at e1;linear_combination ((-1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_1_8 : Q 1 8 = 0:=by have e0:=hQd 1 8;rw [hdL_1 Q 8,hdR_8 Q 1,q_1_6,q_13_8] at e0;have e1:=hQd 1 9;rw [hdL_1 Q 9,hdR_9 Q 1,q_1_5,q_13_9] at e1;linear_combination ((1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_1_9 : Q 1 9 = 0:=by have e0:=hQd 1 8;rw [hdL_1 Q 8,hdR_8 Q 1,q_1_8,q_1_6,q_13_8] at e0;have e1:=hQd 1 9;rw [hdL_1 Q 9,hdR_9 Q 1,q_1_5,q_1_8,q_13_9] at e1;linear_combination ((-1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_1_10 : Q 1 10 = 0:=by have e0:=hQd 1 10;rw [hdL_1 Q 10,hdR_10 Q 1,q_1_3,q_13_10] at e0;have e1:=hQd 1 11;rw [hdL_1 Q 11,hdR_11 Q 1,q_1_2,q_13_11] at e1;linear_combination ((1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_1_11 : Q 1 11 = 0:=by have e0:=hQd 1 10;rw [hdL_1 Q 10,hdR_10 Q 1,q_1_10,q_1_3,q_13_10] at e0;have e1:=hQd 1 11;rw [hdL_1 Q 11,hdR_11 Q 1,q_1_2,q_1_10,q_13_11] at e1;linear_combination ((-1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_2_12 : Q 2 12 = 0:=by have e0:=hQd 2 12;rw [hdL_2 Q 12,hdR_12 Q 2,q_2_0,q_11_12] at e0;have e1:=hQd 3 12;rw [hdL_3 Q 12,hdR_12 Q 3,q_3_0,q_10_12] at e1;linear_combination ((1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_3_12 : Q 3 12 = 0:=by have e0:=hQd 2 12;rw [hdL_2 Q 12,hdR_12 Q 2,q_2_0,q_11_12,q_2_12] at e0;have e1:=hQd 3 12;rw [hdL_3 Q 12,hdR_12 Q 3,q_3_0,q_2_12,q_10_12] at e1;linear_combination ((1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_2_13 : Q 2 13 = 0:=by have e0:=hQd 2 13;rw [hdL_2 Q 13,hdR_13 Q 2,q_2_1,q_11_13] at e0;have e1:=hQd 3 13;rw [hdL_3 Q 13,hdR_13 Q 3,q_3_1,q_10_13] at e1;linear_combination ((1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_3_13 : Q 3 13 = 0:=by have e0:=hQd 2 13;rw [hdL_2 Q 13,hdR_13 Q 2,q_2_1,q_11_13,q_2_13] at e0;have e1:=hQd 3 13;rw [hdL_3 Q 13,hdR_13 Q 3,q_3_1,q_2_13,q_10_13] at e1;linear_combination ((1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_5_12 : Q 5 12 = 0:=by have e0:=hQd 5 12;rw [hdL_5 Q 12,hdR_12 Q 5,q_5_0,q_9_12] at e0;have e1:=hQd 6 12;rw [hdL_6 Q 12,hdR_12 Q 6,q_6_0,q_8_12] at e1;linear_combination ((1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_6_12 : Q 6 12 = 0:=by have e0:=hQd 5 12;rw [hdL_5 Q 12,hdR_12 Q 5,q_5_0,q_9_12,q_5_12] at e0;have e1:=hQd 6 12;rw [hdL_6 Q 12,hdR_12 Q 6,q_6_0,q_5_12,q_8_12] at e1;linear_combination ((1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_5_13 : Q 5 13 = 0:=by have e0:=hQd 5 13;rw [hdL_5 Q 13,hdR_13 Q 5,q_5_1,q_9_13] at e0;have e1:=hQd 6 13;rw [hdL_6 Q 13,hdR_13 Q 6,q_6_1,q_8_13] at e1;linear_combination ((1 : ℂ) * e0 + (-1 : ℂ) * e1) / (2 : ℂ)
  have q_6_13 : Q 6 13 = 0:=by have e0:=hQd 5 13;rw [hdL_5 Q 13,hdR_13 Q 5,q_5_1,q_9_13,q_5_13] at e0;have e1:=hQd 6 13;rw [hdL_6 Q 13,hdR_13 Q 6,q_6_1,q_5_13,q_8_13] at e1;linear_combination ((1 : ℂ) * e0 + (1 : ℂ) * e1) / (2 : ℂ)
  have q_6_10 : Q 6 10 = 0:=by have e0:=hQc 0 10;rw [hcL_0 Q 10,hcR_10 Q 0,q_0_8] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_6_11 : Q 6 11 = 0:=by have e0:=hQc 0 11;rw [hcL_0 Q 11,hcR_11 Q 0,q_0_6,q_0_9] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_5_10 : Q 5 10 = 0:=by have e0:=hQc 1 10;rw [hcL_1 Q 10,hcR_10 Q 1,q_1_8] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_5_11 : Q 5 11 = 0:=by have e0:=hQc 1 11;rw [hcL_1 Q 11,hcR_11 Q 1,q_1_6,q_1_9] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  have q_2_8 : Q 2 8 = 0:=by have e0:=hQc 2 10;rw [hcL_2 Q 10,hcR_10 Q 2,q_1_10] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_2_9 : Q 2 9 = 0:=by have e0:=hQc 2 11;rw [hcL_2 Q 11,hcR_11 Q 2,q_1_11,q_2_6] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_3_9 : Q 3 9 = 0:=by have e0:=hQd 3 8;rw [hdL_3 Q 8,hdR_8 Q 3,q_2_8,q_3_6,q_10_8] at e0;linear_combination ((1 : ℂ) * e0) / (-1 : ℂ)
  have q_3_8 : Q 3 8 = 0:=by have e0:=hQd 3 9;rw [hdL_3 Q 9,hdR_9 Q 3,q_2_9,q_3_5,q_10_9] at e0;linear_combination ((1 : ℂ) * e0) / (1 : ℂ)
  ext i j
  rcases (by decide : ∀ u : Fin 14, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13) i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  rcases (by decide : ∀ u : Fin 14, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13) j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact q_0_0
  · exact q_0_1
  · exact q_0_2
  · exact q_0_3
  · exact q_0_4
  · exact q_0_5
  · exact q_0_6
  · exact q_0_7
  · exact q_0_8
  · exact q_0_9
  · exact q_0_10
  · exact q_0_11
  · exact q_0_12
  · exact q_0_13
  · exact q_1_0
  · exact q_1_1
  · exact q_1_2
  · exact q_1_3
  · exact q_1_4
  · exact q_1_5
  · exact q_1_6
  · exact q_1_7
  · exact q_1_8
  · exact q_1_9
  · exact q_1_10
  · exact q_1_11
  · exact q_1_12
  · exact q_1_13
  · exact q_2_0
  · exact q_2_1
  · exact q_2_2
  · exact q_2_3
  · exact q_2_4
  · exact q_2_5
  · exact q_2_6
  · exact q_2_7
  · exact q_2_8
  · exact q_2_9
  · exact q_2_10
  · exact q_2_11
  · exact q_2_12
  · exact q_2_13
  · exact q_3_0
  · exact q_3_1
  · exact q_3_2
  · exact q_3_3
  · exact q_3_4
  · exact q_3_5
  · exact q_3_6
  · exact q_3_7
  · exact q_3_8
  · exact q_3_9
  · exact q_3_10
  · exact q_3_11
  · exact q_3_12
  · exact q_3_13
  · exact q_4_0
  · exact q_4_1
  · exact q_4_2
  · exact q_4_3
  · exact q_4_4
  · exact q_4_5
  · exact q_4_6
  · exact q_4_7
  · exact q_4_8
  · exact q_4_9
  · exact q_4_10
  · exact q_4_11
  · exact q_4_12
  · exact q_4_13
  · exact q_5_0
  · exact q_5_1
  · exact q_5_2
  · exact q_5_3
  · exact q_5_4
  · exact q_5_5
  · exact q_5_6
  · exact q_5_7
  · exact q_5_8
  · exact q_5_9
  · exact q_5_10
  · exact q_5_11
  · exact q_5_12
  · exact q_5_13
  · exact q_6_0
  · exact q_6_1
  · exact q_6_2
  · exact q_6_3
  · exact q_6_4
  · exact q_6_5
  · exact q_6_6
  · exact q_6_7
  · exact q_6_8
  · exact q_6_9
  · exact q_6_10
  · exact q_6_11
  · exact q_6_12
  · exact q_6_13
  · exact q_7_0
  · exact q_7_1
  · exact q_7_2
  · exact q_7_3
  · exact q_7_4
  · exact q_7_5
  · exact q_7_6
  · exact q_7_7
  · exact q_7_8
  · exact q_7_9
  · exact q_7_10
  · exact q_7_11
  · exact q_7_12
  · exact q_7_13
  · exact q_8_0
  · exact q_8_1
  · exact q_8_2
  · exact q_8_3
  · exact q_8_4
  · exact q_8_5
  · exact q_8_6
  · exact q_8_7
  · exact q_8_8
  · exact q_8_9
  · exact q_8_10
  · exact q_8_11
  · exact q_8_12
  · exact q_8_13
  · exact q_9_0
  · exact q_9_1
  · exact q_9_2
  · exact q_9_3
  · exact q_9_4
  · exact q_9_5
  · exact q_9_6
  · exact q_9_7
  · exact q_9_8
  · exact q_9_9
  · exact q_9_10
  · exact q_9_11
  · exact q_9_12
  · exact q_9_13
  · exact q_10_0
  · exact q_10_1
  · exact q_10_2
  · exact q_10_3
  · exact q_10_4
  · exact q_10_5
  · exact q_10_6
  · exact q_10_7
  · exact q_10_8
  · exact q_10_9
  · exact q_10_10
  · exact q_10_11
  · exact q_10_12
  · exact q_10_13
  · exact q_11_0
  · exact q_11_1
  · exact q_11_2
  · exact q_11_3
  · exact q_11_4
  · exact q_11_5
  · exact q_11_6
  · exact q_11_7
  · exact q_11_8
  · exact q_11_9
  · exact q_11_10
  · exact q_11_11
  · exact q_11_12
  · exact q_11_13
  · exact q_12_0
  · exact q_12_1
  · exact q_12_2
  · exact q_12_3
  · exact q_12_4
  · exact q_12_5
  · exact q_12_6
  · exact q_12_7
  · exact q_12_8
  · exact q_12_9
  · exact q_12_10
  · exact q_12_11
  · exact q_12_12
  · exact q_12_13
  · exact q_13_0
  · exact q_13_1
  · exact q_13_2
  · exact q_13_3
  · exact q_13_4
  · exact q_13_5
  · exact q_13_6
  · exact q_13_7
  · exact q_13_8
  · exact q_13_9
  · exact q_13_10
  · exact q_13_11
  · exact q_13_12
  · exact q_13_13
private lemma phiPSU_ad_irr :
    ∀ L : Submodule ℂ (Matrix (Fin 7) (Fin 7) ℂ),
      L ≤ g2LieSubmodule →
      (∀ g : SU33, ∀ X ∈ L, (phiPSU g).1 * X * (phiPSU g).1⁻¹ ∈ L) →
      L = ⊥ ∨ L = g2LieSubmodule:=by
  intro L hL hLinv
  refine isAdIrreducible_of_comm_scalar (Set.range fun g=>(phiPSU g).1)
    (by rintro _ ⟨g, rfl⟩;exact phiPSU_isG2 g)
    (by rintro _ ⟨g, rfl⟩;exact phiPSUMat_real g)
    (by rintro _ ⟨g, rfl⟩;exact phiPSUMat_orth g)
    (fun P hP => ?_) L hL (by rintro _ ⟨g, rfl⟩ X hX;exact hLinv g X hX)
  have hAd : (Ad_diag_int.map (Int.cast : ℤ → ℂ)) * P = P * (Ad_diag_int.map (Int.cast : ℤ → ℂ)):=by
    rw [← g2AdMatrix_A_diag];exact hP _ ⟨A_diag_SU, rfl⟩
  have hAc : (Ad_cyc_int.map (Int.cast : ℤ → ℂ)) * P = P * (Ad_cyc_int.map (Int.cast : ℤ → ℂ)):=by
    rw [← g2AdMatrix_A_cyc];exact hP _ ⟨A_cyc_SU, rfl⟩
  have hAr : (Ad_ref4_int.map (Int.cast : ℤ → ℂ)) * P = P * (Ad_ref4_int.map (Int.cast : ℤ → ℂ)):=by
    have h:=hP _ ⟨A_ref_SU, rfl⟩
    change g2AdMatrix (phiPSUMat A_ref_SU) * P = P * g2AdMatrix (phiPSUMat A_ref_SU) at h
    rw [g2AdMatrix_A_ref,Matrix.smul_mul,Matrix.mul_smul] at h
    exact smul_right_injective _ (by norm_num : (4 : ℂ)⁻¹ ≠ 0) h
  have hd : ∀ i j : Fin 14, (Ad_diag_int.map (Int.cast : ℤ → ℂ) * P) i j = (P * Ad_diag_int.map (Int.cast : ℤ → ℂ)) i j :=
    fun i j=>congr_fun (congr_fun hAd i) j
  have hc : ∀ i j : Fin 14, (Ad_cyc_int.map (Int.cast : ℤ → ℂ) * P) i j = (P * Ad_cyc_int.map (Int.cast : ℤ → ℂ)) i j :=
    fun i j=>congr_fun (congr_fun hAc i) j
  have hr : ∀ i j : Fin 14, (Ad_ref4_int.map (Int.cast : ℤ → ℂ) * P) i j = (P * Ad_ref4_int.map (Int.cast : ℤ → ℂ)) i j :=
    fun i j=>congr_fun (congr_fun hAr i) j
  let B6_int : Fin 6 → Matrix (Fin 14) (Fin 14) ℤ
    | ⟨0, _⟩=>Matrix.of ![
![0,-2,0,0,0,0,0,0,0,0,0,0,0,1],
![2,0,0,0,0,0,0,0,0,0,0,0,-1,0],
![0,0,0,-2,0,0,0,0,0,0,0,-1,0,0],
![0,0,2,0,0,0,0,0,0,0,1,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,2,0,0,-1,0,0,0,0],
![0,0,0,0,0,-2,0,0,1,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0]
    ]
    | ⟨1, _⟩=>Matrix.of ![
![-2,0,0,0,0,0,0,0,0,0,0,0,1,0],
![0,-2,0,0,0,0,0,0,0,0,0,0,0,1],
![0,0,-2,0,0,0,0,0,0,0,-1,0,0,0],
![0,0,0,-2,0,0,0,0,0,0,0,-1,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,-2,0,0,1,0,0,0,0,0],
![0,0,0,0,0,0,-2,0,0,1,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0]
    ]
    | ⟨2, _⟩=>Matrix.of ![
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,1,0,0,-1,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,1,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0]
    ]
    | ⟨3, _⟩=>Matrix.of ![
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,1,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,1,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0]
    ]
    | ⟨4, _⟩=>Matrix.of ![
![0,-1,0,0,0,0,0,0,0,0,0,0,0,0],
![1,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,-1,0,0,0,0,0,0,0,-1,0,0],
![0,0,1,0,0,0,0,0,0,0,1,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,1,0,0,0,0,0,0,0],
![0,0,0,0,0,-1,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,1,0,0,0,0],
![0,0,0,0,0,0,0,0,-1,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,1,0,0],
![0,0,0,0,0,0,0,0,0,0,-1,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,-1],
![0,0,0,0,0,0,0,0,0,0,0,0,1,0]
    ]
    | ⟨5, _⟩=>Matrix.of ![
![1,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,1,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,1,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,1,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,1,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,1,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,1,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,1,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,1,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,1,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,1,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,1]
    ]
  let B6 : Fin 6 → Matrix (Fin 14) (Fin 14) ℂ:=fun m=>(B6_int m).map (Int.cast : ℤ → ℂ)
  let p0:=P 6 8;let p1:=P 6 9;let p2:=P 7 4
  let p3:=P 7 7;let p4:=P 13 12;let p5:=P 13 13
  let Q : Matrix (Fin 14) (Fin 14) ℂ:=P - (p0 • B6 0 + p1 • B6 1 + p2 • B6 2 + p3 • B6 3 + p4 • B6 4 + p5 • B6 5)
  have hB6_d : ∀ m : Fin 6, Ad_diag_int.map (Int.cast : ℤ → ℂ) * B6 m = B6 m * Ad_diag_int.map (Int.cast : ℤ → ℂ):=by
    intro m;ext i j
    have hbool : ((List.finRange 6).all fun k=>(List.finRange 14).all fun r=>(List.finRange 14).all fun c =>
      ((List.finRange 14).foldl (fun acc t=>acc + Ad_diag_int r t * B6_int k t c) 0) ==
      ((List.finRange 14).foldl (fun acc t=>acc + B6_int k r t * Ad_diag_int t c) 0)) = true:=by decide
    have hmul : (Ad_diag_int * B6_int m) i j = (B6_int m * Ad_diag_int) i j:=by
      rw [Matrix.mul_apply,Matrix.mul_apply,sum_eq_foldl_fin,sum_eq_foldl_fin]
      exact beq_iff_eq.mp ((List.all_eq_true.mp ((List.all_eq_true.mp ((List.all_eq_true.mp hbool) m (List.mem_finRange m))) i (List.mem_finRange i))) j (List.mem_finRange j))
    have hcast:=congr_arg (Int.cast : ℤ → ℂ) hmul
    simp only [B6,Matrix.mul_apply,Matrix.map_apply,Int.cast_sum,Int.cast_mul] at hcast ⊢
    exact hcast
  have hB6_c : ∀ m : Fin 6, Ad_cyc_int.map (Int.cast : ℤ → ℂ) * B6 m = B6 m * Ad_cyc_int.map (Int.cast : ℤ → ℂ):=by
    intro m;ext i j
    have hbool : ((List.finRange 6).all fun k=>(List.finRange 14).all fun r=>(List.finRange 14).all fun c =>
      ((List.finRange 14).foldl (fun acc t=>acc + Ad_cyc_int r t * B6_int k t c) 0) ==
      ((List.finRange 14).foldl (fun acc t=>acc + B6_int k r t * Ad_cyc_int t c) 0)) = true:=by decide
    have hmul : (Ad_cyc_int * B6_int m) i j = (B6_int m * Ad_cyc_int) i j:=by
      rw [Matrix.mul_apply,Matrix.mul_apply,sum_eq_foldl_fin,sum_eq_foldl_fin]
      exact beq_iff_eq.mp ((List.all_eq_true.mp ((List.all_eq_true.mp ((List.all_eq_true.mp hbool) m (List.mem_finRange m))) i (List.mem_finRange i))) j (List.mem_finRange j))
    have hcast:=congr_arg (Int.cast : ℤ → ℂ) hmul
    simp only [B6,Matrix.mul_apply,Matrix.map_apply,Int.cast_sum,Int.cast_mul] at hcast ⊢
    exact hcast
  have hQd : ∀ i j : Fin 14, (Ad_diag_int.map (Int.cast : ℤ → ℂ) * Q) i j = (Q * Ad_diag_int.map (Int.cast : ℤ → ℂ)) i j:=by
    intro i j
    have : Ad_diag_int.map (Int.cast : ℤ → ℂ) * Q = Q * Ad_diag_int.map (Int.cast : ℤ → ℂ):=by
      simp only [Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, hAd, hB6_d]
    exact congr_fun (congr_fun this i) j
  have hQc : ∀ i j : Fin 14, (Ad_cyc_int.map (Int.cast : ℤ → ℂ) * Q) i j = (Q * Ad_cyc_int.map (Int.cast : ℤ → ℂ)) i j:=by
    intro i j
    have : Ad_cyc_int.map (Int.cast : ℤ → ℂ) * Q = Q * Ad_cyc_int.map (Int.cast : ℤ → ℂ):=by
      simp only [Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, hAc, hB6_c]
    exact congr_fun (congr_fun this i) j
  have hQ_free : Q 6 8 = 0 ∧ Q 6 9 = 0 ∧ Q 7 4 = 0 ∧ Q 7 7 = 0 ∧ Q 13 12 = 0 ∧ Q 13 13 = 0:=by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩<;>simp [Q,B6,B6_int,p0,p1,p2,p3,p4,p5]
  have hQ0 : Q = 0:=comm_Ad_diag_cyc_zero Q hQd hQc hQ_free
  have hP_eq : P = p0 • B6 0 + p1 • B6 1 + p2 • B6 2 + p3 • B6 3 + p4 • B6 4 + p5 • B6 5 :=
    sub_eq_zero.mp hQ0
  have hcomm_entry : ∀ i j : Fin 14,
      p0 * (((Ad_ref4_int * B6_int 0 - B6_int 0 * Ad_ref4_int) i j : ℤ) : ℂ) +
      p1 * (((Ad_ref4_int * B6_int 1 - B6_int 1 * Ad_ref4_int) i j : ℤ) : ℂ) +
      p2 * (((Ad_ref4_int * B6_int 2 - B6_int 2 * Ad_ref4_int) i j : ℤ) : ℂ) +
      p3 * (((Ad_ref4_int * B6_int 3 - B6_int 3 * Ad_ref4_int) i j : ℤ) : ℂ) +
      p4 * (((Ad_ref4_int * B6_int 4 - B6_int 4 * Ad_ref4_int) i j : ℤ) : ℂ) +
      p5 * (((Ad_ref4_int * B6_int 5 - B6_int 5 * Ad_ref4_int) i j : ℤ) : ℂ) = 0:=by
    intro i j
    have h:=congr_fun (congr_fun hAr i) j
    rw [hP_eq] at h
    simp only [B6, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mat_map_mul,
      Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.sub_apply, smul_eq_mul, Int.cast_sub] at h ⊢
    linear_combination h
  have hce : ∀ (i j : Fin 14) (c0 c1 c2 c3 c4 c5 : ℤ),
      ((List.finRange 14).foldl (fun acc k=>acc + Ad_ref4_int i k * B6_int 0 k j) 0 -
       (List.finRange 14).foldl (fun acc k=>acc + B6_int 0 i k * Ad_ref4_int k j) 0 = c0) →
      ((List.finRange 14).foldl (fun acc k=>acc + Ad_ref4_int i k * B6_int 1 k j) 0 -
       (List.finRange 14).foldl (fun acc k=>acc + B6_int 1 i k * Ad_ref4_int k j) 0 = c1) →
      ((List.finRange 14).foldl (fun acc k=>acc + Ad_ref4_int i k * B6_int 2 k j) 0 -
       (List.finRange 14).foldl (fun acc k=>acc + B6_int 2 i k * Ad_ref4_int k j) 0 = c2) →
      ((List.finRange 14).foldl (fun acc k=>acc + Ad_ref4_int i k * B6_int 3 k j) 0 -
       (List.finRange 14).foldl (fun acc k=>acc + B6_int 3 i k * Ad_ref4_int k j) 0 = c3) →
      ((List.finRange 14).foldl (fun acc k=>acc + Ad_ref4_int i k * B6_int 4 k j) 0 -
       (List.finRange 14).foldl (fun acc k=>acc + B6_int 4 i k * Ad_ref4_int k j) 0 = c4) →
      ((List.finRange 14).foldl (fun acc k=>acc + Ad_ref4_int i k * B6_int 5 k j) 0 -
       (List.finRange 14).foldl (fun acc k=>acc + B6_int 5 i k * Ad_ref4_int k j) 0 = c5) →
      p0 * (c0 : ℂ) + p1 * (c1 : ℂ) + p2 * (c2 : ℂ) + p3 * (c3 : ℂ) + p4 * (c4 : ℂ) + p5 * (c5 : ℂ) = 0:=by
    intro i j c0 c1 c2 c3 c4 c5 e0 e1 e2 e3 e4 e5
    have h:=hcomm_entry i j
    simp only [Matrix.sub_apply,Matrix.mul_apply,sum_eq_foldl_fin,e0,e1,e2,e3,e4,e5] at h
    exact h
  have hp4 : p4 = 0:=by
    have h:=hce 0 2 0 0 0 0 (-1) 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    push_cast at h;linear_combination -h
  have hp2 : p2 = 0:=by
    have h:=hce 2 4 0 0 1 0 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    push_cast at h;linear_combination h
  have hp01a : -3 * p0 - 3 * p1 = 0:=by
    have h:=hce 0 11 (-3) (-3) 0 0 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    push_cast at h;linear_combination h
  have hp01b : 4 * p0 - 2 * p1 = 0:=by
    have h:=hce 1 11 4 (-2) 0 0 0 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    push_cast at h;linear_combination h
  have hp0 : p0 = 0:=by linear_combination (-2 * hp01a + 3 * hp01b) / 18
  have hp1 : p1 = 0:=by linear_combination (-4 * hp01a - 3 * hp01b) / 18
  have hp3 : p3 = p5:=by
    have h:=hce 0 4 0 0 (-1) (-2) 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    push_cast at h;linear_combination (-h - hp2) / 2
  refine ⟨p5, ?_⟩
  have h35 : B6_int 3 + B6_int 5 = 1:=mat_eq_of_list _ _ (by decide)
  rw [hP_eq,hp0,hp1,hp2,hp4,hp3]
  ext i j
  have hij:=congr_arg (Int.cast : ℤ → ℂ) (congr_fun (congr_fun h35 i) j)
  simp only [B6, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul,
    Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero] at hij ⊢
  linear_combination p5 * hij
private def B7_int : Matrix (Fin 7) (Fin 8) ℤ:=Matrix.of ![
![1,-1,1,1,-1,1,-1,-1],
![1,-1,-1,1,1,-1,1,-1],
![1,1,-1,-1,1,1,-1,-1],
![1,1,1,-1,-1,-1,1,-1],
![-1,1,-1,1,-1,1,1,-1],
![-1,1,1,1,1,-1,-1,-1],
![1,1,-1,1,-1,-1,-1,1]
]
private def P1_8_int : Matrix (Fin 8) (Fin 2) ℤ:=Matrix.of ![
![1,0],
![0,1],
![1,1],
![2,1],
![3,1],
![4,1],
![5,1],
![6,1]
]
private def MS2_int : Matrix (Fin 7) (Fin 7) ℤ:=Matrix.of ![
![-2,0,0,0,0,0,0],
![0,0,1,-1,1,1,0],
![0,1,0,1,1,0,1],
![0,-1,1,0,0,-1,1],
![0,1,1,0,0,-1,-1],
![0,1,0,-1,-1,0,1],
![0,0,1,1,-1,1,0]
]
private def MT2_int : Matrix (Fin 7) (Fin 7) ℤ:=Matrix.of ![
![0,0,1,1,-1,1,0],
![2,0,0,0,0,0,0],
![0,1,0,-1,-1,0,1],
![0,-1,1,0,0,-1,1],
![0,-1,0,-1,-1,0,-1],
![0,-1,-1,0,0,1,1],
![0,0,-1,1,-1,-1,0]
]
private def AdS4_int : Matrix (Fin 14) (Fin 14) ℤ:=Matrix.of ![
![-2,0,2,0,-1,0,2,2,-1,-1,2,1,1,-1],
![0,-2,-2,0,-1,-2,0,2,1,-1,-2,1,-1,1],
![2,-2,0,0,0,2,2,0,-2,0,0,0,-2,2],
![0,0,0,-2,-3,0,0,0,1,1,0,-1,-1,-1],
![0,0,0,-4,2,0,0,0,0,0,0,-2,0,0],
![0,-2,2,0,1,-2,0,-2,1,-1,2,-1,-1,1],
![2,0,2,0,-1,0,-2,2,-1,1,0,-1,-1,-1],
![2,2,0,-2,1,-2,2,0,1,-1,0,-1,-1,-1],
![0,0,0,0,0,0,0,0,0,-2,2,-2,-2,0],
![0,0,0,0,0,0,0,0,-2,0,-2,-2,0,-2],
![0,0,0,0,0,0,0,0,2,-2,0,0,2,-2],
![0,0,0,0,0,0,0,0,-2,-2,0,0,2,2],
![0,0,0,0,0,0,0,0,-2,0,2,2,0,-2],
![0,0,0,0,0,0,0,0,0,-2,-2,2,-2,0]
]
private def AdT4_int : Matrix (Fin 14) (Fin 14) ℤ:=Matrix.of ![
![2,0,2,0,-1,0,-2,2,1,1,2,1,-1,1],
![2,-2,0,0,0,2,2,0,-2,0,0,0,-2,2],
![0,-2,2,0,1,-2,0,-2,1,-1,2,-1,-1,1],
![0,0,0,2,3,0,0,0,1,1,0,1,-1,-1],
![-2,0,2,0,-1,0,2,2,-1,-1,2,1,1,-1],
![0,-2,-2,0,-1,-2,0,2,1,-1,-2,1,-1,1],
![-2,-2,0,-2,1,2,-2,0,-1,1,0,-1,1,1],
![-2,0,2,0,-1,0,2,2,1,-1,0,-1,1,1],
![0,0,0,0,0,0,0,0,0,-2,-2,2,-2,0],
![-2,-2,0,2,-1,2,-2,0,-1,1,0,1,1,1],
![0,2,-2,0,-1,2,0,2,-1,-1,0,-1,-1,-1],
![0,0,0,-2,-3,0,0,0,1,1,0,-1,-1,-1],
![2,0,2,0,-1,0,-2,2,-1,1,0,-1,-1,-1],
![2,-2,0,0,0,2,2,0,0,-2,0,0,0,0]
]
private def P8_7_int : Matrix (Fin 14) (Fin 14) ℤ:=Matrix.of ![
![7,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,-1,0,0,-1,0,0,0,2],
![0,0,2,0,-1,0,0,2,0,0,2,0,0,0],
![0,0,0,7,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,7,0,0,0,0,0,0,0,0,0],
![1,0,0,0,0,0,0,0,2,0,0,0,-2,0],
![0,0,0,0,0,0,5,0,0,-2,0,0,0,-3],
![0,0,3,0,2,0,0,3,0,0,3,0,0,0],
![2,0,0,0,0,0,0,0,4,0,0,0,-4,0],
![0,0,0,0,0,0,-2,0,0,5,0,0,0,-3],
![0,0,2,0,-1,0,0,2,0,0,2,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,7,0,0],
![2,0,0,0,0,0,0,0,-3,0,0,0,3,0],
![0,0,0,0,0,0,-2,0,0,-2,0,0,0,4]
]
private def T6_int : Matrix (Fin 14) (Fin 14) ℤ:=Matrix.of ![
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,-1,0,0,0,0,1,0,0,1,0,0,0,2],
![0,0,1,0,1,0,0,-2,0,0,2,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![-1,0,0,0,0,-1,0,0,2,0,0,0,2,0],
![0,-2,0,0,0,0,0,0,0,0,0,0,0,1],
![0,0,1,0,0,0,0,0,0,0,-1,0,0,0],
![0,0,0,0,0,-2,0,0,1,0,0,0,0,0],
![0,-2,0,0,0,0,0,0,0,0,0,0,0,1],
![0,0,-2,0,-1,0,0,2,0,0,-1,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,-2,0,0,1,0,0,0,0,0],
![0,-2,0,0,0,0,0,0,0,0,0,0,0,1]
]
private def BM_int : Matrix (Fin 14) (Fin 14) ℤ:=Matrix.of ![
![9,1,19,5,-2,-2,-9,-9,0,0,0,0,0,0],
![3,1,-3,5,-2,-3,2,-1,0,6,-8,0,2,-2],
![0,2,0,-2,0,-1,-5,2,0,2,0,8,-2,-2],
![-9,-1,9,9,-12,-12,-5,9,0,0,0,0,0,0],
![-6,4,6,-8,-8,-1,13,-8,0,0,0,0,0,0],
![3,-1,1,-5,-2,-4,3,5,-4,2,-8,8,-6,6],
![-3,1,3,-9,-2,10,-1,7,0,-2,-2,0,4,-4],
![-3,5,3,-7,-4,-2,-1,-1,0,-4,0,-2,4,4],
![6,-2,2,-10,-4,-8,6,10,-8,4,-2,2,2,-2],
![-6,-4,6,-6,8,-1,-5,-4,0,-2,-2,0,4,-4],
![0,2,0,-2,0,-1,-5,2,0,2,0,-6,-2,-2],
![6,-4,-6,-6,-6,15,1,-6,0,0,0,0,0,0],
![0,2,8,10,2,5,-9,-12,-8,4,-2,2,2,-2],
![6,2,-6,10,-4,-6,4,-2,0,-2,-2,0,4,-4]
]
private def BMinv_int : Matrix (Fin 14) (Fin 14) ℤ:=Matrix.of ![
![174,0,0,-116,-87,0,0,0,87,-87,0,29,-87,87],
![0,0,174,-174,87,0,174,174,-87,-261,174,-261,87,87],
![174,0,-102,6,60,0,138,-102,12,-36,-102,-120,-12,-102],
![0,0,-120,48,-42,0,60,-120,-78,-114,-120,-90,78,54],
![0,0,-72,-180,-60,0,36,-72,-12,36,-72,-228,12,-72],
![0,0,-84,-36,-12,0,216,-84,-72,-132,-84,24,72,-84],
![0,0,-168,-72,150,0,84,-168,30,-90,-168,-126,-30,6],
![0,0,-60,24,-108,0,204,-60,48,-144,-60,-132,-48,-60],
![174,348,174,0,0,-174,0,0,-174,0,-174,0,-348,-174],
![0,522,174,0,0,-348,-174,0,174,-174,-174,0,0,-522],
![0,-174,174,0,0,-348,-174,0,174,-174,-174,0,0,-174],
![0,0,348,0,0,0,0,0,0,0,-348,0,0,0],
![0,348,0,0,-174,-348,0,348,174,0,-522,0,0,-174],
![0,174,-174,0,-174,0,-174,348,0,-174,-348,0,0,-348]
]
private def AdS_B_int : Matrix (Fin 14) (Fin 14) ℤ:=Matrix.of ![
![-29,87,-174,29,-377,29,29,232,0,0,0,0,0,0],
![261,29,348,-667,-261,145,145,-58,0,0,0,0,0,0],
![-222,22,-58,-198,222,-86,-254,68,0,0,0,0,0,0],
![-36,-172,-174,-76,36,8,-118,22,0,0,0,0,0,0],
![-300,-80,174,-92,-106,-204,-36,48,0,0,0,0,0,0],
![-60,-16,116,144,60,-122,-332,-234,0,0,0,0,0,0],
![-120,-32,-174,-118,120,-244,148,-62,0,0,0,0,0,0],
![-18,-86,116,-38,18,-402,-262,214,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,-406,0,0,406,0],
![0,0,0,0,0,0,0,0,0,-406,0,-406,406,0],
![0,0,0,0,0,0,0,0,0,0,-406,0,0,0],
![0,0,0,0,0,0,0,0,406,-406,0,0,0,0],
![0,0,0,0,0,0,0,0,406,-406,0,-406,406,0],
![0,0,0,0,0,0,0,0,0,0,0,-406,406,-406]
]
private def S_piv_int : Matrix (Fin 25) (Fin 25) ℤ:=Matrix.of ![
![0,-261,87,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![261,0,58,-261,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![-222,0,22,0,-18,-102,60,-240,264,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![-36,0,-172,0,204,-120,-42,-180,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![-300,0,-80,0,18,102,-60,-282,84,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![-60,0,-16,0,282,-84,162,-300,-18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![-120,0,-32,0,42,180,-24,-78,-36,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![-18,0,-86,0,102,-60,240,-264,186,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,222,-18,-102,60,-240,264,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36,204,-120,-42,-180,24,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,300,18,102,-60,-282,84,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,60,282,-84,162,-300,-18,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,120,42,180,-24,-78,-36,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,102,-60,240,-264,186,0,0,0,0],
![0,-222,0,22,-86,54,16,-64,-92,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,-174,29,-377,29,29,232,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,348,-667,-261,145,145,-58,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,-58,-198,628,-86,-660,68,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,-174,-76,442,414,-524,-384,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,174,-92,300,202,-36,-358,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,-290,144,466,284,-332,-234,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-406,406,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-406,406,0,-406],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,406,-406],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-812,406,0,0]
]
private def L25_int : Matrix (Fin 25) (Fin 25) ℤ:=Matrix.of ![
![-96570,9570,185745,77430,-224982,-2436,224982,-72558,0,0,0,0,0,0,113535,0,0,0,0,0,0,0,0,0,0],
![-20938,1914,37845,15138,-45414,0,45414,-15138,0,0,0,0,0,0,22707,0,0,0,0,0,0,0,0,0,0],
![-57942,5742,113535,45414,-136242,0,136242,-45414,0,0,0,0,0,0,68121,0,0,0,0,0,0,0,0,0,0],
![-109446,9222,210975,87522,-255258,-2436,255258,-82650,0,0,0,0,0,0,128673,0,0,0,0,0,0,0,0,0,0],
![0,0,2436,1740,-3828,348,4524,-1044,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![-38628,3828,74994,30972,-91176,-1392,93264,-28884,0,0,0,0,0,0,45414,0,0,0,0,0,0,0,0,0,0],
![77256,-7656,-149988,-62988,180264,2088,-180960,59856,0,0,0,0,0,0,-90828,0,0,0,0,0,0,0,0,0,0],
![77256,-7656,-147552,-60900,177132,1044,-177480,58116,0,0,0,0,0,0,-90828,0,0,0,0,0,0,0,0,0,0],
![-38628,3828,77430,32364,-93264,-2088,93960,-29232,0,0,0,0,0,0,45414,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4560,-1248,1512,-1428,5988,-1548,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2724,-1284,612,-636,3360,-900,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,660,204,576,-1704,1320,1548,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5700,-516,1368,-2568,6180,936,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-780,708,-396,-1308,-516,1872,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5364,-468,1872,-3276,5508,1116,0,0,0,0],
![0,0,0,0,0,0,0,0,3480,-1740,-2088,2436,2088,-3132,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,2436,1740,-3828,348,4524,-1044,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,-696,696,-348,-1392,2436,1392,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,1392,-2436,-1392,2088,696,-696,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,3828,-348,-4524,1044,4176,-2436,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,1740,2088,-2436,-2088,3132,1044,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1044,0,0,-1044],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2088,0,0,-1044],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1044,-1044,1044,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1044,-1044,0,0]
]
private def Ccyc7_2_int : Matrix (Fin 7) (Fin 7) ℤ:=Matrix.of ![
![2,0,0,0,0,0,0],
![0,2,0,0,0,0,0],
![0,0,1,1,-1,0,1],
![0,0,-1,1,1,0,1],
![0,0,-1,1,-1,0,-1],
![0,0,-1,-1,-1,0,1],
![0,0,0,0,0,2,0]
]
private def Ccyc7_inv_4_int : Matrix (Fin 7) (Fin 7) ℤ:=Matrix.of ![
![2,0,0,0,0,0,0],
![0,2,0,0,0,0,0],
![0,0,1,-1,-1,-1,0],
![0,0,1,1,1,-1,0],
![0,0,-1,1,-1,-1,0],
![0,0,0,0,0,0,2],
![0,0,1,1,-1,1,0]
]
private def MTpow2_0_int : Matrix (Fin 7) (Fin 7) ℤ:=Matrix.of ![
![2,0,0,0,0,0,0],
![0,2,0,0,0,0,0],
![0,0,2,0,0,0,0],
![0,0,0,2,0,0,0],
![0,0,0,0,2,0,0],
![0,0,0,0,0,2,0],
![0,0,0,0,0,0,2]
]
private def MTpow2_1_int : Matrix (Fin 7) (Fin 7) ℤ:=Matrix.of ![
![0,0,1,1,-1,1,0],
![2,0,0,0,0,0,0],
![0,1,0,-1,-1,0,1],
![0,-1,1,0,0,-1,1],
![0,-1,0,-1,-1,0,-1],
![0,-1,-1,0,0,1,1],
![0,0,-1,1,-1,-1,0]
]
private def MTpow2_2_int : Matrix (Fin 7) (Fin 7) ℤ:=Matrix.of ![
![0,0,0,0,0,0,2],
![0,0,1,1,-1,1,0],
![1,1,-1,1,0,0,0],
![-1,1,0,0,-1,-1,0],
![-1,1,0,0,1,1,0],
![-1,-1,-1,1,0,0,0],
![0,0,1,1,1,-1,0]
]
private def MTpow2_3_int : Matrix (Fin 7) (Fin 7) ℤ:=Matrix.of ![
![0,0,-1,1,-1,-1,0],
![0,0,0,0,0,0,2],
![1,-1,1,1,0,0,0],
![1,1,0,0,1,-1,0],
![1,-1,-1,-1,0,0,0],
![-1,-1,0,0,1,-1,0],
![0,0,1,-1,-1,-1,0]
]
private def MTpow2_4_int : Matrix (Fin 7) (Fin 7) ℤ:=Matrix.of ![
![0,0,1,1,1,-1,0],
![0,0,-1,1,-1,-1,0],
![-1,0,1,0,-1,0,1],
![1,0,1,0,-1,0,-1],
![-1,0,0,1,0,1,-1],
![-1,0,0,-1,0,-1,-1],
![0,2,0,0,0,0,0]
]
private def MTpow2_5_int : Matrix (Fin 7) (Fin 7) ℤ:=Matrix.of ![
![0,0,1,-1,-1,-1,0],
![0,0,1,1,1,-1,0],
![0,1,-1,0,0,-1,1],
![0,1,1,0,0,1,1],
![0,-1,0,-1,1,0,1],
![0,1,0,-1,1,0,-1],
![2,0,0,0,0,0,0]
]
private def MTpow2_6_int : Matrix (Fin 7) (Fin 7) ℤ:=Matrix.of ![
![0,2,0,0,0,0,0],
![0,0,1,-1,-1,-1,0],
![1,0,0,1,0,-1,-1],
![1,0,-1,0,-1,0,1],
![-1,0,-1,0,-1,0,-1],
![1,0,0,-1,0,1,-1],
![0,0,1,1,-1,1,0]
]
private def MTpow2_int : Fin 7 → Matrix (Fin 7) (Fin 7) ℤ
  | ⟨0, _⟩=>MTpow2_0_int
  | ⟨1, _⟩=>MTpow2_1_int
  | ⟨2, _⟩=>MTpow2_2_int
  | ⟨3, _⟩=>MTpow2_3_int
  | ⟨4, _⟩=>MTpow2_4_int
  | ⟨5, _⟩=>MTpow2_5_int
  | ⟨6, _⟩=>MTpow2_6_int
private def p1List : Fin 8 → Fin 2 → ZMod 7
  | ⟨0, _⟩=>![1,0] | ⟨1, _⟩=>![0,1] | ⟨2, _⟩=>![1,1] | ⟨3, _⟩=>![2,1]
  | ⟨4, _⟩=>![3,1] | ⟨5, _⟩=>![4,1] | ⟨6, _⟩=>![5,1] | ⟨7, _⟩=>![6,1]
private def p1Norm (v : Fin 2 → ZMod 7) : Fin 2 → ZMod 7 :=
  if v 1 ≠ 0 then ![v 0 * (v 1)⁻¹,1] else ![1,0]
private def p1Det (i j : Fin 8) : ZMod 7 :=
  p1List i 0 * p1List j 1 - p1List i 1 * p1List j 0
private def leg7 (x : ZMod 7) : ℤ :=
  if x = 0 then 0 else if x = 1 ∨ x = 2 ∨ x = 4 then 1 else -1
private lemma leg7_mul (x y : ZMod 7) : leg7 (x * y) = leg7 x * leg7 y:=by
  revert x y;decide
private lemma leg7_sq (x : ZMod 7) (hx : x ≠ 0) : leg7 (x * x) = 1:=by
  revert x;decide
private def Tp1_fn (i j k : Fin 8) : ℤ :=
  leg7 (p1Det i j * p1Det j k * p1Det k i)
private lemma B7_BBT : B7_int * B7_int.transpose = (8 : ℤ) • 1 :=
  mat_mul_eq_of_list B7_int B7_int.transpose ((8 : ℤ) • 1) (by decide)
private lemma B7_BTB : B7_int.transpose * B7_int = (8 : ℤ) • 1 - Matrix.of (fun _ _=>(1 : ℤ)) :=
  mat_mul_eq_of_list B7_int.transpose B7_int ((8 : ℤ) • 1 - Matrix.of (fun _ _=>(1 : ℤ))) (by decide)
private def Tp1_sum (a b c : Fin 7) : ℤ :=
  ∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8,
    B7_int a i * B7_int b j * B7_int c k * Tp1_fn i j k
private def Tp1_sum_fast (a b c : Fin 7) : ℤ :=
  (List.finRange 8).foldl (fun acc i =>
    acc + B7_int a i * (List.finRange 8).foldl (fun acc2 j =>
      let d1:=p1Det i j
      if d1 = 0 then acc2
      else acc2 + B7_int b j * (List.finRange 8).foldl (fun acc3 k =>
        acc3 + B7_int c k * leg7 (d1 * p1Det j k * p1Det k i)) 0) 0) 0
private lemma Tp1_sum_eq_fast (a b c : Fin 7) : Tp1_sum a b c = Tp1_sum_fast a b c:=by
  have hfold : ∀ (l : List (Fin 8)) (f : Fin 8 → ℤ) (init : ℤ),
      l.foldl (fun acc x=>acc + f x) init = init + (l.map f).sum:=by
    intro l f;induction l with
    | nil=>intro init;simp
    | cons x xs ih=>intro init;simp [List.foldl,ih,add_assoc]
  have hsum : ∀ (f : Fin 8 → ℤ), (∑ i : Fin 8, f i) = ((List.finRange 8).map f).sum:=by
    intro f
    have:=List.sum_toFinset (f:=f) (List.nodup_finRange 8)
    rw [← this]
    refine Finset.sum_congr (by ext i;simp) (fun _ _=>rfl)
  unfold Tp1_sum Tp1_sum_fast
  conv_rhs=>rw [hfold];simp only [zero_add]
  rw [hsum]
  refine congr_arg List.sum (List.map_congr_left fun i _ => ?_)
  have hfold_if : ∀ (l : List (Fin 8)) (p : Fin 8 → Prop) [DecidablePred p] (f : Fin 8 → ℤ) (init : ℤ),
      l.foldl (fun acc x=>if p x then acc else acc + f x) init =
      l.foldl (fun acc x=>acc + if p x then 0 else f x) init:=by
    intro l p _ f;induction l with
    | nil=>intro init;rfl
    | cons x xs ih=>intro init;simp only [List.foldl];by_cases hx : p x<;>simp [hx,ih]
  rw [show (List.finRange 8).foldl (fun acc2 j =>
        let d1:=p1Det i j
        if d1 = 0 then acc2
        else acc2 + B7_int b j * (List.finRange 8).foldl (fun acc3 k =>
          acc3 + B7_int c k * leg7 (d1 * p1Det j k * p1Det k i)) 0) 0 =
      (List.finRange 8).foldl (fun acc2 j =>
        acc2 + if p1Det i j = 0 then 0
        else B7_int b j * (List.finRange 8).foldl (fun acc3 k =>
          acc3 + B7_int c k * leg7 (p1Det i j * p1Det j k * p1Det k i)) 0) 0 from
    hfold_if _ (fun j=>p1Det i j = 0) _ 0]
  rw [hfold,zero_add]
  trans (B7_int a i * ∑ j : Fin 8, ∑ k : Fin 8, B7_int b j * B7_int c k * Tp1_fn i j k)
  · simp only [Finset.mul_sum];refine Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun k _=>by ring
  · rw [hsum];congr 1
    refine congr_arg List.sum (List.map_congr_left fun j _ => ?_)
    by_cases h1 : p1Det i j = 0
    · simp [h1,Tp1_fn,leg7]
    · simp only [h1,↓reduceIte]
      rw [hfold,zero_add]
      trans (B7_int b j * ∑ k : Fin 8, B7_int c k * leg7 (p1Det i j * p1Det j k * p1Det k i))
      · simp only [Finset.mul_sum];refine Finset.sum_congr rfl fun k _=>by simp only [Tp1_fn];ring
      · rw [hsum]
private lemma Tp1_skew_ab (a b c : Fin 7) : Tp1_sum b a c = -Tp1_sum a b c:=by
  have hsk : ∀ i j k : Fin 8, Tp1_fn j i k = -Tp1_fn i j k:=by decide
  unfold Tp1_sum
  conv_lhs=>rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _=>by rw [hsk];ring
private lemma Tp1_cyc (a b c : Fin 7) : Tp1_sum b c a = Tp1_sum a b c:=by
  have hcy : ∀ i j k : Fin 8, Tp1_fn j k i = Tp1_fn i j k:=by decide
  unfold Tp1_sum
  conv_lhs=>arg 2;ext j;rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _=>by rw [hcy];ring
private lemma Tp1_sum_lt (a b c : Fin 7) (hab : a < b) (hbc : b < c) :
    Tp1_sum a b c = 64 * octCross_int a b c:=by
  rw [Tp1_sum_eq_fast]
  have : ∀ x y z : Fin 7, x < y → y < z → Tp1_sum_fast x y z = 64 * octCross_int x y z:=by decide
  exact this a b c hab hbc
private lemma Tp1_sum_eq_octCross (a b c : Fin 7) :
    (∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8,
      B7_int a i * B7_int b j * B7_int c k * Tp1_fn i j k) = 64 * octCross_int a b c:=by
  change Tp1_sum a b c = 64 * octCross_int a b c
  have hsw12 : ∀ x y z : Fin 7, Tp1_sum x z y = -Tp1_sum x y z:=fun x y z=>by rw [← Tp1_cyc,Tp1_skew_ab,Tp1_cyc]
  have hd12 : ∀ x z : Fin 7, Tp1_sum x x z = 0:=fun x z=>by
    have h:=Tp1_skew_ab x x z
    exact (fun {m : ℤ} (hm : m = -m)=>by omega) h
  have hd23 : ∀ x y : Fin 7, Tp1_sum x y y = 0:=fun x y=>by rw [← Tp1_cyc];exact hd12 y x
  have hd13 : ∀ x y : Fin 7, Tp1_sum x y x = 0:=fun x y=>by rw [Tp1_skew_ab,hd23];ring
  by_cases h1 : a = b
  · subst h1;rw [hd12];fin_cases a<;>fin_cases c<;>rfl
  by_cases h2 : b = c
  · subst h2;rw [hd23];fin_cases a<;>fin_cases b<;>rfl
  by_cases h3 : a = c
  · subst h3;rw [hd13];fin_cases a<;>fin_cases b<;>rfl
  have hoc12 : ∀ x y z : Fin 7, octCross_int y x z = -octCross_int x y z:=by decide
  have hoc23 : ∀ x y z : Fin 7, octCross_int x z y = -octCross_int x y z:=by decide
  rcases lt_or_gt_of_ne h1 with h1 | h1 <;>
  rcases lt_or_gt_of_ne h2 with h2 | h2 <;>
  rcases lt_or_gt_of_ne h3 with h3 | h3
  · exact Tp1_sum_lt a b c h1 h2
  · exact absurd (lt_trans h1 h2) (not_lt.mpr h3.le)
  · have h:=Tp1_sum_lt a c b h3 h2;rw [hsw12 a b c,hoc23 a b c] at h
    have h':=congr_arg Neg.neg h;simpa only [neg_neg,mul_neg] using h'
  · have h:=Tp1_sum_lt c a b h3 h1
    have ht : Tp1_sum c a b = Tp1_sum a b c:=(Tp1_cyc c a b).symm
    have hoc : octCross_int c a b = octCross_int a b c:=by rw [hoc12 a c b,hoc23 a b c];ring
    rw [ht,hoc] at h;exact h
  · have h:=Tp1_sum_lt b a c h1 h3;rw [Tp1_skew_ab a b c,hoc12 a b c] at h
    have h':=congr_arg Neg.neg h;simpa only [neg_neg,mul_neg] using h'
  · have h:=Tp1_sum_lt b c a h2 h3
    have ht : Tp1_sum b c a = Tp1_sum a b c:=Tp1_cyc a b c
    have hoc : octCross_int b c a = octCross_int a b c:=by rw [hoc23 b a c,hoc12 a b c];ring
    rw [ht,hoc] at h;exact h
  · exact absurd (lt_trans h2 h1) (not_lt.mpr h3.le)
  · have h:=Tp1_sum_lt c b a h2 h1
    have ht : Tp1_sum c b a = -Tp1_sum a b c:=by rw [hsw12 c a b,Tp1_skew_ab a c b,hsw12 a b c];ring
    have hoc : octCross_int c b a = -octCross_int a b c:=by rw [hoc23 c a b,hoc12 a c b,hoc23 a b c];ring
    rw [ht,hoc] at h
    have h':=congr_arg Neg.neg h;simpa only [neg_neg,mul_neg] using h'
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private abbrev SL27:=Matrix.SpecialLinearGroup (Fin 2) (ZMod 7)
private def sl27S : SL27 := ⟨Matrix.of ![![0,6], ![1,0]], by decide⟩
private def sl27T : SL27 := ⟨Matrix.of ![![1,1], ![0,1]], by decide⟩
private lemma sl27_gen : Subgroup.closure ({sl27S, sl27T} : Set SL27) = ⊤:=by
  let mkSL (a b c d : ZMod 7) (h : a * d - b * c = 1) : SL27 :=
    ⟨Matrix.of ![![a,b], ![c,d]], by simpa [Matrix.det_fin_two] using h⟩
  rw [eq_top_iff];intro g _
  set H:=Subgroup.closure ({sl27S, sl27T} : Set SL27)
  have hS : sl27S ∈ H:=Subgroup.subset_closure (Set.mem_insert _ _)
  have hT : sl27T ∈ H:=Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hTpow : ∀ n : ℕ, sl27T ^ n ∈ H:=fun n=>H.pow_mem hT n
  have hU : ∀ b : ZMod 7, mkSL 1 b 0 1 (by ring) ∈ H:=by
    intro b
    have heq : ∀ n : ℕ, (sl27T ^ n).1 = Matrix.of ![![1,(n : ZMod 7)], ![0,1]]:=by
      intro n;induction n with
      | zero=>ext i j;fin_cases i<;>fin_cases j<;>simp
      | succ n ih =>
        change (sl27T ^ n).1 * sl27T.1 = _
        rw [ih];ext i j;fin_cases i<;>fin_cases j <;>
          simp [sl27T,Matrix.mul_apply,Fin.sum_univ_two]<;>ring
    have : mkSL 1 b 0 1 (by ring) = sl27T ^ b.val:=by
      apply Subtype.ext;rw [heq];simp [mkSL,ZMod.natCast_zmod_val]
    rw [this];exact hTpow b.val
  have hL : ∀ c : ZMod 7, mkSL 1 0 c 1 (by ring) ∈ H:=by
    intro c
    have hconj : sl27S * mkSL 1 (-c) 0 1 (by ring) * sl27S⁻¹ = mkSL 1 0 c 1 (by ring):=by
      apply Subtype.ext;ext i j;revert c;fin_cases i<;>fin_cases j<;>decide
    rw [← hconj];exact H.mul_mem (H.mul_mem hS (hU (-c))) (H.inv_mem hS)
  have hD : ∀ a : ZMod 7, (ha : a ≠ 0) → mkSL a 0 0 a⁻¹ (by simp [mul_inv_cancel₀ ha]) ∈ H:=by
    intro a ha
    have hfact : ∀ x : ZMod 7, (hx : x ≠ 0) →
        mkSL x 0 0 x⁻¹ (by simp [mul_inv_cancel₀ hx]) =
        mkSL 1 x 0 1 (by ring) * mkSL 1 0 (-x⁻¹) 1 (by ring) * mkSL 1 x 0 1 (by ring) * sl27S:=by
      intro x hx;apply Subtype.ext;ext i j
      change (mkSL x 0 0 x⁻¹ (by simp [mul_inv_cancel₀ hx])).1 i j =
        ((mkSL 1 x 0 1 (by ring)).1 * (mkSL 1 0 (-x⁻¹) 1 (by ring)).1 * (mkSL 1 x 0 1 (by ring)).1 * sl27S.1) i j
      simp only [mkSL,sl27S,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply]
      have h6 : (6 : ZMod 7) = -1:=by decide
      fin_cases i<;>fin_cases j <;>
        simp [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,h6] <;>
        (try field_simp [hx])<;>(try ring)<;>(try (left;trivial))
    rw [hfact a ha]
    exact H.mul_mem (H.mul_mem (H.mul_mem (hU a) (hL (-a⁻¹))) (hU a)) hS
  set a:=g.1 0 0;set b:=g.1 0 1;set c:=g.1 1 0;set d:=g.1 1 1
  have hdet : a * d - b * c = 1:=by have h:=g.2;rw [Matrix.det_fin_two] at h;exact h
  by_cases ha : a ≠ 0
  · have hfac : g =
        mkSL 1 0 (c * a⁻¹) 1 (by ring) *
        mkSL a 0 0 a⁻¹ (by simp [mul_inv_cancel₀ ha]) *
        mkSL 1 (a⁻¹ * b) 0 1 (by ring):=by
      apply Subtype.ext;ext i j
      change g.1 i j = ((mkSL 1 0 (c * a⁻¹) 1 (by ring)).1 * (mkSL a 0 0 a⁻¹ (by simp [mul_inv_cancel₀ ha])).1 * (mkSL 1 (a⁻¹ * b) 0 1 (by ring)).1) i j
      fin_cases i<;>fin_cases j
      · simp [mkSL,Matrix.mul_apply,Fin.sum_univ_two,a,b,c]
      · simp [mkSL,Matrix.mul_apply,Fin.sum_univ_two,a,b,c]
        exact (mul_inv_cancel_left₀ (show g.1 0 0 ≠ 0 from ha) (g.1 0 1)).symm
      · simp [mkSL,Matrix.mul_apply,Fin.sum_univ_two,a,b,c]
        exact (inv_mul_cancel_right₀ (show g.1 0 0 ≠ 0 from ha) (g.1 1 0)).symm
      · simp [mkSL,Matrix.mul_apply,Fin.sum_univ_two,a,b,c]
        have ha' : g.1 0 0 ≠ 0:=ha
        calc g.1 1 1 = g.1 1 1 * g.1 0 0 * (g.1 0 0)⁻¹:=(mul_inv_cancel_right₀ ha' _).symm
          _ = (g.1 1 0 * g.1 0 1 + 1) * (g.1 0 0)⁻¹:=by congr 1;linear_combination hdet
          _ = g.1 1 0 * (g.1 0 0)⁻¹ * g.1 0 1 + (g.1 0 0)⁻¹:=by ring
          _ = g.1 1 0 * (g.1 0 0)⁻¹ * g.1 0 0 * ((g.1 0 0)⁻¹ * g.1 0 1) + (g.1 0 0)⁻¹:=by
              rw [inv_mul_cancel_right₀ ha'];ring
    rw [hfac];exact H.mul_mem (H.mul_mem (hL _) (hD a ha)) (hU _)
  · push_neg at ha
    have hbc : b * c = -1:=by rw [ha,zero_mul,zero_sub] at hdet;exact neg_eq_iff_eq_neg.mp hdet
    have hc : c ≠ 0:=fun h0=>by rw [h0,mul_zero] at hbc;exact absurd hbc (by decide)
    have hfac : g = sl27S * (sl27S⁻¹ * g):=by simp
    have hs_a : (sl27S⁻¹ * g).1 0 0 ≠ 0:=by
      change (sl27S⁻¹.1 * g.1) 0 0 ≠ 0
      have : sl27S⁻¹.1 = Matrix.of ![![0,1], ![6,0]]:=by decide
      rw [this];simp [Matrix.mul_apply,Fin.sum_univ_two,c,hc]
    rw [hfac];refine H.mul_mem hS ?_
    set g':=sl27S⁻¹ * g
    set a':=g'.1 0 0;set b':=g'.1 0 1;set c':=g'.1 1 0;set d':=g'.1 1 1
    have hdet' : a' * d' - b' * c' = 1:=by have h:=g'.2;rw [Matrix.det_fin_two] at h;exact h
    have hfac' : g' =
        mkSL 1 0 (c' * a'⁻¹) 1 (by ring) *
        mkSL a' 0 0 a'⁻¹ (by simp [mul_inv_cancel₀ hs_a]) *
        mkSL 1 (a'⁻¹ * b') 0 1 (by ring):=by
      apply Subtype.ext;ext i j
      change g'.1 i j = ((mkSL 1 0 (c' * a'⁻¹) 1 (by ring)).1 * (mkSL a' 0 0 a'⁻¹ (by simp [mul_inv_cancel₀ hs_a])).1 * (mkSL 1 (a'⁻¹ * b') 0 1 (by ring)).1) i j
      fin_cases i<;>fin_cases j
      · simp [mkSL,Matrix.mul_apply,Fin.sum_univ_two,a',b',c']
      · simp [mkSL,Matrix.mul_apply,Fin.sum_univ_two,a',b',c']
        exact (mul_inv_cancel_left₀ (show g'.1 0 0 ≠ 0 from hs_a) (g'.1 0 1)).symm
      · simp [mkSL,Matrix.mul_apply,Fin.sum_univ_two,a',b',c']
        exact (inv_mul_cancel_right₀ (show g'.1 0 0 ≠ 0 from hs_a) (g'.1 1 0)).symm
      · simp [mkSL,Matrix.mul_apply,Fin.sum_univ_two,a',b',c']
        have ha'' : g'.1 0 0 ≠ 0:=hs_a
        calc g'.1 1 1 = g'.1 1 1 * g'.1 0 0 * (g'.1 0 0)⁻¹:=(mul_inv_cancel_right₀ ha'' _).symm
          _ = (g'.1 1 0 * g'.1 0 1 + 1) * (g'.1 0 0)⁻¹:=by congr 1;linear_combination hdet'
          _ = g'.1 1 0 * (g'.1 0 0)⁻¹ * g'.1 0 1 + (g'.1 0 0)⁻¹:=by ring
          _ = g'.1 1 0 * (g'.1 0 0)⁻¹ * g'.1 0 0 * ((g'.1 0 0)⁻¹ * g'.1 0 1) + (g'.1 0 0)⁻¹:=by
              rw [inv_mul_cancel_right₀ ha''];ring
    rw [hfac'];exact H.mul_mem (H.mul_mem (hL _) (hD a' hs_a)) (hU _)
private lemma p1Perm_exists (g : SL27) (j : Fin 8) :
    ∃ k : Fin 8, p1List k = p1Norm (g.1.mulVec (p1List j)):=by
  set v:=g.1.mulVec (p1List j)
  have hnz : v ≠ 0:=by
    intro h0;have:=congr_arg g⁻¹.1.mulVec h0
    rw [Matrix.mulVec_mulVec, show g⁻¹.1 * g.1 = 1 from congr_arg Subtype.val (inv_mul_cancel g),
        Matrix.one_mulVec, Matrix.mulVec_zero] at this
    have hnzp : ∀ k : Fin 8, p1List k ≠ 0:=by decide
    exact hnzp j this
  have hv : v = ![v 0,v 1]:=by funext i;fin_cases i<;>rfl
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0:=by
    by_contra h;push_neg at h
    exact hnz (by rw [hv,h.1,h.2];funext i;fin_cases i<;>rfl)
  have hall : ∀ (a b : ZMod 7), (a ≠ 0 ∨ b ≠ 0) → ∃ k : Fin 8, p1List k = p1Norm ![a,b]:=by
    intro a b hne
    by_cases hb : b ≠ 0
    · refine ⟨⟨(a * b⁻¹).val + 1, by have:=ZMod.val_lt (a * b⁻¹);omega⟩, ?_⟩
      simp only [p1Norm,hb,ne_eq,not_false_eq_true,↓reduceIte,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons]
      have hx : ∀ x : ZMod 7, p1List ⟨x.val + 1, by have:=ZMod.val_lt x;omega⟩ = ![x,1]:=by decide
      exact hx (a * b⁻¹)
    · push_neg at hb
      refine ⟨0, ?_⟩;simp [p1Norm,hb,p1List]
  rw [hv];exact hall (v 0) (v 1) hne
private noncomputable def p1Perm (g : SL27) (j : Fin 8) : Fin 8 :=
  Classical.choose (p1Perm_exists g j)
private lemma p1Perm_spec (g : SL27) (j : Fin 8) :
    ∃ lam : ZMod 7, lam ≠ 0 ∧ g.1.mulVec (p1List j) = lam • p1List (p1Perm g j):=by
  have h:=Classical.choose_spec (p1Perm_exists g j)
  set v:=g.1.mulVec (p1List j)
  have hnz : v ≠ 0:=by
    intro h0;have:=congr_arg g⁻¹.1.mulVec h0
    rw [Matrix.mulVec_mulVec, show g⁻¹.1 * g.1 = 1 from congr_arg Subtype.val (inv_mul_cancel g),
        Matrix.one_mulVec, Matrix.mulVec_zero] at this
    have hnzp : ∀ k : Fin 8, p1List k ≠ 0:=by decide
    exact hnzp j this
  have hv : v = ![v 0,v 1]:=by funext i;fin_cases i<;>rfl
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0:=by
    by_contra h;push_neg at h
    exact hnz (by rw [hv,h.1,h.2];funext i;fin_cases i<;>rfl)
  have hall : ∀ (a b : ZMod 7), (a ≠ 0 ∨ b ≠ 0) → ∃ lam : ZMod 7, lam ≠ 0 ∧ ![a,b] = lam • p1Norm ![a,b]:=by
    intro a b hab
    by_cases hb : b ≠ 0
    · refine ⟨b, hb, ?_⟩
      funext i;fin_cases i
      · simp only [Fin.zero_eta, p1Norm, hb, ne_eq, not_false_eq_true, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        field_simp [hb]
      · simp only [Fin.mk_one, p1Norm, hb, ne_eq, not_false_eq_true, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_one]
    · push_neg at hb
      have ha : a ≠ 0:=hab.resolve_right (not_not.mpr hb)
      refine ⟨a, ha, ?_⟩
      funext i;fin_cases i<;>simp [p1Norm,hb]
  obtain ⟨lam, hl, heq⟩:=hall (v 0) (v 1) hne
  exact ⟨lam, hl, by rw [hv,heq,← hv,show p1Norm v = p1List (p1Perm g j) from h.symm]⟩
private lemma p1List_injective : Function.Injective p1List:=by
  intro i j h;revert i j h;decide
private lemma p1Perm_one (j : Fin 8) : p1Perm 1 j = j:=by
  obtain ⟨lam, _, heq⟩:=p1Perm_spec 1 j
  simp only [Matrix.SpecialLinearGroup.coe_one,Matrix.one_mulVec] at heq
  have : ∀ (a b : Fin 8) (c : ZMod 7), p1List a = c • p1List b → a = b:=by decide
  exact (this j (p1Perm 1 j) lam heq).symm
private lemma p1Perm_mul (g h : SL27) (j : Fin 8) : p1Perm (g * h) j = p1Perm g (p1Perm h j):=by
  obtain ⟨l1, hl1, e1⟩:=p1Perm_spec (g * h) j
  obtain ⟨l2, hl2, e2⟩:=p1Perm_spec h j
  obtain ⟨l3, hl3, e3⟩:=p1Perm_spec g (p1Perm h j)
  have heq : l1 • p1List (p1Perm (g * h) j) = (l2 * l3) • p1List (p1Perm g (p1Perm h j)):=by
    rw [← e1, show (g * h).1.mulVec (p1List j) = g.1.mulVec (h.1.mulVec (p1List j)) from
      (Matrix.mulVec_mulVec _ _ _).symm, e2, Matrix.mulVec_smul, e3, smul_smul]
  have hcol : ∀ (a b : Fin 8) (c d : ZMod 7), c ≠ 0 → d ≠ 0 → c • p1List a = d • p1List b → a = b:=by decide
  exact hcol _ _ _ _ hl1 (mul_ne_zero hl2 hl3) heq
private lemma p1Perm_bijective (g : SL27) : Function.Bijective (p1Perm g) :=
  Function.bijective_iff_has_inverse.mpr ⟨p1Perm g⁻¹,
    fun j=>by rw [← p1Perm_mul,inv_mul_cancel,p1Perm_one],
    fun j=>by rw [← p1Perm_mul,mul_inv_cancel,p1Perm_one]⟩
private lemma p1Perm_neg (g : SL27) (j : Fin 8) : p1Perm (-g) j = p1Perm g j:=by
  obtain ⟨l1, hl1, e1⟩:=p1Perm_spec (-g) j
  obtain ⟨l2, hl2, e2⟩:=p1Perm_spec g j
  have heq : l1 • p1List (p1Perm (-g) j) = (-l2) • p1List (p1Perm g j):=by
    rw [← e1];change (-g.1).mulVec (p1List j) = _
    rw [Matrix.neg_mulVec,e2,neg_smul]
  have hcol : ∀ (a b : Fin 8) (c d : ZMod 7), c ≠ 0 → d ≠ 0 → c • p1List a = d • p1List b → a = b:=by decide
  exact hcol _ _ _ _ hl1 (neg_ne_zero.mpr hl2) heq
private lemma p1Det_act (g : SL27) (i j : Fin 8) :
    ∃ c : ZMod 7, c ≠ 0 ∧ p1Det i j = c * p1Det (p1Perm g i) (p1Perm g j):=by
  obtain ⟨li, hli, ei⟩:=p1Perm_spec g i
  obtain ⟨lj, hlj, ej⟩:=p1Perm_spec g j
  refine ⟨li * lj, mul_ne_zero hli hlj, ?_⟩
  have hdet_eq : (g.1.mulVec (p1List i)) 0 * (g.1.mulVec (p1List j)) 1 -
      (g.1.mulVec (p1List i)) 1 * (g.1.mulVec (p1List j)) 0 = p1Det i j:=by
    have hd : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1:=by have h:=g.2;rw [Matrix.det_fin_two] at h;exact h
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,p1Det]
    linear_combination (p1List i 0 * p1List j 1 - p1List i 1 * p1List j 0) * hd
  rw [← hdet_eq,ei,ej]
  simp only [Pi.smul_apply,smul_eq_mul,p1Det];ring
private lemma p1Perm_pres_Tp1 (g : SL27) (i j k : Fin 8) :
    Tp1_fn (p1Perm g i) (p1Perm g j) (p1Perm g k) = Tp1_fn i j k:=by
  obtain ⟨li, hli, ei⟩:=p1Perm_spec g i
  obtain ⟨lj, hlj, ej⟩:=p1Perm_spec g j
  obtain ⟨lk, hlk, ek⟩:=p1Perm_spec g k
  have hdet_sc : ∀ a b : Fin 8, ∀ la lb : ZMod 7,
      g.1.mulVec (p1List a) = la • p1List (p1Perm g a) →
      g.1.mulVec (p1List b) = lb • p1List (p1Perm g b) →
      p1Det a b = la * lb * p1Det (p1Perm g a) (p1Perm g b):=by
    intro a b la lb ea eb
    have hd : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1:=by have h:=g.2;rw [Matrix.det_fin_two] at h;exact h
    have hdet_eq : (g.1.mulVec (p1List a)) 0 * (g.1.mulVec (p1List b)) 1 -
        (g.1.mulVec (p1List a)) 1 * (g.1.mulVec (p1List b)) 0 = p1Det a b:=by
      simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,p1Det]
      linear_combination (p1List a 0 * p1List b 1 - p1List a 1 * p1List b 0) * hd
    rw [← hdet_eq,ea,eb];simp only [Pi.smul_apply,smul_eq_mul,p1Det];ring
  unfold Tp1_fn
  rw [hdet_sc i j li lj ei ej,hdet_sc j k lj lk ej ek,hdet_sc k i lk li ek ei]
  have hprod :
      (li * lj * p1Det (p1Perm g i) (p1Perm g j)) *
      (lj * lk * p1Det (p1Perm g j) (p1Perm g k)) *
      (lk * li * p1Det (p1Perm g k) (p1Perm g i)) =
      (li * li) * (lj * lj) * (lk * lk) *
      (p1Det (p1Perm g i) (p1Perm g j) * p1Det (p1Perm g j) (p1Perm g k) * p1Det (p1Perm g k) (p1Perm g i)):=by ring
  rw [hprod, leg7_mul ((li * li) * (lj * lj) * (lk * lk)), leg7_mul ((li * li) * (lj * lj)),
      leg7_mul (li * li), leg7_sq li hli, leg7_sq lj hlj, leg7_sq lk hlk]
  ring
private noncomputable def p1ActMat (g : SL27) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun k j=>if k = p1Perm g j then 1 else 0
private lemma p1ActMat_one : p1ActMat 1 = 1:=by
  ext k j;simp [p1ActMat,p1Perm_one,Matrix.one_apply]
private lemma p1ActMat_mul (g h : SL27) : p1ActMat (g * h) = p1ActMat g * p1ActMat h:=by
  ext k j;simp only [p1ActMat,Matrix.of_apply,Matrix.mul_apply,p1Perm_mul]
  rw [Finset.sum_eq_single (p1Perm h j)]
  · simp
  · intro r _ hr;simp [hr]
  · intro h';exact absurd (Finset.mem_univ _) h'
private lemma p1ActMat_orth (g : SL27) : (p1ActMat g).transpose * p1ActMat g = 1:=by
  ext i j;simp only [Matrix.mul_apply,Matrix.transpose_apply,p1ActMat,Matrix.of_apply,Matrix.one_apply]
  rw [Finset.sum_eq_single (p1Perm g i)]
  · by_cases hij : i = j
    · subst hij;simp
    · simp [hij,show p1Perm g i ≠ p1Perm g j from fun h=>hij ((p1Perm_bijective g).1 h)]
  · intro r _ hr;simp [hr]
  · intro h';exact absurd (Finset.mem_univ _) h'
private lemma p1ActMat_comm_BTB (g : SL27) :
    p1ActMat g * (B7_int.transpose * B7_int) = (B7_int.transpose * B7_int) * p1ActMat g:=by
  rw [B7_BTB,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]
  congr 1;ext i j
  simp only [Matrix.mul_apply,Matrix.of_apply,p1ActMat,mul_one,one_mul]
  have hL : (∑ r : Fin 8, if i = p1Perm g r then (1 : ℤ) else 0) = 1:=by
    obtain ⟨r0, hr0⟩:=(p1Perm_bijective g).2 i
    rw [Finset.sum_eq_single r0]
    · simp [hr0]
    · intro r _ hr;simp [show i ≠ p1Perm g r from fun h=>hr ((p1Perm_bijective g).1 (hr0.trans h)).symm]
    · intro h';exact absurd (Finset.mem_univ _) h'
  have hR : (∑ r : Fin 8, if r = p1Perm g j then (1 : ℤ) else 0) = 1:=by
    rw [Finset.sum_eq_single (p1Perm g j)]
    · simp
    · intro r _ hr;simp [hr]
    · intro h';exact absurd (Finset.mem_univ _) h'
  rw [hL,hR]
private lemma B7_int_p1ActMat_intertwine (g : SL27) :
    (8 : ℤ) • (p1ActMat g * B7_int.transpose) =
    B7_int.transpose * (B7_int * p1ActMat g * B7_int.transpose):=by
  calc (8 : ℤ) • (p1ActMat g * B7_int.transpose)
      = p1ActMat g * B7_int.transpose * ((8 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ)):=by
        simp only [Matrix.mul_smul,Matrix.mul_one]
    _ = p1ActMat g * B7_int.transpose * (B7_int * B7_int.transpose):=by rw [B7_BBT]
    _ = (p1ActMat g * (B7_int.transpose * B7_int)) * B7_int.transpose:=by simp only [Matrix.mul_assoc]
    _ = ((B7_int.transpose * B7_int) * p1ActMat g) * B7_int.transpose:=by rw [p1ActMat_comm_BTB]
    _ = B7_int.transpose * (B7_int * p1ActMat g * B7_int.transpose):=by simp only [Matrix.mul_assoc]
private noncomputable def phiIrrSLMat (g : SL27) : Matrix (Fin 7) (Fin 7) ℂ :=
  ((8 : ℂ)⁻¹) • ((B7_int * p1ActMat g * B7_int.transpose).map (Int.cast : ℤ → ℂ))
private lemma phiIrrSLMat_one : phiIrrSLMat 1 = 1:=by
  unfold phiIrrSLMat;rw [p1ActMat_one,Matrix.mul_one,B7_BBT]
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul,
    Int.cast_mul, Int.cast_ofNat, Int.cast_ite, Int.cast_one, Int.cast_zero]
  by_cases h : i = j<;>simp [h]<;>norm_num
private lemma phiIrrSLMat_mul (g h : SL27) : phiIrrSLMat (g * h) = phiIrrSLMat g * phiIrrSLMat h:=by
  have hint : (8 : ℤ) • (B7_int * p1ActMat (g * h) * B7_int.transpose) =
      (B7_int * p1ActMat g * B7_int.transpose) * (B7_int * p1ActMat h * B7_int.transpose):=by
    rw [p1ActMat_mul]
    calc (8 : ℤ) • (B7_int * (p1ActMat g * p1ActMat h) * B7_int.transpose)
        = B7_int * p1ActMat g * ((8 : ℤ) • (p1ActMat h * B7_int.transpose)):=by
          simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
      _ = B7_int * p1ActMat g * (B7_int.transpose * (B7_int * p1ActMat h * B7_int.transpose)):=by
          rw [B7_int_p1ActMat_intertwine]
      _ = _:=by simp only [Matrix.mul_assoc]
  unfold phiIrrSLMat;rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have hcast : ((B7_int * p1ActMat g * B7_int.transpose).map (Int.cast : ℤ → ℂ)) *
      ((B7_int * p1ActMat h * B7_int.transpose).map (Int.cast : ℤ → ℂ)) =
      (8 : ℂ) • ((B7_int * p1ActMat (g * h) * B7_int.transpose).map (Int.cast : ℤ → ℂ)):=by
    ext i j
    have hij:=congr_arg (Int.cast : ℤ → ℂ) (congr_fun (congr_fun hint i) j)
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul, Int.cast_ofNat] at hij ⊢
    exact hij.symm
  rw [hcast,smul_smul];congr 1;norm_num
private lemma phiIrrSLMat_neg (g : SL27) : phiIrrSLMat (-g) = phiIrrSLMat g:=by
  unfold phiIrrSLMat;congr 2;ext i j;simp [p1ActMat,p1Perm_neg]
private lemma phiIrrSLMat_orth (g : SL27) : (phiIrrSLMat g).transpose * phiIrrSLMat g = 1:=by
  have ht : (phiIrrSLMat g).transpose = phiIrrSLMat g⁻¹:=by
    unfold phiIrrSLMat
    have hP : (p1ActMat g).transpose = p1ActMat g⁻¹:=by
      have h1:=p1ActMat_orth g
      calc (p1ActMat g).transpose
          = (p1ActMat g).transpose * (p1ActMat g * p1ActMat g⁻¹):=by
            rw [← p1ActMat_mul,mul_inv_cancel,p1ActMat_one,Matrix.mul_one]
        _ = ((p1ActMat g).transpose * p1ActMat g) * p1ActMat g⁻¹:=(Matrix.mul_assoc _ _ _).symm
        _ = p1ActMat g⁻¹:=by rw [h1,Matrix.one_mul]
    ext i j;simp only [Matrix.transpose_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul]
    congr 1
    exact congr_arg (Int.cast : ℤ → ℂ) (congr_fun (congr_fun (by simp [Matrix.transpose_mul,hP,Matrix.mul_assoc] :
      (B7_int * p1ActMat g * B7_int.transpose).transpose = B7_int * p1ActMat g⁻¹ * B7_int.transpose) i) j)
  rw [ht,← phiIrrSLMat_mul,inv_mul_cancel,phiIrrSLMat_one]
private lemma phiIrrSLMat_real (g : SL27) (i j : Fin 7) :
    starRingEnd ℂ (phiIrrSLMat g i j) = phiIrrSLMat g i j:=by
  simp [phiIrrSLMat,map_inv₀,map_ofNat]
private lemma phiIrrSLMat_isG2 (g : SL27) : IsG2 (phiIrrSLMat g):=by
  refine isG2_of_orth_and_dot (phiIrrSLMat_orth g) fun u v w => ?_
  have hT_vec : ∀ x y z : Fin 7 → ℂ,
      (∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8,
        ((B7_int.map (Int.cast : ℤ → ℂ)).transpose.mulVec x) i *
        ((B7_int.map (Int.cast : ℤ → ℂ)).transpose.mulVec y) j *
        ((B7_int.map (Int.cast : ℤ → ℂ)).transpose.mulVec z) k *
        (Tp1_fn i j k : ℂ)) =
      64 * dotProduct x (octCross y z):=by
    intro x y z
    have hdot_eq : dotProduct x (octCross y z) =
        ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, x a * y b * z c * (octCross_int a b c : ℂ):=by
      have hx : x = ∑ a : Fin 7, x a • Pi.single a (1 : ℂ):=by funext i;simp [Finset.sum_apply,Pi.single_apply]
      have hy : y = ∑ b : Fin 7, y b • Pi.single b (1 : ℂ):=by funext i;simp [Finset.sum_apply,Pi.single_apply]
      have hz : z = ∑ c : Fin 7, z c • Pi.single c (1 : ℂ):=by funext i;simp [Finset.sum_apply,Pi.single_apply]
      conv_lhs=>rw [hx,hy,hz]
      simp only [sum_dotProduct]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [octCross_sum_left,dotProduct_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [octCross_sum_right,dotProduct_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [octCross_smul_left, octCross_smul_right, smul_dotProduct, dotProduct_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, ← octCross_int_cast]
      ring
    rw [hdot_eq,Finset.mul_sum]
    have hmv : ∀ (w : Fin 7 → ℂ) (r : Fin 8),
        ((B7_int.map (Int.cast : ℤ → ℂ)).transpose.mulVec w) r = ∑ a : Fin 7, (B7_int a r : ℂ) * w a:=by
      intro w r;simp [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Matrix.map_apply]
    simp_rw [hmv]
    have hexp : ∀ i j k : Fin 8,
        (∑ a : Fin 7, (B7_int a i : ℂ) * x a) *
        (∑ b : Fin 7, (B7_int b j : ℂ) * y b) *
        (∑ c : Fin 7, (B7_int c k : ℂ) * z c) * (Tp1_fn i j k : ℂ) =
        ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7,
          (B7_int a i : ℂ) * x a * ((B7_int b j : ℂ) * y b) * ((B7_int c k : ℂ) * z c) * (Tp1_fn i j k : ℂ):=by
      intro i j k
      calc (∑ a : Fin 7, (B7_int a i : ℂ) * x a) * (∑ b : Fin 7, (B7_int b j : ℂ) * y b) *
             (∑ c : Fin 7, (B7_int c k : ℂ) * z c) * (Tp1_fn i j k : ℂ)
          = (∑ a : Fin 7, (B7_int a i : ℂ) * x a * (∑ b : Fin 7, (B7_int b j : ℂ) * y b)) *
             (∑ c : Fin 7, (B7_int c k : ℂ) * z c) * (Tp1_fn i j k : ℂ):=by rw [Finset.sum_mul]
        _ = (∑ a : Fin 7, (B7_int a i : ℂ) * x a * (∑ b : Fin 7, (B7_int b j : ℂ) * y b) *
             (∑ c : Fin 7, (B7_int c k : ℂ) * z c)) * (Tp1_fn i j k : ℂ):=by rw [Finset.sum_mul]
        _ = ∑ a : Fin 7, (B7_int a i : ℂ) * x a * (∑ b : Fin 7, (B7_int b j : ℂ) * y b) *
             (∑ c : Fin 7, (B7_int c k : ℂ) * z c) * (Tp1_fn i j k : ℂ):=by rw [Finset.sum_mul]
        _ = ∑ a : Fin 7, ∑ b : Fin 7, (B7_int a i : ℂ) * x a * ((B7_int b j : ℂ) * y b) *
             (∑ c : Fin 7, (B7_int c k : ℂ) * z c) * (Tp1_fn i j k : ℂ):=by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [show (B7_int a i : ℂ) * x a * (∑ b : Fin 7, (B7_int b j : ℂ) * y b) =
                ∑ b : Fin 7, (B7_int a i : ℂ) * x a * ((B7_int b j : ℂ) * y b) from Finset.mul_sum ..,
              Finset.sum_mul, Finset.sum_mul]
        _ = _:=by
            refine Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum,Finset.sum_mul]
    simp_rw [hexp]
    have hsw : ∀ (f : Fin 8 → Fin 8 → Fin 8 → Fin 7 → Fin 7 → Fin 7 → ℂ),
        (∑ i, ∑ j, ∑ k, ∑ a, ∑ b, ∑ c, f i j k a b c) =
        ∑ a, ∑ b, ∑ c, ∑ i, ∑ j, ∑ k, f i j k a b c:=by
      intro f
      have s1 : ∀ {γ₁ γ₂ γ₃ δ : Type} [Fintype γ₁] [Fintype γ₂] [Fintype γ₃] [Fintype δ]
          (g : γ₁ → γ₂ → γ₃ → δ → ℂ),
          (∑ x, ∑ y, ∑ z, ∑ t, g x y z t) = ∑ t, ∑ x, ∑ y, ∑ z, g x y z t:=by
        intro γ₁ γ₂ γ₃ δ _ _ _ _ g
        calc (∑ x, ∑ y, ∑ z, ∑ t, g x y z t)
            = ∑ x, ∑ y, ∑ t, ∑ z, g x y z t :=
              Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>Finset.sum_comm
          _ = ∑ x, ∑ t, ∑ y, ∑ z, g x y z t:=Finset.sum_congr rfl fun _ _=>Finset.sum_comm
          _ = ∑ t, ∑ x, ∑ y, ∑ z, g x y z t:=Finset.sum_comm
      calc (∑ i, ∑ j, ∑ k, ∑ a, ∑ b, ∑ c, f i j k a b c)
          = ∑ i, ∑ j, ∑ a, ∑ k, ∑ b, ∑ c, f i j k a b c :=
            Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>Finset.sum_comm
        _ = ∑ i, ∑ a, ∑ j, ∑ k, ∑ b, ∑ c, f i j k a b c :=
            Finset.sum_congr rfl fun _ _=>Finset.sum_comm
        _ = ∑ a, ∑ i, ∑ j, ∑ k, ∑ b, ∑ c, f i j k a b c:=Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ i, ∑ j, ∑ k, ∑ c, f i j k a b c:=Finset.sum_congr rfl fun _ _=>s1 _
        _ = ∑ a, ∑ b, ∑ c, ∑ i, ∑ j, ∑ k, f i j k a b c :=
            Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>s1 _
    rw [hsw]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hsum:=congr_arg (Int.cast : ℤ → ℂ) (Tp1_sum_eq_octCross a b c)
    simp only [Int.cast_sum,Int.cast_mul,Int.cast_ofNat] at hsum
    calc (∑ i, ∑ j, ∑ k, (B7_int a i : ℂ) * x a * ((B7_int b j : ℂ) * y b) *
            ((B7_int c k : ℂ) * z c) * (Tp1_fn i j k : ℂ))
        = x a * y b * z c * (∑ i, ∑ j, ∑ k, (B7_int a i : ℂ) * (B7_int b j : ℂ) *
            (B7_int c k : ℂ) * (Tp1_fn i j k : ℂ)):=by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _=>by ring
      _ = 64 * (x a * y b * z c * (octCross_int a b c : ℂ)):=by rw [hsum];ring
  have hint_c : ∀ x : Fin 7 → ℂ,
      (B7_int.map (Int.cast : ℤ → ℂ)).transpose.mulVec ((phiIrrSLMat g).mulVec x) =
      ((p1ActMat g).map (Int.cast : ℤ → ℂ)).mulVec ((B7_int.map (Int.cast : ℤ → ℂ)).transpose.mulVec x):=by
    intro x;rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec];congr 1
    have hint:=congr_arg (fun M : Matrix (Fin 8) (Fin 7) ℤ=>M.map (Int.cast : ℤ → ℂ)) (B7_int_p1ActMat_intertwine g)
    have hL : (B7_int.map (Int.cast : ℤ → ℂ)).transpose * (phiIrrSLMat g) =
        ((8 : ℂ)⁻¹) • ((B7_int.transpose * (B7_int * p1ActMat g * B7_int.transpose)).map (Int.cast : ℤ → ℂ)):=by
      unfold phiIrrSLMat;rw [Matrix.mul_smul];congr 1
      simp only [mat_map_mul,← Matrix.transpose_map,Matrix.mul_assoc]
    have hL_map : ((8 : ℤ) • (p1ActMat g * B7_int.transpose)).map (Int.cast : ℤ → ℂ) =
        (8 : ℂ) • (p1ActMat g * B7_int.transpose).map (Int.cast : ℤ → ℂ):=by ext i j;simp
    rw [hL, ← hint, hL_map, smul_smul, show (8 : ℂ)⁻¹ * (8 : ℂ) = 1 by norm_num, one_smul,
        ← mat_map_mul, Matrix.transpose_map]
  have h64 : (64 : ℂ) * dotProduct ((phiIrrSLMat g).mulVec u) (octCross ((phiIrrSLMat g).mulVec v) ((phiIrrSLMat g).mulVec w)) =
      (64 : ℂ) * dotProduct u (octCross v w):=by
    rw [← hT_vec,← hT_vec,hint_c u,hint_c v,hint_c w]
    let e:=Equiv.ofBijective (p1Perm g) (p1Perm_bijective g)
    have hmv : ∀ (y : Fin 8 → ℂ) (i : Fin 8),
        ((p1ActMat g).map (Int.cast : ℤ → ℂ)).mulVec y (e i) = y i:=by
      intro y i
      simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,p1ActMat,Matrix.of_apply]
      rw [Finset.sum_eq_single i]
      · simp [e]
      · intro r _ hr
        have hne : p1Perm g i ≠ p1Perm g r:=fun h=>hr (e.injective h.symm)
        simp only [e,Equiv.ofBijective_apply,hne,↓reduceIte,Int.cast_zero,zero_mul]
      · intro h';exact absurd (Finset.mem_univ _) h'
    have hreidx : ∀ f : Fin 8 → Fin 8 → Fin 8 → ℂ,
        (∑ i, ∑ j, ∑ k, f i j k) = ∑ i, ∑ j, ∑ k, f (e i) (e j) (e k):=by
      intro f
      calc (∑ i, ∑ j, ∑ k, f i j k)
          = ∑ i, ∑ j, ∑ k, f i j (e k) :=
            Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>(Equiv.sum_comp e _).symm
        _ = ∑ i, ∑ j, ∑ k, f i (e j) (e k) :=
            Finset.sum_congr rfl fun _ _=>(Equiv.sum_comp e (fun j => ∑ k, f _ j (e k))).symm
        _ = ∑ i, ∑ j, ∑ k, f (e i) (e j) (e k) :=
            (Equiv.sum_comp e (fun i => ∑ j, ∑ k, f i (e j) (e k))).symm
    rw [hreidx]
    refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>Finset.sum_congr rfl fun k _ => ?_
    rw [hmv _ i,hmv _ j,hmv _ k]
    rw [show (Tp1_fn (e i) (e j) (e k) : ℂ) = (Tp1_fn i j k : ℂ) by exact_mod_cast p1Perm_pres_Tp1 g i j k]
  exact mul_left_cancel₀ (by norm_num : (64 : ℂ) ≠ 0) h64
private lemma phiIrrSLMat_S : phiIrrSLMat sl27S = ((2 : ℂ)⁻¹) • (MS2_int.map (Int.cast : ℤ → ℂ)):=by
  have hval : B7_int * p1ActMat sl27S * B7_int.transpose = (4 : ℤ) • MS2_int:=by
    let ps : Fin 8 → Fin 8:=![1,0,7,4,3,6,5,2]
    have hp : ∀ j : Fin 8, p1Perm sl27S j = ps j:=by
      intro j;obtain ⟨lam, hl, heq⟩:=p1Perm_spec sl27S j
      have : ∀ (a b : Fin 8) (c : ZMod 7), c ≠ 0 → sl27S.1.mulVec (p1List a) = c • p1List b → b = ps a:=by decide
      exact this j _ lam hl heq
    have hM : p1ActMat sl27S = Matrix.of fun k j=>if k = ps j then 1 else 0:=by
      ext k j;simp [p1ActMat,hp]
    rw [hM]
    exact mat_mul3_eq_of_list B7_int (Matrix.of fun k j=>if k = ps j then 1 else 0) B7_int.transpose ((4 : ℤ) • MS2_int) (by decide)
  unfold phiIrrSLMat;rw [hval];ext i j
  simp only [Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,Int.cast_mul,Int.cast_ofNat];ring
private lemma phiIrrSLMat_T : phiIrrSLMat sl27T = ((2 : ℂ)⁻¹) • (MT2_int.map (Int.cast : ℤ → ℂ)):=by
  have hval : B7_int * p1ActMat sl27T * B7_int.transpose = (4 : ℤ) • MT2_int:=by
    let pt : Fin 8 → Fin 8:=![0,2,3,4,5,6,7,1]
    have hp : ∀ j : Fin 8, p1Perm sl27T j = pt j:=by
      intro j;obtain ⟨lam, hl, heq⟩:=p1Perm_spec sl27T j
      have : ∀ (a b : Fin 8) (c : ZMod 7), c ≠ 0 → sl27T.1.mulVec (p1List a) = c • p1List b → b = pt a:=by decide
      exact this j _ lam hl heq
    have hM : p1ActMat sl27T = Matrix.of fun k j=>if k = pt j then 1 else 0:=by
      ext k j;simp [p1ActMat,hp]
    rw [hM]
    exact mat_mul3_eq_of_list B7_int (Matrix.of fun k j=>if k = pt j then 1 else 0) B7_int.transpose ((4 : ℤ) • MT2_int) (by decide)
  unfold phiIrrSLMat;rw [hval];ext i j
  simp only [Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,Int.cast_mul,Int.cast_ofNat];ring
private lemma phiIrrSLMat_ker (g : SL27) (hg : phiIrrSLMat g = 1) : g = 1 ∨ g = -1:=by
  have hM : B7_int * p1ActMat g * B7_int.transpose = (8 : ℤ) • 1:=by
    unfold phiIrrSLMat at hg;ext i j
    have hij:=congr_fun (congr_fun hg i) j
    simp only [Matrix.smul_apply,Matrix.map_apply,Matrix.one_apply,smul_eq_mul] at hij
    have h8 : ((B7_int * p1ActMat g * B7_int.transpose) i j : ℂ) = ((8 * if i = j then (1 : ℤ) else 0) : ℂ):=by
      by_cases he : i = j
      · subst he;simp only [↓reduceIte,mul_one,Int.cast_ofNat] at hij ⊢;linear_combination 8 * hij
      · simp only [he,↓reduceIte,mul_zero,Int.cast_zero] at hij ⊢;linear_combination 8 * hij
    simpa [Matrix.one_apply] using (by exact_mod_cast h8 : (B7_int * p1ActMat g * B7_int.transpose) i j = 8 * if i = j then 1 else 0)
  have htr : (∑ j : Fin 8, (B7_int.transpose * B7_int) (p1Perm g j) j) = 56:=by
    have h1:=congr_arg Matrix.trace hM
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc] at h1
    simp only [Matrix.trace, Matrix.diag, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h1
    calc (∑ j : Fin 8, (B7_int.transpose * B7_int) (p1Perm g j) j)
        = (B7_int.transpose * B7_int * p1ActMat g).trace:=by
          simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,p1ActMat,Matrix.of_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single (p1Perm g j)]
          · simp only [↓reduceIte,mul_one,Matrix.mul_apply,Matrix.transpose_apply]
            exact Finset.sum_congr rfl fun _ _=>mul_comm _ _
          · intro r _ hr;simp [hr]
          · intro h';exact absurd (Finset.mem_univ _) h'
      _ = 56:=by
          change (∑ i : Fin 8, (B7_int.transpose * B7_int * p1ActMat g) i i) = 56
          rw [h1];norm_num
  have hfix : ∀ j : Fin 8, p1Perm g j = j:=by
    intro j;by_contra hne
    have hle : ∀ k : Fin 8, (B7_int.transpose * B7_int) (p1Perm g k) k ≤ 7:=by
      intro k;rw [B7_BTB];simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.of_apply,smul_eq_mul]
      by_cases h : p1Perm g k = k<;>simp [h]
    have hlt : (B7_int.transpose * B7_int) (p1Perm g j) j < 7:=by
      rw [B7_BTB];simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.of_apply,smul_eq_mul,hne,↓reduceIte,mul_zero,zero_sub]
      norm_num
    have hsum:=Finset.sum_lt_sum (fun k _=>hle k) ⟨j, Finset.mem_univ _, hlt⟩
    simp at hsum;omega
  obtain ⟨l0, _, e0⟩:=p1Perm_spec g 0
  obtain ⟨l1, _, e1⟩:=p1Perm_spec g 1
  obtain ⟨l2, _, e2⟩:=p1Perm_spec g 2
  rw [hfix 0] at e0;rw [hfix 1] at e1;rw [hfix 2] at e2
  have h01:=congr_fun e0 1;have h00:=congr_fun e0 0
  have h10:=congr_fun e1 0;have h11:=congr_fun e1 1
  have h20:=congr_fun e2 0;have h21:=congr_fun e2 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, p1List, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, add_zero, zero_add] at h00 h01 h10 h11 h20 h21
  have hl : l0 = l1:=by rw [h00,h10] at h20;rw [h01,h11] at h21;linear_combination h20 - h21
  have hdet : l0 * l0 = 1:=by
    have hd:=g.2;rw [Matrix.det_fin_two,h00,h01,h10,h11,← hl] at hd;simpa using hd
  have hsq : ∀ x : ZMod 7, x * x = 1 → x = 1 ∨ x = -1:=by decide
  rcases hsq l0 hdet with rfl | rfl
  · left;apply Subtype.ext;ext i j;fin_cases i<;>fin_cases j<;>simp [h00,h01,h10,h11,← hl]
  · right;apply Subtype.ext;ext i j;fin_cases i<;>fin_cases j<;>simp [h00,h01,h10,h11,← hl]
private def qrBasis : Fin 3 → Fin 8 → ZMod 2
  | ⟨0, _⟩=>![1,0,1,1,0,1,0,0]
  | ⟨1, _⟩=>![1,0,0,1,1,0,1,0]
  | ⟨2, _⟩=>![1,0,0,0,1,1,0,1]
private def qrAll1 : Fin 8 → ZMod 2:=fun _=>1
private def qrCode : Submodule (ZMod 2) (Fin 8 → ZMod 2) :=
  Submodule.span (ZMod 2) {qrBasis 0, qrBasis 1, qrBasis 2, qrAll1}
private lemma qr_pres_gen (g : SL27) (i : Fin 3) :
    (fun j : Fin 8=>qrBasis i (p1Perm g⁻¹ j)) ∈ qrCode:=by
  let K : Subgroup SL27 :=
    { carrier:={ h | ∀ v ∈ qrCode, (fun j : Fin 8=>v (p1Perm h⁻¹ j)) ∈ qrCode }
      one_mem':=fun v hv=>by simpa [p1Perm_one] using hv
      mul_mem':=fun {a b} ha hb v hv=>by
        have hcomp : (fun j : Fin 8=>v (p1Perm (a * b)⁻¹ j)) =
            (fun j : Fin 8=>(fun k=>v (p1Perm b⁻¹ k)) (p1Perm a⁻¹ j)):=by
          funext j;rw [mul_inv_rev,p1Perm_mul]
        rw [hcomp]
        exact ha (fun k=>v (p1Perm b⁻¹ k)) (hb v hv)
      inv_mem':=fun {a} ha v hv=>by
        have hmem_map : ∀ w ∈ qrCode, (fun j=>w (p1Perm a⁻¹ j)) ∈ qrCode:=ha
        let f : qrCode → qrCode:=fun w => ⟨fun j=>w.1 (p1Perm a⁻¹ j), hmem_map w.1 w.2⟩
        have hfinj : Function.Injective f:=by
          intro x y hxy;apply Subtype.ext;funext k
          obtain ⟨j, hj⟩:=(p1Perm_bijective a⁻¹).2 k
          rw [← hj];exact congr_fun (congr_arg Subtype.val hxy) j
        have hfsurj : Function.Surjective f:=Finite.injective_iff_surjective.mp hfinj
        obtain ⟨w, hw⟩:=hfsurj ⟨v, hv⟩
        have hwv : ∀ j, w.1 (p1Perm a⁻¹ j) = v j:=fun j=>congr_fun (congr_arg Subtype.val hw) j
        have heq : (fun j : Fin 8=>v (p1Perm a⁻¹⁻¹ j)) = w.1:=by
          funext j;rw [inv_inv,← hwv (p1Perm a j),← p1Perm_mul,inv_mul_cancel,p1Perm_one]
        rw [heq];exact w.2 }
  have hmem_all : ∀ h : SL27, h ∈ K:=by
    have hle : Subgroup.closure ({sl27S, sl27T} : Set SL27) ≤ K:=by
      rw [Subgroup.closure_le];intro h hh
      rcases hh with rfl | rfl
      · -- Check sl27S on qrBasis 0,1,2 and qrAll1!
        intro v hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · intro w hw
          have hps : ∀ j : Fin 8, p1Perm sl27S⁻¹ j = (![1,0,7,4,3,6,5,2] : Fin 8 → Fin 8) j:=by
            intro j;obtain ⟨lam, hl, heq⟩:=p1Perm_spec sl27S⁻¹ j
            have : ∀ (a b : Fin 8) (c : ZMod 7), c ≠ 0 → sl27S⁻¹.1.mulVec (p1List a) = c • p1List b → b = (![1,0,7,4,3,6,5,2] : Fin 8 → Fin 8) a:=by decide
            exact this j _ lam hl heq
          rcases hw with rfl | rfl | rfl | rfl
          · have : (fun j=>qrBasis 0 (p1Perm sl27S⁻¹ j)) = qrBasis 0 + qrAll1:=by
              funext j;rw [hps];revert j;decide
            rw [this];exact qrCode.add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
          · have : (fun j=>qrBasis 1 (p1Perm sl27S⁻¹ j)) = qrBasis 0 + qrBasis 1 + qrBasis 2 + qrAll1:=by
              funext j;rw [hps];revert j;decide
            rw [this];exact qrCode.add_mem (qrCode.add_mem (qrCode.add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))) (Submodule.subset_span (by simp))) (Submodule.subset_span (by simp))
          · have : (fun j=>qrBasis 2 (p1Perm sl27S⁻¹ j)) = qrBasis 2 + qrAll1:=by
              funext j;rw [hps];revert j;decide
            rw [this];exact qrCode.add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
          · change qrAll1 ∈ qrCode;exact Submodule.subset_span (by simp)
        · exact qrCode.zero_mem
        · intro x y _ _ hx hy;exact qrCode.add_mem hx hy
        · intro c x _ hx;exact qrCode.smul_mem c hx
      · -- Check sl27T on qrBasis 0,1,2 and qrAll1!
        intro v hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · intro w hw
          have hpt : ∀ j : Fin 8, p1Perm sl27T⁻¹ j = (![0,7,1,2,3,4,5,6] : Fin 8 → Fin 8) j:=by
            intro j;obtain ⟨lam, hl, heq⟩:=p1Perm_spec sl27T⁻¹ j
            have : ∀ (a b : Fin 8) (c : ZMod 7), c ≠ 0 → sl27T⁻¹.1.mulVec (p1List a) = c • p1List b → b = (![0,7,1,2,3,4,5,6] : Fin 8 → Fin 8) a:=by decide
            exact this j _ lam hl heq
          rcases hw with rfl | rfl | rfl | rfl
          · have : (fun j=>qrBasis 0 (p1Perm sl27T⁻¹ j)) = qrBasis 1:=by
              funext j;rw [hpt];revert j;decide
            rw [this];exact Submodule.subset_span (by simp)
          · have : (fun j=>qrBasis 1 (p1Perm sl27T⁻¹ j)) = qrBasis 2:=by
              funext j;rw [hpt];revert j;decide
            rw [this];exact Submodule.subset_span (by simp)
          · have : (fun j=>qrBasis 2 (p1Perm sl27T⁻¹ j)) = qrBasis 0 + qrBasis 2 + qrAll1:=by
              funext j;rw [hpt];revert j;decide
            rw [this];exact qrCode.add_mem (qrCode.add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))) (Submodule.subset_span (by simp))
          · change qrAll1 ∈ qrCode;exact Submodule.subset_span (by simp)
        · exact qrCode.zero_mem
        · intro x y _ _ hx hy;exact qrCode.add_mem hx hy
        · intro c x _ hx;exact qrCode.smul_mem c hx
    rw [sl27_gen] at hle;exact fun h=>hle (Subgroup.mem_top h)
  exact hmem_all g (qrBasis i) (Submodule.subset_span (by fin_cases i<;>simp))
private lemma qrCode_rep (v : Fin 8 → ZMod 2) (hv : v ∈ qrCode) :
    ∃! (a : Fin 3 → ZMod 2), v = (∑ i : Fin 3, a i • qrBasis i) + v 1 • qrAll1:=by
  have h1 : ∀ i : Fin 3, qrBasis i 1 = 0:=by decide
  have hall_eq : ∀ w ∈ qrCode, ∃ (a : Fin 3 → ZMod 2) (d : ZMod 2),
      w = (∑ i : Fin 3, a i • qrBasis i) + d • qrAll1:=by
    intro w hw;refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · intro x hx;rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨Pi.single 0 1, 0, by funext j;simp [Fin.sum_univ_three,Pi.single_apply]⟩
      · exact ⟨Pi.single 1 1, 0, by funext j;simp [Fin.sum_univ_three,Pi.single_apply]⟩
      · exact ⟨Pi.single 2 1, 0, by funext j;simp [Fin.sum_univ_three,Pi.single_apply]⟩
      · exact ⟨0, 1, by funext j;simp⟩
    · exact ⟨0, 0, by simp⟩
    · rintro x y _ _ ⟨ax, dx, rfl⟩ ⟨ay, dy, rfl⟩
      exact ⟨ax + ay, dx + dy, by funext j;simp [Fin.sum_univ_three,add_smul,add_mul];ring⟩
    · rintro c x _ ⟨ax, dx, rfl⟩
      exact ⟨c • ax, c * dx, by funext j;simp [Fin.sum_univ_three,mul_smul,mul_assoc];ring⟩
  obtain ⟨a, d, hvd⟩:=hall_eq v hv
  have hd : v 1 = d:=by
    have:=congr_fun hvd 1;simp [Fin.sum_univ_three,h1,qrAll1] at this;exact this
  subst hd
  refine ⟨a, hvd, fun b hb => ?_⟩
  have hdiff : ∀ i : Fin 3, a i = b i:=by
    have h0:=congr_arg (· - v 1 • qrAll1) (hb.symm.trans hvd)
    simp only [add_sub_cancel_right] at h0
    have h2:=congr_fun h0 2;have h6:=congr_fun h0 6;have h7:=congr_fun h0 7
    simp [Fin.sum_univ_three,qrBasis] at h2 h6 h7
    intro i;fin_cases i<;>[exact h2.symm;exact h6.symm;exact h7.symm]
  exact (funext hdiff).symm
private noncomputable def sl27ToMat (g : SL27) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j=>Classical.choose (qrCode_rep _ (qr_pres_gen g j)) i
private lemma sl27ToMat_spec (g : SL27) (j : Fin 3) :
    (fun r : Fin 8=>qrBasis j (p1Perm g⁻¹ r)) =
    (∑ i : Fin 3, sl27ToMat g i j • qrBasis i) + qrBasis j (p1Perm g⁻¹ 1) • qrAll1 :=
  (Classical.choose_spec (qrCode_rep _ (qr_pres_gen g j))).1
private lemma sl27ToMat_one : sl27ToMat 1 = 1:=by
  ext i j
  have h1:=(Classical.choose_spec (qrCode_rep _ (qr_pres_gen 1 j))).2 (Pi.single j 1) (by
    funext r;simp [p1Perm_one,Fin.sum_univ_three,Pi.single_apply,qrBasis,qrAll1]
    fin_cases j<;>simp)
  simpa [sl27ToMat,Matrix.one_apply,Pi.single_apply] using (congr_fun h1 i).symm
private lemma sl27ToMat_mul (g h : SL27) : sl27ToMat (g * h) = sl27ToMat g * sl27ToMat h:=by
  ext i j
  have heq : (fun r : Fin 8=>qrBasis j (p1Perm (g * h)⁻¹ r)) =
      (∑ a : Fin 3, (sl27ToMat g * sl27ToMat h) a j • qrBasis a) +
      qrBasis j (p1Perm (g * h)⁻¹ 1) • qrAll1:=by
    funext r
    have hcomp : qrBasis j (p1Perm (g * h)⁻¹ r) = qrBasis j (p1Perm h⁻¹ (p1Perm g⁻¹ r)):=by
      simp [mul_inv_rev,p1Perm_mul]
    rw [hcomp,congr_fun (sl27ToMat_spec h j) (p1Perm g⁻¹ r)]
    simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,qrAll1,mul_one]
    have hsum : (∑ k : Fin 3, sl27ToMat h k j * qrBasis k (p1Perm g⁻¹ r)) =
        (∑ a : Fin 3, (sl27ToMat g * sl27ToMat h) a j * qrBasis a r) +
        (∑ k : Fin 3, sl27ToMat h k j * qrBasis k (p1Perm g⁻¹ 1)):=by
      calc (∑ k : Fin 3, sl27ToMat h k j * qrBasis k (p1Perm g⁻¹ r))
          = ∑ k : Fin 3, sl27ToMat h k j *
            ((∑ a : Fin 3, sl27ToMat g a k * qrBasis a r) + qrBasis k (p1Perm g⁻¹ 1)) :=
            Finset.sum_congr rfl fun k _=>by
              have hk:=congr_fun (sl27ToMat_spec g k) r
              simpa [qrAll1] using congr_arg (sl27ToMat h k j * ·) hk
        _ = (∑ k, ∑ a, sl27ToMat h k j * (sl27ToMat g a k * qrBasis a r)) +
            (∑ k, sl27ToMat h k j * qrBasis k (p1Perm g⁻¹ 1)):=by
            simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
        _ = _:=by
            congr 1;rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [Matrix.mul_apply,Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _=>by ring
    have h1:=congr_fun (sl27ToMat_spec h j) (p1Perm g⁻¹ 1)
    simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,qrAll1,mul_one] at h1
    rw [show p1Perm (g * h)⁻¹ 1 = p1Perm h⁻¹ (p1Perm g⁻¹ 1) by simp [mul_inv_rev,p1Perm_mul], h1, hsum]
    ring
  have huniq:=(Classical.choose_spec (qrCode_rep _ (qr_pres_gen (g * h) j))).2
    (fun a=>(sl27ToMat g * sl27ToMat h) a j) heq
  simpa [sl27ToMat] using congr_fun huniq.symm i
private noncomputable def sl27ToGL32 : SL27 →* Matrix.GeneralLinearGroup (Fin 3) (ZMod 2) where
  toFun:=fun g =>
    ⟨sl27ToMat g, sl27ToMat g⁻¹,
     by rw [← sl27ToMat_mul,mul_inv_cancel,sl27ToMat_one],
     by rw [← sl27ToMat_mul,inv_mul_cancel,sl27ToMat_one]⟩
  map_one':=Units.ext sl27ToMat_one
  map_mul':=fun g h=>Units.ext (sl27ToMat_mul g h)
private lemma sl27ToGL32_ker (g : SL27) (hg : sl27ToGL32 g = 1) : g = 1 ∨ g = -1:=by
  have hmat : sl27ToMat g = 1:=congr_arg Units.val hg
  set b0 : ZMod 2:=qrBasis 0 (p1Perm g⁻¹ 1)
  set b1 : ZMod 2:=qrBasis 1 (p1Perm g⁻¹ 1)
  set b2 : ZMod 2:=qrBasis 2 (p1Perm g⁻¹ 1)
  have hcol : ∀ r : Fin 8,
      qrBasis 0 (p1Perm g⁻¹ r) = qrBasis 0 r + b0 ∧
      qrBasis 1 (p1Perm g⁻¹ r) = qrBasis 1 r + b1 ∧
      qrBasis 2 (p1Perm g⁻¹ r) = qrBasis 2 r + b2:=by
    intro r
    refine ⟨?_, ?_, ?_⟩
    · have:=congr_fun (sl27ToMat_spec g 0) r;rw [hmat] at this
      simpa [Fin.sum_univ_three,Matrix.one_apply,qrAll1,b0] using this
    · have:=congr_fun (sl27ToMat_spec g 1) r;rw [hmat] at this
      simpa [Fin.sum_univ_three,Matrix.one_apply,qrAll1,b1] using this
    · have:=congr_fun (sl27ToMat_spec g 2) r;rw [hmat] at this
      simpa [Fin.sum_univ_three,Matrix.one_apply,qrAll1,b2] using this
  have htp1 : ∀ a b c : Fin 8,
      Tp1_fn (p1Perm g⁻¹ a) (p1Perm g⁻¹ b) (p1Perm g⁻¹ c) = Tp1_fn a b c :=
    p1Perm_pres_Tp1 g⁻¹
  have hzero : b0 = 0 ∧ b1 = 0 ∧ b2 = 0:=by
    have hcheck : ∀ (x0 x1 x2 : ZMod 2) (p : Fin 8 → Fin 8),
        (∀ r, qrBasis 0 (p r) = qrBasis 0 r + x0 ∧ qrBasis 1 (p r) = qrBasis 1 r + x1 ∧ qrBasis 2 (p r) = qrBasis 2 r + x2) →
        (∀ a b c : Fin 8, Tp1_fn (p a) (p b) (p c) = Tp1_fn a b c) →
        x0 = 0 ∧ x1 = 0 ∧ x2 = 0:=by
      intro x0 x1 x2 p hp htp
      have hdist : ∀ u v : Fin 8, qrBasis 0 u = qrBasis 0 v → qrBasis 1 u = qrBasis 1 v → qrBasis 2 u = qrBasis 2 v → u = v:=by decide
      by_contra hne
      have : ∀ (y0 y1 y2 : ZMod 2), ¬(y0 = 0 ∧ y1 = 0 ∧ y2 = 0) →
          ∃ (q : Fin 8 → Fin 8),
            (∀ r, qrBasis 0 (q r) = qrBasis 0 r + y0 ∧ qrBasis 1 (q r) = qrBasis 1 r + y1 ∧ qrBasis 2 (q r) = qrBasis 2 r + y2) ∧
            ∃ a b c : Fin 8, Tp1_fn (q a) (q b) (q c) ≠ Tp1_fn a b c:=by
        intro y0 y1 y2 hy
        fin_cases y0<;>fin_cases y1<;>fin_cases y2
        · exact absurd ⟨rfl, rfl, rfl⟩ hy
        · exact ⟨![3,7,5,0,6,2,4,1], by decide, 0, 1, 2, by decide⟩
        · exact ⟨![5,6,3,2,7,0,1,4], by decide, 0, 1, 2, by decide⟩
        · exact ⟨![2,4,0,5,1,3,7,6], by decide, 0, 1, 3, by decide⟩
        · exact ⟨![4,2,1,6,0,7,3,5], by decide, 0, 1, 3, by decide⟩
        · exact ⟨![6,5,7,4,3,1,0,2], by decide, 0, 1, 2, by decide⟩
        · exact ⟨![7,3,6,1,5,4,2,0], by decide, 0, 1, 2, by decide⟩
        · exact ⟨![1,0,4,7,2,6,5,3], by decide, 0, 2, 3, by decide⟩
      obtain ⟨q, hq, a, b, c, hbad⟩:=this x0 x1 x2 hne
      have hpq : ∀ r, p r = q r:=fun r=>hdist (p r) (q r)
        ((hp r).1.trans (hq r).1.symm) ((hp r).2.1.trans (hq r).2.1.symm) ((hp r).2.2.trans (hq r).2.2.symm)
      exact hbad (by simpa [hpq] using htp a b c)
    exact hcheck b0 b1 b2 (p1Perm g⁻¹) hcol htp1
  have hfix : ∀ r : Fin 8, p1Perm g⁻¹ r = r:=by
    intro r
    have hdist : ∀ u v : Fin 8, qrBasis 0 u = qrBasis 0 v → qrBasis 1 u = qrBasis 1 v → qrBasis 2 u = qrBasis 2 v → u = v:=by decide
    have hr:=hcol r;rw [hzero.1,hzero.2.1,hzero.2.2] at hr
    exact hdist _ _ (by simpa using hr.1) (by simpa using hr.2.1) (by simpa using hr.2.2)
  have hfix_g : ∀ r : Fin 8, p1Perm g r = r:=fun r=>by
    have:=hfix (p1Perm g r);rw [← p1Perm_mul,inv_mul_cancel,p1Perm_one] at this;exact this.symm
  obtain ⟨l0, _, e0⟩:=p1Perm_spec g 0;obtain ⟨l1, _, e1⟩:=p1Perm_spec g 1;obtain ⟨l2, _, e2⟩:=p1Perm_spec g 2
  rw [hfix_g 0] at e0;rw [hfix_g 1] at e1;rw [hfix_g 2] at e2
  have h00:=congr_fun e0 0;have h01:=congr_fun e0 1
  have h10:=congr_fun e1 0;have h11:=congr_fun e1 1
  have h20:=congr_fun e2 0;have h21:=congr_fun e2 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, p1List, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, add_zero, zero_add] at h00 h01 h10 h11 h20 h21
  have hl : l0 = l1:=by rw [h00,h10] at h20;rw [h01,h11] at h21;linear_combination h20 - h21
  have hdet : l0 * l0 = 1:=by
    have hd:=g.2;rw [Matrix.det_fin_two,h00,h01,h10,h11,← hl] at hd;simpa using hd
  have hsq : ∀ x : ZMod 7, x * x = 1 → x = 1 ∨ x = -1:=by decide
  rcases hsq l0 hdet with rfl | rfl
  · left;apply Subtype.ext;ext i j;fin_cases i<;>fin_cases j<;>simp [h00,h01,h10,h11,← hl]
  · right;apply Subtype.ext;ext i j;fin_cases i<;>fin_cases j<;>simp [h00,h01,h10,h11,← hl]
private lemma card_SL27 : Fintype.card SL27 = 336:=by
  have : Fintype.card { M : Matrix (Fin 2) (Fin 2) (ZMod 7) // M.det = 1 } = 336:=by
    let e : { M : Matrix (Fin 2) (Fin 2) (ZMod 7) // M.det = 1 } ≃
        { t : ZMod 7 × ZMod 7 × ZMod 7 × ZMod 7 // t.1 * t.2.2.2 - t.2.1 * t.2.2.1 = 1 } :=
      { toFun:=fun M => ⟨(M.1 0 0, M.1 0 1, M.1 1 0, M.1 1 1), by simpa [Matrix.det_fin_two] using M.2⟩
        invFun:=fun t => ⟨Matrix.of ![![t.1.1,t.1.2.1], ![t.1.2.2.1,t.1.2.2.2]], by simpa [Matrix.det_fin_two] using t.2⟩
        left_inv:=fun M=>Subtype.ext (by ext i j;fin_cases i<;>fin_cases j<;>rfl)
        right_inv:=fun ⟨⟨_, _, _, _⟩, _⟩=>rfl }
    rw [Fintype.card_congr e]
    let S:=(Finset.univ : Finset (ZMod 7 × ZMod 7 × ZMod 7 × ZMod 7)).filter
      (fun t=>t.1 * t.2.2.2 - t.2.1 * t.2.2.1 = 1)
    rw [Fintype.card_subtype]
    show S.card = 336
    let e2 : { a : ZMod 7 // a ≠ 0 } × ZMod 7 × ZMod 7 ⊕
        { b : ZMod 7 // b ≠ 0 } × ZMod 7 ≃ { t : ZMod 7 × ZMod 7 × ZMod 7 × ZMod 7 // t.1 * t.2.2.2 - t.2.1 * t.2.2.1 = 1 } :=
      { toFun:=fun x=>match x with
          | Sum.inl (⟨a, ha⟩, b, c) => ⟨(a, b, c, a⁻¹ * (1 + b * c)), by field_simp [ha];ring⟩
          | Sum.inr (⟨b, hb⟩, d) => ⟨(0, b, -b⁻¹, d), by field_simp [hb];ring⟩
        invFun:=fun ⟨(a, b, c, d), hd⟩ =>
          if ha : a = 0 then
            Sum.inr (⟨b, fun hb=>by simp [ha,hb] at hd⟩, d)
          else Sum.inl (⟨a, ha⟩, b, c)
        left_inv:=fun x=>match x with
          | Sum.inl (⟨a, ha⟩, b, c)=>by simp [ha]
          | Sum.inr (⟨b, hb⟩, d)=>by simp
        right_inv:=fun ⟨(a, b, c, d), hd⟩=>by
          by_cases ha : a = 0
          · subst ha;apply Subtype.ext;dsimp only [↓reduceDIte]
            have hb : b ≠ 0:=fun hb=>by simp [hb] at hd
            have hbc : b * (-c) = 1:=by simp at hd;rw [mul_neg,hd]
            have hcb : -b⁻¹ = c:=by
              have h1 : b⁻¹ = -c:=inv_eq_of_mul_eq_one_right hbc
              rw [h1,neg_neg]
            exact Prod.ext rfl (Prod.ext rfl (Prod.ext hcb rfl))
          · apply Subtype.ext;simp only [ha,↓reduceDIte]
            have hd' : a⁻¹ * (1 + b * c) = d:=by field_simp [ha];linear_combination -hd
            exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl hd')) }
    rw [← Fintype.card_subtype]
    rw [← Fintype.card_congr e2]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, ZMod.card]
  exact this
private lemma card_GL32 : Fintype.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)) = 168:=by
  let vecOf (n : Fin 8) : Fin 3 → ZMod 2:=fun j=>((n.1 / 2 ^ j.1) % 2 : ℕ)
  let bitsOf (v : Fin 3 → ZMod 2) : Fin 8 :=
    ⟨(v 0).val + 2 * (v 1).val + 4 * (v 2).val, by
      have:=ZMod.val_lt (v 0);have:=ZMod.val_lt (v 1);have:=ZMod.val_lt (v 2);omega⟩
  have hvb : ∀ v : Fin 3 → ZMod 2, vecOf (bitsOf v) = v:=by
    intro v;funext j
    have h0:=ZMod.val_lt (v 0);have h1:=ZMod.val_lt (v 1);have h2:=ZMod.val_lt (v 2)
    have hcast : ∀ x : ZMod 2, ((x.val : ℕ) : ZMod 2) = x:=ZMod.natCast_zmod_val
    fin_cases j
    · change (((((v 0).val + 2 * (v 1).val + 4 * (v 2).val) / 1) % 2 : ℕ) : ZMod 2) = v 0
      rw [show ((v 0).val + 2 * (v 1).val + 4 * (v 2).val) / 1 % 2 = (v 0).val by omega,hcast]
    · change (((((v 0).val + 2 * (v 1).val + 4 * (v 2).val) / 2) % 2 : ℕ) : ZMod 2) = v 1
      rw [show ((v 0).val + 2 * (v 1).val + 4 * (v 2).val) / 2 % 2 = (v 1).val by omega,hcast]
    · change (((((v 0).val + 2 * (v 1).val + 4 * (v 2).val) / 4) % 2 : ℕ) : ZMod 2) = v 2
      rw [show ((v 0).val + 2 * (v 1).val + 4 * (v 2).val) / 4 % 2 = (v 2).val by omega,hcast]
  have hbv : ∀ n : Fin 8, bitsOf (vecOf n) = n:=by decide
  let matOf (t : Fin 8 × Fin 8 × Fin 8) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
    Matrix.of ![vecOf t.1,vecOf t.2.1,vecOf t.2.2]
  let e : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2) ≃ { t : Fin 8 × Fin 8 × Fin 8 // (matOf t).det ≠ 0 } :=
    { toFun:=fun g =>
        ⟨(bitsOf (g.1 0), bitsOf (g.1 1), bitsOf (g.1 2)), by
          have hround : matOf (bitsOf (g.1 0), bitsOf (g.1 1), bitsOf (g.1 2)) = g.1:=by
            ext i j;fin_cases i<;>simp [matOf,hvb]
          rw [hround];exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det g.1).mp g.isUnit)⟩
      invFun:=fun t=>Matrix.GeneralLinearGroup.mk'' (matOf t.1) (isUnit_iff_ne_zero.mpr t.2)
      left_inv:=fun g=>by apply Units.ext;ext i j;fin_cases i<;>simp [matOf,hvb]
      right_inv:=fun ⟨⟨a, b, c⟩, _⟩=>by
        apply Subtype.ext;change (bitsOf (vecOf a), bitsOf (vecOf b), bitsOf (vecOf c)) = (a, b, c)
        rw [hbv,hbv,hbv] }
  rw [Fintype.card_congr e,Fintype.card_subtype]
  have hcount : ((List.finRange 8).foldl (fun acc a =>
      acc + (List.finRange 8).foldl (fun acc2 b =>
        acc2 + (List.finRange 8).foldl (fun acc3 c =>
          acc3 + if (matOf (a, b, c)).det ≠ 0 then 1 else 0) 0) 0) 0) = 168:=by decide
  rw [← hcount]
  have hfold : ∀ (l : List (Fin 8)) (f : Fin 8 → ℕ) (init : ℕ),
      l.foldl (fun acc x=>acc + f x) init = init + (l.map f).sum:=by
    intro l f;induction l with
    | nil=>intro init;simp
    | cons x xs ih=>intro init;simp [List.foldl,ih,add_assoc]
  have hsum : ∀ (f : Fin 8 → ℕ), (∑ i : Fin 8, f i) = ((List.finRange 8).map f).sum:=by
    intro f;rw [← List.sum_toFinset (f:=f) (List.nodup_finRange 8)]
    refine Finset.sum_congr (by ext i;simp) (fun _ _=>rfl)
  rw [Finset.card_filter,Fintype.sum_prod_type,Finset.sum_congr rfl fun _ _=>Fintype.sum_prod_type _]
  rw [hfold,zero_add,← hsum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hfold,zero_add,← hsum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hfold,zero_add,← hsum]
private lemma sl27ToGL32_surjective : Function.Surjective sl27ToGL32:=by
  have hker_card : Fintype.card (sl27ToGL32.ker) = 2:=by
    have hset : (sl27ToGL32.ker : Set SL27) = {1, -1}:=by
      ext g;simp only [MonoidHom.mem_ker,Set.mem_insert_iff,Set.mem_singleton_iff]
      exact ⟨sl27ToGL32_ker g, fun h=>by
        rcases h with rfl | rfl
        · exact map_one _
        · apply Units.ext;ext i j
          have heq : (fun r : Fin 8=>qrBasis j (p1Perm (-1 : SL27)⁻¹ r)) =
              (∑ a : Fin 3, (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) a j • qrBasis a) +
              qrBasis j (p1Perm (-1 : SL27)⁻¹ 1) • qrAll1:=by
            funext r
            have hn : ∀ s : Fin 8, p1Perm (-1 : SL27)⁻¹ s = s:=fun s=>by
              rw [show (-1 : SL27)⁻¹ = -1 by decide,p1Perm_neg,p1Perm_one]
            have h1 : qrBasis j 1 = 0:=by revert j;decide
            rw [hn r,hn 1,h1,zero_smul,add_zero]
            fin_cases j<;>simp [Fin.sum_univ_three,Matrix.one_apply]
          have huniq:=(Classical.choose_spec (qrCode_rep _ (qr_pres_gen (-1 : SL27) j))).2
            (fun a=>(1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) a j) heq
          change sl27ToMat (-1 : SL27) i j = (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) i j
          exact (congr_fun huniq i).symm⟩
    have hne : (1 : SL27) ≠ -1:=by decide
    let f : Bool → sl27ToGL32.ker:=fun b =>
      if b then ⟨1, by change sl27ToGL32 1 = 1;exact map_one _⟩
      else ⟨-1, by
        have hm : (-1 : SL27) ∈ (sl27ToGL32.ker : Set SL27):=by rw [hset];right;rfl
        exact hm⟩
    have hbij : Function.Bijective f:=by
      constructor
      · intro a b hab;cases a<;>cases b<;>simp only [f,↓reduceIte,Bool.false_eq_true,Subtype.mk.injEq] at hab
        · rfl
        · exact absurd hab.symm hne
        · exact absurd hab hne
        · rfl
      · rintro ⟨g, hg⟩
        have hm : g ∈ (sl27ToGL32.ker : Set SL27):=hg
        rw [hset] at hm
        rcases hm with rfl | rfl
        · exact ⟨true, rfl⟩
        · exact ⟨false, rfl⟩
    rw [← Fintype.card_of_bijective hbij,Fintype.card_bool]
  have hquot : Fintype.card (SL27 ⧸ sl27ToGL32.ker) = 168:=by
    have h:=Subgroup.card_eq_card_quotient_mul_card_subgroup sl27ToGL32.ker
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        card_SL27, hker_card] at h
    omega
  have hbij : Function.Bijective (QuotientGroup.kerLift sl27ToGL32) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨QuotientGroup.kerLift_injective sl27ToGL32, hquot.trans card_GL32.symm⟩
  intro y
  obtain ⟨q, hq⟩:=hbij.2 y
  obtain ⟨g, rfl⟩:=QuotientGroup.mk_surjective q
  exact ⟨g, hq⟩
private noncomputable def phiSLHom : SL27 →* Matrix.GeneralLinearGroup (Fin 7) ℂ where
  toFun:=fun g => ⟨phiIrrSLMat g, phiIrrSLMat g⁻¹,
    by rw [← phiIrrSLMat_mul,mul_inv_cancel,phiIrrSLMat_one],
    by rw [← phiIrrSLMat_mul,inv_mul_cancel,phiIrrSLMat_one]⟩
  map_one':=Units.ext phiIrrSLMat_one
  map_mul':=fun g h=>Units.ext (phiIrrSLMat_mul g h)
private noncomputable def sl27QuotEquiv : (SL27 ⧸ sl27ToGL32.ker) ≃* Matrix.GeneralLinearGroup (Fin 3) (ZMod 2) :=
  MulEquiv.ofBijective (QuotientGroup.kerLift sl27ToGL32)
    ⟨QuotientGroup.kerLift_injective sl27ToGL32, fun y=>by
      obtain ⟨g, rfl⟩:=sl27ToGL32_surjective y;exact ⟨QuotientGroup.mk g, rfl⟩⟩
private noncomputable def phiIrr : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2) →* Matrix.GeneralLinearGroup (Fin 7) ℂ :=
  (QuotientGroup.lift sl27ToGL32.ker phiSLHom (fun g hg=>by
    rcases sl27ToGL32_ker g hg with rfl | rfl
    · exact map_one phiSLHom
    · exact Units.ext (by change phiIrrSLMat (-1) = 1;rw [phiIrrSLMat_neg,phiIrrSLMat_one]))).comp
    sl27QuotEquiv.symm.toMonoidHom
private lemma phiIrr_apply_sl27 (g : SL27) : (phiIrr (sl27ToGL32 g)).1 = phiIrrSLMat g:=by
  have he : sl27QuotEquiv.symm (sl27ToGL32 g) = QuotientGroup.mk g :=
    sl27QuotEquiv.symm_apply_eq.mpr rfl
  unfold phiIrr
  simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,he,QuotientGroup.lift_mk]
  rfl
private lemma phiIrr_injective : Function.Injective phiIrr:=by
  rw [injective_iff_map_eq_one]
  intro y hy
  obtain ⟨g, rfl⟩:=sl27ToGL32_surjective y
  have h1 : phiIrrSLMat g = 1:=by rw [← phiIrr_apply_sl27 g,hy];rfl
  rcases phiIrrSLMat_ker g h1 with rfl | rfl
  · exact map_one _
  · -- sl27ToGL32 (-1) = 1
    apply Units.ext;ext i j
    have heq : (fun r : Fin 8=>qrBasis j (p1Perm (-1 : SL27)⁻¹ r)) =
        (∑ a : Fin 3, (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) a j • qrBasis a) +
        qrBasis j (p1Perm (-1 : SL27)⁻¹ 1) • qrAll1:=by
      funext r
      have hn : ∀ s : Fin 8, p1Perm (-1 : SL27)⁻¹ s = s:=fun s=>by
        rw [show (-1 : SL27)⁻¹ = -1 by decide,p1Perm_neg,p1Perm_one]
      have h1' : qrBasis j 1 = 0:=by revert j;decide
      rw [hn r,hn 1,h1',zero_smul,add_zero]
      fin_cases j<;>simp [Fin.sum_univ_three,Matrix.one_apply]
    have huniq:=(Classical.choose_spec (qrCode_rep _ (qr_pres_gen (-1 : SL27) j))).2
      (fun a=>(1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) a j) heq
    change sl27ToMat (-1 : SL27) i j = (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) i j
    exact (congr_fun huniq i).symm
private lemma phiIrr_isG2 (y : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)) : IsG2 (phiIrr y).1:=by
  obtain ⟨g, rfl⟩:=sl27ToGL32_surjective y;rw [phiIrr_apply_sl27];exact phiIrrSLMat_isG2 g
private lemma phiIrr_real (y : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)) (i j : Fin 7) :
    starRingEnd ℂ ((phiIrr y).1 i j) = (phiIrr y).1 i j:=by
  obtain ⟨g, rfl⟩:=sl27ToGL32_surjective y;rw [phiIrr_apply_sl27];exact phiIrrSLMat_real g i j
private lemma phiIrr_orth (y : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)) :
    (phiIrr y).1.transpose * (phiIrr y).1 = 1:=by
  obtain ⟨g, rfl⟩:=sl27ToGL32_surjective y;rw [phiIrr_apply_sl27];exact phiIrrSLMat_orth g
private lemma phiIrr_isIrreducibleOn : IsIrreducibleOn (Set.range fun g=>(phiIrr g).1):=by
  refine isIrreducible_of_comm_scalar _
    (by rintro _ ⟨g, rfl⟩;exact phiIrr_real g)
    (by rintro _ ⟨g, rfl⟩;exact phiIrr_orth g)
    fun P hP => ?_
  let MS : Matrix (Fin 7) (Fin 7) ℂ:=((2 : ℂ)⁻¹) • (MS2_int.map (Int.cast : ℤ → ℂ))
  let MT : Matrix (Fin 7) (Fin 7) ℂ:=((2 : ℂ)⁻¹) • (MT2_int.map (Int.cast : ℤ → ℂ))
  have hMS : MS * P = P * MS:=by
    have h:=hP _ ⟨sl27ToGL32 sl27S, rfl⟩
    dsimp only at h
    rw [phiIrr_apply_sl27,phiIrrSLMat_S] at h;exact h
  have hMT : MT * P = P * MT:=by
    have h:=hP _ ⟨sl27ToGL32 sl27T, rfl⟩
    dsimp only at h
    rw [phiIrr_apply_sl27,phiIrrSLMat_T] at h;exact h
  have hMTpow : ∀ k : ℕ, MT ^ k * P = P * MT ^ k:=by
    intro k;induction k with
    | zero=>simp
    | succ k ih=>rw [pow_succ,Matrix.mul_assoc,hMT,← Matrix.mul_assoc,ih,Matrix.mul_assoc]
  have hMTpow_eq : ∀ k : Fin 7, ((2 : ℂ)⁻¹) • (MTpow2_int k).map (Int.cast : ℤ → ℂ) = MT ^ k.1:=by
    have h0 : MTpow2_int 0 = (2 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ):=by decide
    have hs : ∀ k : Fin 6, MTpow2_int ⟨k.1, by omega⟩ * MT2_int = (2 : ℤ) • MTpow2_int ⟨k.1 + 1, by omega⟩:=by
      intro k;fin_cases k
      · exact mat_mul_eq_of_list _ _ _ (by decide)
      · exact mat_mul_eq_of_list _ _ _ (by decide)
      · exact mat_mul_eq_of_list _ _ _ (by decide)
      · exact mat_mul_eq_of_list _ _ _ (by decide)
      · exact mat_mul_eq_of_list _ _ _ (by decide)
      · exact mat_mul_eq_of_list _ _ _ (by decide)
    intro k
    have hind : ∀ (n : ℕ) (hn : n < 7), ((2 : ℂ)⁻¹) • (MTpow2_int ⟨n, hn⟩).map (Int.cast : ℤ → ℂ) = MT ^ n:=by
      intro n;induction n with
      | zero =>
        intro hn;simp only [pow_zero];change ((2 : ℂ)⁻¹) • (MTpow2_int 0).map (Int.cast : ℤ → ℂ) = 1
        rw [h0];ext i j
        simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul,
          Int.cast_mul, Int.cast_ofNat, Int.cast_ite, Int.cast_one, Int.cast_zero]
        by_cases h : i = j<;>simp [h]<;>norm_num
      | succ n ih =>
        intro hn
        rw [pow_succ,← ih (by omega)]
        have hstep:=congr_arg (fun M : Matrix (Fin 7) (Fin 7) ℤ=>M.map (Int.cast : ℤ → ℂ)) (hs ⟨n, by omega⟩)
        change ((2 : ℂ)⁻¹) • (MTpow2_int ⟨n + 1, hn⟩).map (Int.cast : ℤ → ℂ) =
          (((2 : ℂ)⁻¹) • (MTpow2_int ⟨n, by omega⟩).map (Int.cast : ℤ → ℂ)) * (((2 : ℂ)⁻¹) • (MT2_int.map (Int.cast : ℤ → ℂ)))
        rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mat_map_mul,hstep]
        ext i j;simp only [Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,Int.cast_mul,Int.cast_ofNat];ring
    exact hind k.1 k.2
  let C : Matrix (Fin 7) (Fin 7) ℂ:=((2 : ℂ)⁻¹) • (Ccyc7_2_int.map (Int.cast : ℤ → ℂ))
  have hC_col : ∀ k : Fin 7, C.mulVec (Pi.single k 1) = (MT ^ k.1).mulVec (Pi.single 0 1):=by
    have hmatch : ∀ k i : Fin 7, Ccyc7_2_int i k = MTpow2_int k i 0:=by decide
    intro k;rw [← hMTpow_eq k];funext i
    simp only [C,Matrix.mulVec,dotProduct,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,Pi.single_apply]
    rw [Finset.sum_eq_single k (fun b _ hb=>by simp [hb]) (fun h=>absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single (0 : Fin 7) (fun b _ hb=>by simp [hb]) (fun h=>absurd (Finset.mem_univ _) h)]
    simp [hmatch k i]
  have hC_mul_inv : C * (((2 : ℂ)⁻¹) • (Ccyc7_inv_4_int.map (Int.cast : ℤ → ℂ))) = 1:=by
    have h : Ccyc7_2_int * Ccyc7_inv_4_int = (4 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ) :=
      mat_mul_eq_of_list _ _ _ (by decide)
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mat_map_mul,h]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul,
      Int.cast_mul, Int.cast_ofNat, Int.cast_ite, Int.cast_one, Int.cast_zero]
    by_cases hij : i = j<;>simp [hij]<;>norm_num
  have hC_det : IsUnit C.det:=by
    have h:=congr_arg Matrix.det hC_mul_inv
    rw [Matrix.det_mul,Matrix.det_one] at h
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h)
  let c : Fin 7 → ℂ:=C⁻¹.mulVec (P.mulVec (Pi.single 0 1))
  have hP0 : P.mulVec (Pi.single 0 1) = (∑ j : Fin 7, c j • MT ^ j.1).mulVec (Pi.single 0 1):=by
    rw [Matrix.sum_mulVec]
    have : (∑ j : Fin 7, (c j • MT ^ j.1).mulVec (Pi.single 0 1)) = C.mulVec c:=by
      have hc_eq : c = ∑ j : Fin 7, c j • Pi.single j (1 : ℂ):=by
        funext i;simp [Finset.sum_apply,Pi.single_apply,Finset.sum_ite_eq']
      conv_rhs=>rw [hc_eq]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mulVec,← hC_col j,← Matrix.mulVec_smul]
    rw [this]
    change P.mulVec (Pi.single 0 1) = C.mulVec (C⁻¹.mulVec (P.mulVec (Pi.single 0 1)))
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv C hC_det,Matrix.one_mulVec]
  have hP_eq : P = ∑ j : Fin 7, c j • MT ^ j.1:=by
    let Q := ∑ j : Fin 7, c j • MT ^ j.1
    have hmulC : P * C = Q * C:=by
      apply Matrix.ext_of_mulVec_single;intro k
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hC_col k,
          Matrix.mulVec_mulVec, ← hMTpow k.1, ← Matrix.mulVec_mulVec, hP0]
      rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
      congr 1;simp only [Q,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul]
      refine Finset.sum_congr rfl fun j _=>by rw [← pow_add,← pow_add,add_comm]
    calc P = P * (C * C⁻¹):=by rw [Matrix.mul_nonsing_inv C hC_det,Matrix.mul_one]
      _ = (P * C) * C⁻¹:=(Matrix.mul_assoc _ _ _).symm
      _ = (Q * C) * C⁻¹:=by rw [hmulC]
      _ = Q * (C * C⁻¹):=Matrix.mul_assoc _ _ _
      _ = Q:=by rw [Matrix.mul_nonsing_inv C hC_det,Matrix.mul_one]
  have hce : ∀ (i j : Fin 7) (a1 a2 a3 a4 a5 a6 : ℤ),
      ((List.finRange 6).all fun m =>
        let k : Fin 7 := ⟨m.1 + 1, by omega⟩
        let ent:=(List.finRange 7).foldl (fun acc r=>acc + MS2_int i r * MTpow2_int k r j - MTpow2_int k i r * MS2_int r j) 0
        ent == match m.1 with | 0=>a1 | 1=>a2 | 2=>a3 | 3=>a4 | 4=>a5 | _=>a6) = true →
      (a1 : ℂ) * c 1 + (a2 : ℂ) * c 2 + (a3 : ℂ) * c 3 + (a4 : ℂ) * c 4 + (a5 : ℂ) * c 5 + (a6 : ℂ) * c 6 = 0:=by
    intro i j a1 a2 a3 a4 a5 a6 hbool
    have hMS_comm : MS2_int.map (Int.cast : ℤ → ℂ) * (∑ k : Fin 7, c k • MT ^ k.1) =
        (∑ k : Fin 7, c k • MT ^ k.1) * MS2_int.map (Int.cast : ℤ → ℂ):=by
      have h : MS * (∑ k : Fin 7, c k • MT ^ k.1) = (∑ k : Fin 7, c k • MT ^ k.1) * MS:=by rwa [← hP_eq]
      rw [show MS = ((2 : ℂ)⁻¹) • (MS2_int.map (Int.cast : ℤ → ℂ)) from rfl,
          Matrix.smul_mul, Matrix.mul_smul] at h
      exact smul_right_injective _ (by norm_num : (2 : ℂ)⁻¹ ≠ 0) h
    have hdiff : ((MS2_int.map (Int.cast : ℤ → ℂ) * (∑ k : Fin 7, c k • MT ^ k.1) -
        (∑ k : Fin 7, c k • MT ^ k.1) * MS2_int.map (Int.cast : ℤ → ℂ)) i j) = 0:=by
      rw [hMS_comm,sub_self];rfl
    have hent : ∀ k : Fin 7,
        (MS2_int.map (Int.cast : ℤ → ℂ) * MT ^ k.1 - MT ^ k.1 * MS2_int.map (Int.cast : ℤ → ℂ)) i j =
        ((2 : ℂ)⁻¹) * (((List.finRange 7).foldl (fun acc r=>acc + MS2_int i r * MTpow2_int k r j - MTpow2_int k i r * MS2_int r j) 0 : ℤ) : ℂ):=by
      intro k;rw [← hMTpow_eq k]
      have hfold : ∀ (l : List (Fin 7)) (f : Fin 7 → ℤ) (init : ℤ),
          l.foldl (fun acc x=>acc + f x) init = init + (l.map f).sum:=by
        intro l f;induction l with
        | nil=>intro init;simp
        | cons x xs ih=>intro init;simp [List.foldl,ih,add_assoc]
      have hfold_sub : ((List.finRange 7).foldl (fun acc r=>acc + MS2_int i r * MTpow2_int k r j - MTpow2_int k i r * MS2_int r j) 0) =
          ∑ r : Fin 7, (MS2_int i r * MTpow2_int k r j - MTpow2_int k i r * MS2_int r j):=by
        have hrew : (fun acc r=>acc + MS2_int i r * MTpow2_int k r j - MTpow2_int k i r * MS2_int r j) =
            (fun acc r=>acc + (MS2_int i r * MTpow2_int k r j - MTpow2_int k i r * MS2_int r j)):=by funext acc r;ring
        rw [hrew,hfold,zero_add]
        have:=List.sum_toFinset (f:=fun r=>MS2_int i r * MTpow2_int k r j - MTpow2_int k i r * MS2_int r j) (List.nodup_finRange 7)
        rw [← this];refine Finset.sum_congr (by ext r;simp) (fun _ _=>rfl)
      rw [hfold_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
          smul_eq_mul, smul_eq_mul, ← mul_sub, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
      congr 1;simp only [Int.cast_sum,Int.cast_sub,Int.cast_mul,Matrix.map_apply]
    have h0 : ∀ r c : Fin 7,
        ((List.finRange 7).foldl (fun acc t=>acc + MS2_int r t * MTpow2_int 0 t c - MTpow2_int 0 r t * MS2_int t c) 0) = 0:=by decide
    have hm : ∀ m : Fin 6,
        ((List.finRange 7).foldl (fun acc r=>acc + MS2_int i r * MTpow2_int ⟨m.1 + 1, by omega⟩ r j - MTpow2_int ⟨m.1 + 1, by omega⟩ i r * MS2_int r j) 0) =
        match m.1 with | 0=>a1 | 1=>a2 | 2=>a3 | 3=>a4 | 4=>a5 | _=>a6:=fun m=>by
      have h1:=(List.all_eq_true.mp hbool) m (List.mem_finRange m)
      exact beq_iff_eq.mp h1
    rw [Matrix.mul_sum,Matrix.sum_mul,← Finset.sum_sub_distrib,Matrix.sum_apply] at hdiff
    have h2 : ∑ k : Fin 7, c k * ((MS2_int.map (Int.cast : ℤ → ℂ) * MT ^ k.1 - MT ^ k.1 * MS2_int.map (Int.cast : ℤ → ℂ)) i j) = 0:=by
      simpa only [Matrix.mul_smul,Matrix.smul_mul,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,← mul_sub] using hdiff
    simp_rw [hent,Fin.sum_univ_seven] at h2
    have hm0 : ((List.finRange 7).foldl (fun acc r=>acc + MS2_int i r * MTpow2_int 1 r j - MTpow2_int 1 i r * MS2_int r j) 0) = a1:=hm 0
    have hm1 : ((List.finRange 7).foldl (fun acc r=>acc + MS2_int i r * MTpow2_int 2 r j - MTpow2_int 2 i r * MS2_int r j) 0) = a2:=hm 1
    have hm2 : ((List.finRange 7).foldl (fun acc r=>acc + MS2_int i r * MTpow2_int 3 r j - MTpow2_int 3 i r * MS2_int r j) 0) = a3:=hm 2
    have hm3 : ((List.finRange 7).foldl (fun acc r=>acc + MS2_int i r * MTpow2_int 4 r j - MTpow2_int 4 i r * MS2_int r j) 0) = a4:=hm 3
    have hm4 : ((List.finRange 7).foldl (fun acc r=>acc + MS2_int i r * MTpow2_int 5 r j - MTpow2_int 5 i r * MS2_int r j) 0) = a5:=hm 4
    have hm5 : ((List.finRange 7).foldl (fun acc r=>acc + MS2_int i r * MTpow2_int 6 r j - MTpow2_int 6 i r * MS2_int r j) 0) = a6:=hm 5
    rw [h0 i j,hm0,hm1,hm2,hm3,hm4,hm5] at h2
    simp only [Int.cast_zero,mul_zero] at h2
    linear_combination (2 : ℂ) * h2
  have e01 : (4 : ℂ) * c 3 - (4 : ℂ) * c 6 = 0:=by
    have h:=hce 0 1 0 0 4 0 0 (-4) (by decide);push_cast at h;linear_combination h
  have e02 : (-2 : ℂ) * c 1 - (2 : ℂ) * c 2 + (2 : ℂ) * c 3 - (4 : ℂ) * c 4 - (2 : ℂ) * c 6 = 0:=by
    have h:=hce 0 2 (-2) (-2) 2 (-4) 0 (-2) (by decide);push_cast at h;linear_combination h
  have e04 : (2 : ℂ) * c 1 + (2 : ℂ) * c 2 + (2 : ℂ) * c 3 - (4 : ℂ) * c 4 - (2 : ℂ) * c 6 = 0:=by
    have h:=hce 0 4 2 2 2 (-4) 0 (-2) (by decide);push_cast at h;linear_combination h
  have e10 : (4 : ℂ) * c 1 - (4 : ℂ) * c 4 = 0:=by
    have h:=hce 1 0 4 0 0 (-4) 0 0 (by decide);push_cast at h;linear_combination h
  have e11 : (-4 : ℂ) * c 3 + (4 : ℂ) * c 4 = 0:=by
    have h:=hce 1 1 0 0 (-4) 4 0 0 (by decide);push_cast at h;linear_combination h
  have e12 : (-2 : ℂ) * c 1 - (2 : ℂ) * c 2 - (2 : ℂ) * c 3 - (4 : ℂ) * c 5 + (2 : ℂ) * c 6 = 0:=by
    have h:=hce 1 2 (-2) (-2) (-2) 0 (-4) 2 (by decide);push_cast at h;linear_combination h
  have hc4 : c 4 = 0:=by linear_combination (e01 - e02 - e04) / 8
  have hc1 : c 1 = 0:=by linear_combination e10 / 4 + hc4
  have hc3 : c 3 = 0:=by linear_combination -e11 / 4 + hc4
  have hc6 : c 6 = 0:=by linear_combination -e01 / 4 + hc3
  have hc2 : c 2 = 0:=by linear_combination -e02 / 2 - hc1 + hc3 - 2 * hc4 - hc6
  have hc5 : c 5 = 0:=by linear_combination -e12 / 4 - hc1 / 2 - hc2 / 2 - hc3 / 2 + hc6 / 2
  refine ⟨c 0, ?_⟩
  rw [hP_eq,Fin.sum_univ_seven,hc1,hc2,hc3,hc4,hc5,hc6]
  simp
private def P6_7_int : Matrix (Fin 14) (Fin 14) ℤ:=Matrix.of ![
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,7,0,0,0,0,1,0,0,1,0,0,0,-2],
![0,0,5,0,1,0,0,-2,0,0,-2,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![-1,0,0,0,0,7,0,0,-2,0,0,0,2,0],
![0,0,0,0,0,0,2,0,0,2,0,0,0,3],
![0,0,-3,0,-2,0,0,4,0,0,-3,0,0,0],
![-2,0,0,0,0,0,0,0,3,0,0,0,4,0],
![0,0,0,0,0,0,2,0,0,2,0,0,0,3],
![0,0,-2,0,1,0,0,-2,0,0,5,0,0,0],
![0,0,0,0,0,0,0,0,0,0,0,0,0,0],
![-2,0,0,0,0,0,0,0,3,0,0,0,4,0],
![0,0,0,0,0,0,2,0,0,2,0,0,0,3]
]
private noncomputable def P8_mat : Matrix (Fin 14) (Fin 14) ℂ:=((7 : ℂ)⁻¹) • (P8_7_int.map (Int.cast : ℤ → ℂ))
private noncomputable def P6_mat : Matrix (Fin 14) (Fin 14) ℂ:=((7 : ℂ)⁻¹) • (P6_7_int.map (Int.cast : ℤ → ℂ))
private def T6_mat : Matrix (Fin 14) (Fin 14) ℂ:=T6_int.map (Int.cast : ℤ → ℂ)
private noncomputable def AdS_mat : Matrix (Fin 14) (Fin 14) ℂ:=((4 : ℂ)⁻¹) • (AdS4_int.map (Int.cast : ℤ → ℂ))
private noncomputable def AdT_mat : Matrix (Fin 14) (Fin 14) ℂ:=((4 : ℂ)⁻¹) • (AdT4_int.map (Int.cast : ℤ → ℂ))
private lemma g2AdMatrix_S : g2AdMatrix (phiIrrSLMat sl27S) = AdS_mat:=by
  rw [phiIrrSLMat_S]
  exact g2AdMatrix_eq_of_int (s:=2) (t:=4) (d:=1) (by norm_num) (by norm_num)
    (mat_mul_eq_of_list _ _ _ (by decide)) (by decide) (by norm_num)
private lemma g2AdMatrix_T : g2AdMatrix (phiIrrSLMat sl27T) = AdT_mat:=by
  rw [phiIrrSLMat_T]
  exact g2AdMatrix_eq_of_int (s:=2) (t:=4) (d:=1) (by norm_num) (by norm_num)
    (mat_mul_eq_of_list _ _ _ (by decide)) (by decide) (by norm_num)
private lemma P8_add_P6 : P8_mat + P6_mat = 1:=by
  ext i j;fin_cases i<;>fin_cases j <;>
    simp [P8_mat,P6_mat,P8_7_int,P6_7_int,Matrix.one_apply]<;>norm_num
private lemma P8_sq : P8_mat * P8_mat = P8_mat:=by
  have h : P8_7_int * P8_7_int = (7 : ℤ) • P8_7_int:=mat_mul_eq_of_list _ _ _ (by decide)
  unfold P8_mat;rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mat_map_mul,h,← mat_map_smul,smul_smul]
  congr 1;norm_num
private lemma P6_sq : P6_mat * P6_mat = P6_mat:=by
  rw [show P6_mat = 1 - P8_mat from eq_sub_of_add_eq' P8_add_P6]
  simp [Matrix.sub_mul,Matrix.mul_sub,P8_sq]
private lemma P8_mul_P6 : P8_mat * P6_mat = 0:=by
  rw [show P6_mat = 1 - P8_mat from eq_sub_of_add_eq' P8_add_P6,Matrix.mul_sub,Matrix.mul_one,P8_sq,sub_self]
private lemma P6_mul_P8 : P6_mat * P8_mat = 0:=by
  rw [show P6_mat = 1 - P8_mat from eq_sub_of_add_eq' P8_add_P6,Matrix.sub_mul,Matrix.one_mul,P8_sq,sub_self]
private lemma P8_mul_T6 : P8_mat * T6_mat = 0:=by
  have h : P8_7_int * T6_int = 0:=mat_mul_eq_of_list _ _ _ (by decide)
  unfold P8_mat T6_mat;rw [Matrix.smul_mul,mat_map_mul,h];ext i j;simp
private lemma T6_mul_P8 : T6_mat * P8_mat = 0:=by
  have h : T6_int * P8_7_int = 0:=mat_mul_eq_of_list _ _ _ (by decide)
  unfold P8_mat T6_mat;rw [Matrix.mul_smul,mat_map_mul,h];ext i j;simp
private lemma P6_mul_T6 : P6_mat * T6_mat = T6_mat:=by
  rw [show P6_mat = 1 - P8_mat from eq_sub_of_add_eq' P8_add_P6,Matrix.sub_mul,Matrix.one_mul,P8_mul_T6,sub_zero]
private lemma T6_mul_P6 : T6_mat * P6_mat = T6_mat:=by
  rw [show P6_mat = 1 - P8_mat from eq_sub_of_add_eq' P8_add_P6,Matrix.mul_sub,Matrix.mul_one,T6_mul_P8,sub_zero]
private lemma T6_sq : T6_mat * T6_mat = (-7 : ℂ) • P6_mat:=by
  have h : T6_int * T6_int = (-1 : ℤ) • P6_7_int:=mat_mul_eq_of_list _ _ _ (by decide)
  unfold T6_mat P6_mat;rw [mat_map_mul,h,← mat_map_smul,smul_smul];congr 1;norm_num
private lemma P8_comm_S : AdS_mat * P8_mat = P8_mat * AdS_mat:=by
  have h : AdS4_int * P8_7_int = P8_7_int * AdS4_int:=by have h1 : AdS4_int * P8_7_int = Matrix.of (fun i j=>(List.finRange 14).foldl (fun acc k=>acc + P8_7_int i k * AdS4_int k j) 0):=mat_mul_eq_of_list _ _ _ (by decide);rw [h1];ext i j;rw [Matrix.mul_apply,sum_eq_foldl_fin];rfl
  unfold AdS_mat P8_mat
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,mat_map_mul,mat_map_mul,h,smul_comm]
private lemma P8_comm_T : AdT_mat * P8_mat = P8_mat * AdT_mat:=by
  have h : AdT4_int * P8_7_int = P8_7_int * AdT4_int:=by have h1 : AdT4_int * P8_7_int = Matrix.of (fun i j=>(List.finRange 14).foldl (fun acc k=>acc + P8_7_int i k * AdT4_int k j) 0):=mat_mul_eq_of_list _ _ _ (by decide);rw [h1];ext i j;rw [Matrix.mul_apply,sum_eq_foldl_fin];rfl
  unfold AdT_mat P8_mat
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,mat_map_mul,mat_map_mul,h,smul_comm]
private lemma T6_comm_S : AdS_mat * T6_mat = T6_mat * AdS_mat:=by
  have h : AdS4_int * T6_int = T6_int * AdS4_int:=by have h1 : AdS4_int * T6_int = Matrix.of (fun i j=>(List.finRange 14).foldl (fun acc k=>acc + T6_int i k * AdS4_int k j) 0):=mat_mul_eq_of_list _ _ _ (by decide);rw [h1];ext i j;rw [Matrix.mul_apply,sum_eq_foldl_fin];rfl
  unfold AdS_mat T6_mat;rw [Matrix.smul_mul,Matrix.mul_smul,mat_map_mul,mat_map_mul,h]
private lemma T6_comm_T : AdT_mat * T6_mat = T6_mat * AdT_mat:=by
  have h : AdT4_int * T6_int = T6_int * AdT4_int:=by have h1 : AdT4_int * T6_int = Matrix.of (fun i j=>(List.finRange 14).foldl (fun acc k=>acc + T6_int i k * AdT4_int k j) 0):=mat_mul_eq_of_list _ _ _ (by decide);rw [h1];ext i j;rw [Matrix.mul_apply,sum_eq_foldl_fin];rfl
  unfold AdT_mat T6_mat;rw [Matrix.smul_mul,Matrix.mul_smul,mat_map_mul,mat_map_mul,h]
private lemma P6_comm_S : AdS_mat * P6_mat = P6_mat * AdS_mat:=by
  rw [show P6_mat = 1 - P8_mat from eq_sub_of_add_eq' P8_add_P6];simp [Matrix.mul_sub,Matrix.sub_mul,P8_comm_S]
private lemma P6_comm_T : AdT_mat * P6_mat = P6_mat * AdT_mat:=by
  rw [show P6_mat = 1 - P8_mat from eq_sub_of_add_eq' P8_add_P6];simp [Matrix.mul_sub,Matrix.sub_mul,P8_comm_T]
private def cyc6_mat : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j =>
    if j.1 < 5 then (if i.1 = j.1 + 1 then 1 else 0) else -1
private def AdT_B_mat : Matrix (Fin 14) (Fin 14) ℂ :=
  Matrix.of fun i j =>
    if _ : i.1 < 2 ∧ j.1 < 2 then (if i = j then 1 else 0)
    else if h : 2 ≤ i.1 ∧ i.1 < 8 ∧ 2 ≤ j.1 ∧ j.1 < 8 then cyc6_mat ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩
    else if h : 8 ≤ i.1 ∧ 8 ≤ j.1 then cyc6_mat ⟨i.1 - 8, by omega⟩ ⟨j.1 - 8, by omega⟩
    else 0
private lemma cyc6_comm_eq (A : Matrix (Fin 6) (Fin 6) ℂ) (hA : cyc6_mat * A = A * cyc6_mat) :
    A = ∑ k : Fin 6, A k 0 • cyc6_mat ^ k.1:=by
  have hcol : ∀ k : Fin 6, (cyc6_mat ^ k.1).mulVec (Pi.single 0 1) = Pi.single k 1:=by
    intro k;funext i;fin_cases k<;>fin_cases i <;>
      simp [cyc6_mat, pow_succ, pow_zero, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.one_apply, Pi.single_apply, Fin.sum_univ_six]
  have hpow : ∀ k : ℕ, cyc6_mat ^ k * A = A * cyc6_mat ^ k:=by
    intro k;induction k with
    | zero=>simp
    | succ k ih=>rw [pow_succ,Matrix.mul_assoc,hA,← Matrix.mul_assoc,ih,Matrix.mul_assoc]
  apply Matrix.ext_of_mulVec_single;intro k
  rw [← hcol k,Matrix.mulVec_mulVec,← hpow k.1,← Matrix.mulVec_mulVec,Matrix.sum_mulVec]
  have hA0 : A.mulVec (Pi.single 0 1) = ∑ r : Fin 6, A r 0 • Pi.single r (1 : ℂ):=by
    funext i;simp [Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.single_apply]
  rw [hA0,Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mulVec_smul, ← hcol r, Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec,
      ← pow_add, ← pow_add, add_comm]
private lemma comm_AdT_B_eq (Q : Matrix (Fin 14) (Fin 14) ℂ) (hQ : AdT_B_mat * Q = Q * AdT_B_mat) :
    ∃ x : Fin 28 → ℂ,
      Q = Matrix.of fun i j =>
        if h : i.1 < 2 ∧ j.1 < 2 then x ⟨i.1 * 2 + j.1, by omega⟩
        else if h : 2 ≤ i.1 ∧ i.1 < 8 ∧ 2 ≤ j.1 ∧ j.1 < 8 then
          (∑ k : Fin 6, x ⟨4 + k.1, by omega⟩ • cyc6_mat ^ k.1) ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩
        else if h : 2 ≤ i.1 ∧ i.1 < 8 ∧ 8 ≤ j.1 then
          (∑ k : Fin 6, x ⟨10 + k.1, by omega⟩ • cyc6_mat ^ k.1) ⟨i.1 - 2, by omega⟩ ⟨j.1 - 8, by omega⟩
        else if h : 8 ≤ i.1 ∧ 2 ≤ j.1 ∧ j.1 < 8 then
          (∑ k : Fin 6, x ⟨16 + k.1, by omega⟩ • cyc6_mat ^ k.1) ⟨i.1 - 8, by omega⟩ ⟨j.1 - 2, by omega⟩
        else if h : 8 ≤ i.1 ∧ 8 ≤ j.1 then
          (∑ k : Fin 6, x ⟨22 + k.1, by omega⟩ • cyc6_mat ^ k.1) ⟨i.1 - 8, by omega⟩ ⟨j.1 - 8, by omega⟩
        else 0:=by
  have hcyc_sub : ∀ (v : Fin 6 → ℂ), cyc6_mat.mulVec v = v → v = 0:=by
    intro v hv;have h0:=congr_fun hv 0;have h1:=congr_fun hv 1;have h2:=congr_fun hv 2
    have h3:=congr_fun hv 3;have h4:=congr_fun hv 4;have h5:=congr_fun hv 5
    simp [cyc6_mat,Matrix.mulVec,dotProduct,Fin.sum_univ_six] at h0 h1 h2 h3 h4 h5
    have hv5 : v 5 = 0:=by linear_combination -(h0 + h1 + h2 + h3 + h4 + h5) / 7
    have hv0 : v 0 = 0:=by linear_combination -h0 - hv5
    have hv1 : v 1 = 0:=by linear_combination -h1 + hv0 - hv5
    have hv2 : v 2 = 0:=by linear_combination -h2 + hv1 - hv5
    have hv3 : v 3 = 0:=by linear_combination -h3 + hv2 - hv5
    have hv4 : v 4 = 0:=by linear_combination -h4 + hv3 - hv5
    funext i;fin_cases i
    · exact hv0
    · exact hv1
    · exact hv2
    · exact hv3
    · exact hv4
    · exact hv5
  have hcyc_sub_T : ∀ (v : Fin 6 → ℂ), cyc6_mat.transpose.mulVec v = v → v = 0:=by
    intro v hv;have h0:=congr_fun hv 0;have h1:=congr_fun hv 1;have h2:=congr_fun hv 2
    have h3:=congr_fun hv 3;have h4:=congr_fun hv 4;have h5:=congr_fun hv 5
    simp [cyc6_mat,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Fin.sum_univ_six] at h0 h1 h2 h3 h4 h5
    have hv5 : v 5 = 0:=by linear_combination -(h5 - h0 - 2 * h1 - 3 * h2 - 4 * h3 - 5 * h4) / 7
    have hv4 : v 4 = 0:=by linear_combination -h4 + hv5
    have hv3 : v 3 = 0:=by linear_combination -h3 + hv4
    have hv2 : v 2 = 0:=by linear_combination -h2 + hv3
    have hv1 : v 1 = 0:=by linear_combination -h1 + hv2
    have hv0 : v 0 = 0:=by linear_combination -h0 + hv1
    funext i;fin_cases i
    · exact hv0
    · exact hv1
    · exact hv2
    · exact hv3
    · exact hv4
    · exact hv5
  have hsum_blk : ∀ (s0 : ℕ) (hs : s0 + 6 ≤ 14) (f : Fin 14 → ℂ),
      (∀ a : Fin 14, ¬(s0 ≤ a.1 ∧ a.1 < s0 + 6) → f a = 0) →
      (∑ a : Fin 14, f a) = ∑ k : Fin 6, f ⟨s0 + k.1, by omega⟩:=by
    intro s0 hs f hf
    let S : Finset (Fin 14):=Finset.univ.image fun k : Fin 6=>(⟨s0 + k.1, by omega⟩ : Fin 14)
    have h1 : (∑ a : Fin 14, f a) = ∑ a ∈ S, f a:=by
      symm;refine Finset.sum_subset (Finset.subset_univ S) fun a _ ha=>hf a fun ⟨hlo, hhi⟩=>ha ?_
      exact Finset.mem_image.mpr ⟨⟨a.1 - s0, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only;omega)⟩
    rw [h1, Finset.sum_image (fun a _ b _ h=>Fin.ext (by
      have:=congr_arg Fin.val h;dsimp only at this;omega))]
  have hAdT_0R : ∀ i j : Fin 14, i.1 < 2 → AdT_B_mat i j = if i = j then 1 else 0:=by
    intro i j hi;dsimp only [AdT_B_mat,Matrix.of_apply]
    by_cases hj : j.1 < 2
    · rw [dif_pos ⟨hi,hj⟩]
    · rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
      simp [show i ≠ j from fun h=>hj (h ▸ hi)]
  have hAdT_2R : ∀ (i j : Fin 14) (_ : 2 ≤ i.1) (_ : i.1 < 8), AdT_B_mat i j =
      if h : 2 ≤ j.1 ∧ j.1 < 8 then cyc6_mat ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩ else 0:=by
    intro i j hlo hhi;dsimp only [AdT_B_mat,Matrix.of_apply]
    rw [dif_neg (by omega)]
    by_cases hj : 2 ≤ j.1 ∧ j.1 < 8
    · rw [dif_pos ⟨hlo,hhi,hj.1,hj.2⟩,dif_pos hj]
    · rw [dif_neg (by omega),dif_neg (by omega),dif_neg hj]
  have hAdT_8R : ∀ i j : Fin 14, 8 ≤ i.1 → AdT_B_mat i j =
      if h : 8 ≤ j.1 then cyc6_mat ⟨i.1 - 8, by omega⟩ ⟨j.1 - 8, by omega⟩ else 0:=by
    intro i j hlo;dsimp only [AdT_B_mat,Matrix.of_apply]
    rw [dif_neg (by omega),dif_neg (by omega)]
    by_cases hj : 8 ≤ j.1
    · rw [dif_pos ⟨hlo,hj⟩,dif_pos hj]
    · rw [dif_neg (by omega),dif_neg hj]
  have hAdT_0C : ∀ i j : Fin 14, j.1 < 2 → AdT_B_mat i j = if i = j then 1 else 0:=by
    intro i j hj;dsimp only [AdT_B_mat,Matrix.of_apply]
    by_cases hi : i.1 < 2
    · rw [dif_pos ⟨hi,hj⟩]
    · rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
      simp [show i ≠ j from fun h=>hi (h ▸ hj)]
  have hAdT_2C : ∀ (i j : Fin 14) (_ : 2 ≤ j.1) (_ : j.1 < 8), AdT_B_mat i j =
      if h : 2 ≤ i.1 ∧ i.1 < 8 then cyc6_mat ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩ else 0:=by
    intro i j hlo hhi;dsimp only [AdT_B_mat,Matrix.of_apply]
    rw [dif_neg (by omega)]
    by_cases hi : 2 ≤ i.1 ∧ i.1 < 8
    · rw [dif_pos ⟨hi.1,hi.2,hlo,hhi⟩,dif_pos hi]
    · rw [dif_neg (by omega),dif_neg (by omega),dif_neg hi]
  have hAdT_8C : ∀ i j : Fin 14, 8 ≤ j.1 → AdT_B_mat i j =
      if h : 8 ≤ i.1 then cyc6_mat ⟨i.1 - 8, by omega⟩ ⟨j.1 - 8, by omega⟩ else 0:=by
    intro i j hlo;dsimp only [AdT_B_mat,Matrix.of_apply]
    rw [dif_neg (by omega),dif_neg (by omega)]
    by_cases hi : 8 ≤ i.1
    · rw [dif_pos ⟨hi,hlo⟩,dif_pos hi]
    · rw [dif_neg (by omega),dif_neg hi]
  have hblk_zero_L : ∀ (r : Fin 2) (c0 : ℕ) (hc : c0 = 2 ∨ c0 = 8),
      ∀ j : Fin 6, Q ⟨r.1, by omega⟩ ⟨c0 + j.1, by omega⟩ = 0:=by
    intro r c0 hc j
    let v : Fin 6 → ℂ:=fun k=>Q ⟨r.1, by omega⟩ ⟨c0 + k.1, by omega⟩
    have hv : cyc6_mat.transpose.mulVec v = v:=by
      funext k
      simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,v]
      have hLH : (∑ x : Fin 14, AdT_B_mat ⟨r.1, by omega⟩ x * Q x ⟨c0 + k.1, by omega⟩) =
          Q ⟨r.1, by omega⟩ ⟨c0 + k.1, by omega⟩:=by
        rw [Finset.sum_eq_single ⟨r.1,by omega⟩]
        · rw [hAdT_0R _ _ (by dsimp only;omega)];simp
        · intro x _ hx;rw [hAdT_0R _ _ (by dsimp only;omega)];simp [hx.symm]
        · intro h';exact absurd (Finset.mem_univ _) h'
      have hRH : (∑ x : Fin 14, Q ⟨r.1, by omega⟩ x * AdT_B_mat x ⟨c0 + k.1, by omega⟩) =
          ∑ a : Fin 6, cyc6_mat a k * Q ⟨r.1, by omega⟩ ⟨c0 + a.1, by omega⟩:=by
        rcases hc with rfl | rfl
        · rw [hsum_blk 2 (by omega) _ (fun x hx=>by
            rw [hAdT_2C _ _ (by dsimp only;omega) (by dsimp only;omega)];simp [hx])]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hAdT_2C _ _ (by dsimp only;omega) (by dsimp only;omega)]
          simp only [show 2 ≤ 2 + a.1 ∧ 2 + a.1 < 8 by omega,and_self,↓reduceDIte]
          rw [show (⟨2 + a.1 - 2, by omega⟩ : Fin 6) = a from Fin.ext (by dsimp only;omega),
              show (⟨2 + k.1 - 2, by omega⟩ : Fin 6) = k from Fin.ext (by dsimp only;omega), mul_comm]
        · rw [hsum_blk 8 (by omega) _ (fun x hx=>by
            rw [hAdT_8C _ _ (by dsimp only;omega)];simp [show ¬(8 ≤ x.1) by omega])]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hAdT_8C _ _ (by dsimp only;omega)]
          simp only [show 8 ≤ 8 + a.1 by omega,↓reduceDIte]
          rw [show (⟨8 + a.1 - 8, by omega⟩ : Fin 6) = a from Fin.ext (by dsimp only;omega),
              show (⟨8 + k.1 - 8, by omega⟩ : Fin 6) = k from Fin.ext (by dsimp only;omega), mul_comm]
      have hQeq:=congr_fun (congr_fun hQ ⟨r.1, by omega⟩) ⟨c0 + k.1, by omega⟩
      simp only [Matrix.mul_apply] at hQeq
      rw [hLH,hRH] at hQeq
      exact hQeq.symm
    exact congr_fun (hcyc_sub_T v hv) j
  have hblk_zero_B : ∀ (c : Fin 2) (r0 : ℕ) (hr : r0 = 2 ∨ r0 = 8),
      ∀ i : Fin 6, Q ⟨r0 + i.1, by omega⟩ ⟨c.1, by omega⟩ = 0:=by
    intro c r0 hr i
    let v : Fin 6 → ℂ:=fun k=>Q ⟨r0 + k.1, by omega⟩ ⟨c.1, by omega⟩
    have hv : cyc6_mat.mulVec v = v:=by
      funext k
      have hRH : (∑ x : Fin 14, Q ⟨r0 + k.1, by omega⟩ x * AdT_B_mat x ⟨c.1, by omega⟩) =
          Q ⟨r0 + k.1, by omega⟩ ⟨c.1, by omega⟩:=by
        rw [Finset.sum_eq_single ⟨c.1,by omega⟩]
        · rw [hAdT_0C _ _ (by dsimp only;omega)];simp
        · intro x _ hx;rw [hAdT_0C _ _ (by dsimp only;omega)];simp [hx]
        · intro h';exact absurd (Finset.mem_univ _) h'
      have hLH : (∑ x : Fin 14, AdT_B_mat ⟨r0 + k.1, by omega⟩ x * Q x ⟨c.1, by omega⟩) =
          ∑ a : Fin 6, cyc6_mat k a * Q ⟨r0 + a.1, by omega⟩ ⟨c.1, by omega⟩:=by
        rcases hr with rfl | rfl
        · rw [hsum_blk 2 (by omega) _ (fun x hx=>by
            rw [hAdT_2R _ _ (by dsimp only;omega) (by dsimp only;omega)];simp [hx])]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hAdT_2R _ _ (by dsimp only;omega) (by dsimp only;omega)]
          simp only [show 2 ≤ 2 + a.1 ∧ 2 + a.1 < 8 by omega,and_self,↓reduceDIte]
          rw [show (⟨2 + a.1 - 2, by omega⟩ : Fin 6) = a from Fin.ext (by dsimp only;omega),
              show (⟨2 + k.1 - 2, by omega⟩ : Fin 6) = k from Fin.ext (by dsimp only;omega)]
        · rw [hsum_blk 8 (by omega) _ (fun x hx=>by
            rw [hAdT_8R _ _ (by dsimp only;omega)];simp [show ¬(8 ≤ x.1) by omega])]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hAdT_8R _ _ (by dsimp only;omega)]
          simp only [show 8 ≤ 8 + a.1 by omega,↓reduceDIte]
          rw [show (⟨8 + a.1 - 8, by omega⟩ : Fin 6) = a from Fin.ext (by dsimp only;omega),
              show (⟨8 + k.1 - 8, by omega⟩ : Fin 6) = k from Fin.ext (by dsimp only;omega)]
      have hQeq:=congr_fun (congr_fun hQ ⟨r0 + k.1, by omega⟩) ⟨c.1, by omega⟩
      simp only [Matrix.mul_apply] at hQeq
      rw [hLH,hRH] at hQeq
      exact hQeq
    exact congr_fun (hcyc_sub v hv) i
  have hblk_comm : ∀ (r0 c0 : ℕ) (hr : r0 = 2 ∨ r0 = 8) (hc : c0 = 2 ∨ c0 = 8),
      let A : Matrix (Fin 6) (Fin 6) ℂ:=Matrix.of fun i j=>Q ⟨r0 + i.1, by omega⟩ ⟨c0 + j.1, by omega⟩
      cyc6_mat * A = A * cyc6_mat:=by
    intro r0 c0 hr hc A;ext i j
    have hQeq:=congr_fun (congr_fun hQ ⟨r0 + i.1, by omega⟩) ⟨c0 + j.1, by omega⟩
    simp only [Matrix.mul_apply] at hQeq ⊢
    have hLH : (∑ x : Fin 14, AdT_B_mat ⟨r0 + i.1, by omega⟩ x * Q x ⟨c0 + j.1, by omega⟩) =
        ∑ a : Fin 6, cyc6_mat i a * Q ⟨r0 + a.1, by omega⟩ ⟨c0 + j.1, by omega⟩:=by
      rcases hr with rfl | rfl
      · rw [hsum_blk 2 (by omega) _ (fun x hx=>by
          rw [hAdT_2R _ _ (by dsimp only;omega) (by dsimp only;omega)];simp [hx])]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hAdT_2R _ _ (by dsimp only;omega) (by dsimp only;omega)]
        simp only [show 2 ≤ 2 + a.1 ∧ 2 + a.1 < 8 by omega,and_self,↓reduceDIte]
        rw [show (⟨2 + i.1 - 2, by omega⟩ : Fin 6) = i from Fin.ext (by dsimp only;omega),
            show (⟨2 + a.1 - 2, by omega⟩ : Fin 6) = a from Fin.ext (by dsimp only;omega)]
      · rw [hsum_blk 8 (by omega) _ (fun x hx=>by
          rw [hAdT_8R _ _ (by dsimp only;omega)];simp [show ¬(8 ≤ x.1) by omega])]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hAdT_8R _ _ (by dsimp only;omega)]
        simp only [show 8 ≤ 8 + a.1 by omega,↓reduceDIte]
        rw [show (⟨8 + i.1 - 8, by omega⟩ : Fin 6) = i from Fin.ext (by dsimp only;omega),
            show (⟨8 + a.1 - 8, by omega⟩ : Fin 6) = a from Fin.ext (by dsimp only;omega)]
    have hRH : (∑ x : Fin 14, Q ⟨r0 + i.1, by omega⟩ x * AdT_B_mat x ⟨c0 + j.1, by omega⟩) =
        ∑ a : Fin 6, Q ⟨r0 + i.1, by omega⟩ ⟨c0 + a.1, by omega⟩ * cyc6_mat a j:=by
      rcases hc with rfl | rfl
      · rw [hsum_blk 2 (by omega) _ (fun x hx=>by
          rw [hAdT_2C _ _ (by dsimp only;omega) (by dsimp only;omega)];simp [hx])]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hAdT_2C _ _ (by dsimp only;omega) (by dsimp only;omega)]
        simp only [show 2 ≤ 2 + a.1 ∧ 2 + a.1 < 8 by omega,and_self,↓reduceDIte]
        rw [show (⟨2 + a.1 - 2, by omega⟩ : Fin 6) = a from Fin.ext (by dsimp only;omega),
            show (⟨2 + j.1 - 2, by omega⟩ : Fin 6) = j from Fin.ext (by dsimp only;omega)]
      · rw [hsum_blk 8 (by omega) _ (fun x hx=>by
          rw [hAdT_8C _ _ (by dsimp only;omega)];simp [show ¬(8 ≤ x.1) by omega])]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hAdT_8C _ _ (by dsimp only;omega)]
        simp only [show 8 ≤ 8 + a.1 by omega,↓reduceDIte]
        rw [show (⟨8 + a.1 - 8, by omega⟩ : Fin 6) = a from Fin.ext (by dsimp only;omega),
            show (⟨8 + j.1 - 8, by omega⟩ : Fin 6) = j from Fin.ext (by dsimp only;omega)]
    rw [hLH,hRH] at hQeq
    simpa only [A,Matrix.of_apply] using hQeq
  have b22:=cyc6_comm_eq _ (hblk_comm 2 2 (Or.inl rfl) (Or.inl rfl))
  have b28:=cyc6_comm_eq _ (hblk_comm 2 8 (Or.inl rfl) (Or.inr rfl))
  have b82:=cyc6_comm_eq _ (hblk_comm 8 2 (Or.inr rfl) (Or.inl rfl))
  have b88:=cyc6_comm_eq _ (hblk_comm 8 8 (Or.inr rfl) (Or.inr rfl))
  let x : Fin 28 → ℂ:=fun p =>
    if _ : p.1 = 0 then Q 0 0 else if _ : p.1 = 1 then Q 0 1 else if _ : p.1 = 2 then Q 1 0 else if _ : p.1 = 3 then Q 1 1
    else if _ : p.1 < 10 then Q ⟨2 + (p.1 - 4), by omega⟩ 2
    else if _ : p.1 < 16 then Q ⟨2 + (p.1 - 10), by omega⟩ 8
    else if _ : p.1 < 22 then Q ⟨8 + (p.1 - 16), by omega⟩ 2
    else Q ⟨8 + (p.1 - 22), by omega⟩ 8
  refine ⟨x, ?_⟩
  ext i j
  by_cases hi : i.1 < 2<;>by_cases hj : j.1 < 2
  · simp only [Matrix.of_apply,hi,hj,and_self,↓reduceDIte]
    have hi01 : i = 0 ∨ i = 1:=by omega
    have hj01 : j = 0 ∨ j = 1:=by omega
    rcases hi01 with rfl | rfl<;>rcases hj01 with rfl | rfl<;>simp [x]
  · simp only [Matrix.of_apply,hi,hj,and_false,false_and,↓reduceDIte,show ¬(2 ≤ i.1) by omega,show ¬(8 ≤ i.1) by omega]
    by_cases hj8 : j.1 < 8
    · have h:=hblk_zero_L ⟨i.1, hi⟩ 2 (Or.inl rfl) ⟨j.1 - 2, by omega⟩
      have hje : (⟨2 + (j.1 - 2), by omega⟩ : Fin 14) = j:=Fin.ext (by dsimp only;omega)
      rw [hje] at h;exact h
    · have h:=hblk_zero_L ⟨i.1, hi⟩ 8 (Or.inr rfl) ⟨j.1 - 8, by omega⟩
      have hje : (⟨8 + (j.1 - 8), by omega⟩ : Fin 14) = j:=Fin.ext (by dsimp only;omega)
      rw [hje] at h;exact h
  · simp only [Matrix.of_apply,hi,hj,and_false,false_and,↓reduceDIte,show ¬(2 ≤ j.1) by omega,show ¬(8 ≤ j.1) by omega]
    by_cases hi8 : i.1 < 8
    · have h:=hblk_zero_B ⟨j.1, hj⟩ 2 (Or.inl rfl) ⟨i.1 - 2, by omega⟩
      have hie : (⟨2 + (i.1 - 2), by omega⟩ : Fin 14) = i:=Fin.ext (by dsimp only;omega)
      rw [hie] at h;exact h
    · have h:=hblk_zero_B ⟨j.1, hj⟩ 8 (Or.inr rfl) ⟨i.1 - 8, by omega⟩
      have hie : (⟨8 + (i.1 - 8), by omega⟩ : Fin 14) = i:=Fin.ext (by dsimp only;omega)
      rw [hie] at h;exact h
  · push_neg at hi hj
    by_cases hi8 : i.1 < 8<;>by_cases hj8 : j.1 < 8
    · simp only [Matrix.of_apply,show ¬(i.1 < 2) by omega,false_and,hi,hi8,hj,hj8,and_self,↓reduceDIte]
      have:=congr_fun (congr_fun b22 ⟨i.1 - 2, by omega⟩) ⟨j.1 - 2, by omega⟩
      have hie : (⟨2 + (i.1 - 2), by omega⟩ : Fin 14) = i:=Fin.ext (by dsimp only;omega)
      have hje : (⟨2 + (j.1 - 2), by omega⟩ : Fin 14) = j:=Fin.ext (by dsimp only;omega)
      rw [show (Matrix.of fun r c : Fin 6=>Q ⟨2 + r.1, by omega⟩ ⟨2 + c.1, by omega⟩) ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩ = Q i j by simp [Matrix.of_apply,hie,hje]] at this
      rw [this];congr 1
    · simp only [Matrix.of_apply,show ¬(i.1 < 2) by omega,false_and,hi,hi8,show ¬(j.1 < 8) by omega,show 8 ≤ j.1 by omega,and_self,and_false,↓reduceDIte]
      have:=congr_fun (congr_fun b28 ⟨i.1 - 2, by omega⟩) ⟨j.1 - 8, by omega⟩
      have hie : (⟨2 + (i.1 - 2), by omega⟩ : Fin 14) = i:=Fin.ext (by dsimp only;omega)
      have hje : (⟨8 + (j.1 - 8), by omega⟩ : Fin 14) = j:=Fin.ext (by dsimp only;omega)
      rw [show (Matrix.of fun r c : Fin 6=>Q ⟨2 + r.1, by omega⟩ ⟨8 + c.1, by omega⟩) ⟨i.1 - 2, by omega⟩ ⟨j.1 - 8, by omega⟩ = Q i j by simp [Matrix.of_apply,hie,hje]] at this
      rw [this];congr 1
    · simp only [Matrix.of_apply,show ¬(i.1 < 2) by omega,false_and,show ¬(i.1 < 8) by omega,show 8 ≤ i.1 by omega,hj,hj8,and_self,and_false,↓reduceDIte]
      have:=congr_fun (congr_fun b82 ⟨i.1 - 8, by omega⟩) ⟨j.1 - 2, by omega⟩
      have hie : (⟨8 + (i.1 - 8), by omega⟩ : Fin 14) = i:=Fin.ext (by dsimp only;omega)
      have hje : (⟨2 + (j.1 - 2), by omega⟩ : Fin 14) = j:=Fin.ext (by dsimp only;omega)
      rw [show (Matrix.of fun r c : Fin 6=>Q ⟨8 + r.1, by omega⟩ ⟨2 + c.1, by omega⟩) ⟨i.1 - 8, by omega⟩ ⟨j.1 - 2, by omega⟩ = Q i j by simp [Matrix.of_apply,hie,hje]] at this
      rw [this];congr 1
    · simp only [Matrix.of_apply,show ¬(i.1 < 2) by omega,false_and,show ¬(i.1 < 8) by omega,show 8 ≤ i.1 by omega,show ¬(j.1 < 8) by omega,show 8 ≤ j.1 by omega,and_self,and_false,↓reduceDIte]
      have:=congr_fun (congr_fun b88 ⟨i.1 - 8, by omega⟩) ⟨j.1 - 8, by omega⟩
      have hie : (⟨8 + (i.1 - 8), by omega⟩ : Fin 14) = i:=Fin.ext (by dsimp only;omega)
      have hje : (⟨8 + (j.1 - 8), by omega⟩ : Fin 14) = j:=Fin.ext (by dsimp only;omega)
      rw [show (Matrix.of fun r c : Fin 6=>Q ⟨8 + r.1, by omega⟩ ⟨8 + c.1, by omega⟩) ⟨i.1 - 8, by omega⟩ ⟨j.1 - 8, by omega⟩ = Q i j by simp [Matrix.of_apply,hie,hje]] at this
      rw [this];congr 1
private lemma L25_mul_Spiv : L25_int * S_piv_int = (423864 : ℤ) • 1 :=
  mat_mul_eq_of_list _ _ _ (by decide)
private def cyc6_pow_int (k : ℕ) : Matrix (Fin 6) (Fin 6) ℤ:=Matrix.of fun i j =>
  let t:=(j.1 + k) % 7
  if t < 6 then (if i.1 = t then 1 else 0) else -1
private def Q28_int (p : Fin 28) : Matrix (Fin 14) (Fin 14) ℤ:=Matrix.of fun i j =>
  if _ : p.1 < 4 then (if i.1 * 2 + j.1 = p.1 ∧ i.1 < 2 ∧ j.1 < 2 then 1 else 0)
  else if _ : p.1 < 10 then (if h : 2 ≤ i.1 ∧ i.1 < 8 ∧ 2 ≤ j.1 ∧ j.1 < 8 then cyc6_pow_int (p.1 - 4) ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩ else 0)
  else if _ : p.1 < 16 then (if h : 2 ≤ i.1 ∧ i.1 < 8 ∧ 8 ≤ j.1 then cyc6_pow_int (p.1 - 10) ⟨i.1 - 2, by omega⟩ ⟨j.1 - 8, by omega⟩ else 0)
  else if _ : p.1 < 22 then (if h : 8 ≤ i.1 ∧ 2 ≤ j.1 ∧ j.1 < 8 then cyc6_pow_int (p.1 - 16) ⟨i.1 - 8, by omega⟩ ⟨j.1 - 2, by omega⟩ else 0)
  else (if h : 8 ≤ i.1 ∧ 8 ≤ j.1 then cyc6_pow_int (p.1 - 22) ⟨i.1 - 8, by omega⟩ ⟨j.1 - 8, by omega⟩ else 0)
private def piv25 : Fin 25 → Fin 28:=![0,1,2,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,23,24,25,27]
private def selR25 : Fin 25 → Fin 14:=![0,1,2,3,4,5,6,7,8,9,10,11,12,13,2,0,1,2,3,4,5,8,9,10,12]
private def selC25 : Fin 25 → Fin 14:=![0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,8,8,8,8,8,8,8,8,8,8]
private def comm28_int (p : Fin 28) (r c : Fin 14) : ℤ :=
  (List.finRange 14).foldl (fun acc k=>acc + (AdS_B_int r k * Q28_int p k c - Q28_int p r k * AdS_B_int k c)) 0
private lemma comm28_eq_Spiv (m k : Fin 25) :
    comm28_int (piv25 k) (selR25 m) (selC25 m) = S_piv_int m k:=by
  have h : ((List.finRange 25).all fun m=>(List.finRange 25).all fun k =>
      comm28_int (piv25 k) (selR25 m) (selC25 m) == S_piv_int m k) = true:=by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h m (List.mem_finRange m)) k (List.mem_finRange k))
private lemma comm_AdS_AdT_span (P : Matrix (Fin 14) (Fin 14) ℂ)
    (hS : AdS_mat * P = P * AdS_mat) (hT : AdT_mat * P = P * AdT_mat) :
    ∃ α β γ : ℂ, P = α • P8_mat + β • P6_mat + γ • T6_mat:=by
  let B : Matrix (Fin 14) (Fin 14) ℂ:=((28 : ℂ)⁻¹) • (BM_int.map (Int.cast : ℤ → ℂ))
  let Bi : Matrix (Fin 14) (Fin 14) ℂ:=((174 : ℂ)⁻¹) • (BMinv_int.map (Int.cast : ℤ → ℂ))
  have hBBi : B * Bi = 1:=by
    have h : BM_int * BMinv_int = (4872 : ℤ) • 1:=mat_mul_eq_of_list _ _ _ (by decide)
    show ((28 : ℂ)⁻¹ • BM_int.map (Int.cast : ℤ → ℂ)) * ((174 : ℂ)⁻¹ • BMinv_int.map (Int.cast : ℤ → ℂ)) = 1
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mat_map_mul,h,← mat_map_smul,smul_smul]
    ext i j;by_cases hij : i = j<;>simp [Matrix.one_apply,hij]<;>norm_num
  have hBiB : Bi * B = 1:=mul_eq_one_comm.mp hBBi
  have hAdT_B : Bi * AdT_mat * B = AdT_B_mat:=by
    let AdT_B_int : Matrix (Fin 14) (Fin 14) ℤ:=Matrix.of fun i j =>
      if i.1 < 2 ∧ j.1 < 2 then (if i = j then 1 else 0)
      else if 2 ≤ i.1 ∧ i.1 < 8 ∧ 2 ≤ j.1 ∧ j.1 < 8 then
        (if j.1 - 2 < 5 then (if i.1 - 2 = (j.1 - 2) + 1 then 1 else 0) else -1)
      else if 8 ≤ i.1 ∧ 8 ≤ j.1 then
        (if j.1 - 8 < 5 then (if i.1 - 8 = (j.1 - 8) + 1 then 1 else 0) else -1)
      else 0
    have h : BMinv_int * AdT4_int * BM_int = (19488 : ℤ) • AdT_B_int:=mat_mul3_eq_of_list _ _ _ _ (by decide)
    have hAdT_eq : AdT_B_int.map (Int.cast : ℤ → ℂ) = AdT_B_mat:=by
      ext i j;simp only [Matrix.map_apply,AdT_B_int,AdT_B_mat,Matrix.of_apply,cyc6_mat]
      split_ifs<;>simp_all<;>try omega
    show ((174 : ℂ)⁻¹ • BMinv_int.map (Int.cast : ℤ → ℂ)) * ((4 : ℂ)⁻¹ • AdT4_int.map (Int.cast : ℤ → ℂ)) *
      ((28 : ℂ)⁻¹ • BM_int.map (Int.cast : ℤ → ℂ)) = AdT_B_mat
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mat_map_mul,h,← mat_map_smul,hAdT_eq]
    have hsc : (28 : ℂ)⁻¹ * ((4 : ℂ)⁻¹ * (174 : ℂ)⁻¹ * ((19488 : ℤ) : ℂ)) = 1:=by norm_num
    rw [hsc,one_smul]
  have hAdS_B : Bi * AdS_mat * B = ((406 : ℂ)⁻¹) • (AdS_B_int.map (Int.cast : ℤ → ℂ)):=by
    have h : (406 : ℤ) • (BMinv_int * AdS4_int * BM_int) = (19488 : ℤ) • AdS_B_int:=by have h1 : BMinv_int * AdS4_int * BM_int = (48 : ℤ) • AdS_B_int:=mat_mul3_eq_of_list _ _ _ _ (by decide);rw [h1,smul_smul];norm_num
    have hcast : ((406 : ℂ) • (BMinv_int * AdS4_int * BM_int).map (Int.cast : ℤ → ℂ)) =
        (19488 : ℂ) • (AdS_B_int.map (Int.cast : ℤ → ℂ)):=by
      ext i j
      have hij:=congr_arg (Int.cast : ℤ → ℂ) (congr_fun (congr_fun h i) j)
      simpa [Matrix.smul_apply,Matrix.map_apply,smul_eq_mul] using hij
    show ((174 : ℂ)⁻¹ • BMinv_int.map (Int.cast : ℤ → ℂ)) * ((4 : ℂ)⁻¹ • AdS4_int.map (Int.cast : ℤ → ℂ)) *
      ((28 : ℂ)⁻¹ • BM_int.map (Int.cast : ℤ → ℂ)) = (406 : ℂ)⁻¹ • AdS_B_int.map (Int.cast : ℤ → ℂ)
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mat_map_mul]
    have h406 : (BMinv_int * AdS4_int * BM_int).map (Int.cast : ℤ → ℂ) =
        ((19488 : ℂ) / 406) • AdS_B_int.map (Int.cast : ℤ → ℂ):=by
      have:=congr_arg ((406 : ℂ)⁻¹ • ·) hcast
      simpa [smul_smul,div_eq_inv_mul] using this
    rw [h406,smul_smul];congr 1;norm_num
  let Q : Matrix (Fin 14) (Fin 14) ℂ:=Bi * P * B
  have hQT : AdT_B_mat * Q = Q * AdT_B_mat:=by
    rw [← hAdT_B];simp only [Q,Matrix.mul_assoc]
    calc Bi * (AdT_mat * (B * (Bi * (P * B)))) = Bi * (AdT_mat * (P * B)):=by rw [← Matrix.mul_assoc B Bi (P * B),hBBi,Matrix.one_mul]
      _ = Bi * ((AdT_mat * P) * B):=by rw [Matrix.mul_assoc]
      _ = Bi * ((P * AdT_mat) * B):=by rw [hT]
      _ = Bi * (P * (AdT_mat * B)):=by rw [Matrix.mul_assoc]
      _ = Bi * (P * (B * (Bi * (AdT_mat * B)))):=by rw [← Matrix.mul_assoc B Bi (AdT_mat * B),hBBi,Matrix.one_mul]
  have hQS : AdS_B_int.map (Int.cast : ℤ → ℂ) * Q = Q * AdS_B_int.map (Int.cast : ℤ → ℂ):=by
    have h1 : (Bi * AdS_mat * B) * Q = Q * (Bi * AdS_mat * B):=by
      simp only [Q,Matrix.mul_assoc]
      calc Bi * (AdS_mat * (B * (Bi * (P * B)))) = Bi * (AdS_mat * (P * B)):=by rw [← Matrix.mul_assoc B Bi (P * B),hBBi,Matrix.one_mul]
        _ = Bi * ((AdS_mat * P) * B):=by rw [Matrix.mul_assoc]
        _ = Bi * ((P * AdS_mat) * B):=by rw [hS]
        _ = Bi * (P * (AdS_mat * B)):=by rw [Matrix.mul_assoc]
        _ = Bi * (P * (B * (Bi * (AdS_mat * B)))):=by rw [← Matrix.mul_assoc B Bi (AdS_mat * B),hBBi,Matrix.one_mul]
    rw [hAdS_B,Matrix.smul_mul,Matrix.mul_smul] at h1
    exact smul_right_injective _ (by norm_num : (406 : ℂ)⁻¹ ≠ 0) h1
  obtain ⟨x, hx⟩:=comm_AdT_B_eq Q hQT
  let α : ℂ:=x 4
  let γ : ℂ:=x 26 / 2
  let β : ℂ:=x 22 - γ
  let R : Matrix (Fin 14) (Fin 14) ℂ:=Bi * (P - (α • P8_mat + β • P6_mat + γ • T6_mat)) * B
  have hRT : AdT_B_mat * R = R * AdT_B_mat:=by
    have hcomm : AdT_mat * (P - (α • P8_mat + β • P6_mat + γ • T6_mat)) =
        (P - (α • P8_mat + β • P6_mat + γ • T6_mat)) * AdT_mat:=by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, hT, P8_comm_T, P6_comm_T, T6_comm_T]
    rw [← hAdT_B];simp only [R,Matrix.mul_assoc]
    calc Bi * (AdT_mat * (B * (Bi * ((P - (α • P8_mat + β • P6_mat + γ • T6_mat)) * B))))
        = Bi * (AdT_mat * ((P - (α • P8_mat + β • P6_mat + γ • T6_mat)) * B)):=by rw [← Matrix.mul_assoc B Bi,hBBi,Matrix.one_mul]
      _ = Bi * ((AdT_mat * (P - (α • P8_mat + β • P6_mat + γ • T6_mat))) * B):=by rw [Matrix.mul_assoc]
      _ = Bi * (((P - (α • P8_mat + β • P6_mat + γ • T6_mat)) * AdT_mat) * B):=by rw [hcomm]
      _ = Bi * ((P - (α • P8_mat + β • P6_mat + γ • T6_mat)) * (AdT_mat * B)):=by rw [Matrix.mul_assoc]
      _ = Bi * ((P - (α • P8_mat + β • P6_mat + γ • T6_mat)) * (B * (Bi * (AdT_mat * B)))):=by rw [← Matrix.mul_assoc B Bi,hBBi,Matrix.one_mul]
  have hRS : AdS_B_int.map (Int.cast : ℤ → ℂ) * R = R * AdS_B_int.map (Int.cast : ℤ → ℂ):=by
    have hcomm : AdS_mat * (P - (α • P8_mat + β • P6_mat + γ • T6_mat)) =
        (P - (α • P8_mat + β • P6_mat + γ • T6_mat)) * AdS_mat:=by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, hS, P8_comm_S, P6_comm_S, T6_comm_S]
    have h1 : (Bi * AdS_mat * B) * R = R * (Bi * AdS_mat * B):=by
      simp only [R,Matrix.mul_assoc]
      calc Bi * (AdS_mat * (B * (Bi * ((P - (α • P8_mat + β • P6_mat + γ • T6_mat)) * B))))
          = Bi * (AdS_mat * ((P - (α • P8_mat + β • P6_mat + γ • T6_mat)) * B)):=by rw [← Matrix.mul_assoc B Bi,hBBi,Matrix.one_mul]
        _ = Bi * ((AdS_mat * (P - (α • P8_mat + β • P6_mat + γ • T6_mat))) * B):=by rw [Matrix.mul_assoc]
        _ = Bi * (((P - (α • P8_mat + β • P6_mat + γ • T6_mat)) * AdS_mat) * B):=by rw [hcomm]
        _ = Bi * ((P - (α • P8_mat + β • P6_mat + γ • T6_mat)) * (AdS_mat * B)):=by rw [Matrix.mul_assoc]
        _ = Bi * ((P - (α • P8_mat + β • P6_mat + γ • T6_mat)) * (B * (Bi * (AdS_mat * B)))):=by rw [← Matrix.mul_assoc B Bi,hBBi,Matrix.one_mul]
    rw [hAdS_B,Matrix.smul_mul,Matrix.mul_smul] at h1
    exact smul_right_injective _ (by norm_num : (406 : ℂ)⁻¹ ≠ 0) h1
  obtain ⟨y, hy⟩:=comm_AdT_B_eq R hRT
  have hcyc_pow : ∀ k : Fin 6, (cyc6_pow_int k.1).map (Int.cast : ℤ → ℂ) = cyc6_mat ^ k.1:=by
    intro k
    have h0 : cyc6_pow_int 0 = 1:=mat_eq_of_list _ _ (by decide)
    have h1 : (cyc6_pow_int 1).map (Int.cast : ℤ → ℂ) = cyc6_mat:=by
      ext i j;simp only [Matrix.map_apply,cyc6_pow_int,cyc6_mat,Matrix.of_apply]
      have hd : ∀ a b : Fin 6,
          (if (b.1 + 1) % 7 < 6 then (if a.1 = (b.1 + 1) % 7 then (1 : ℤ) else 0) else -1) =
          (if b.1 < 5 then (if a.1 = b.1 + 1 then 1 else 0) else -1):=by decide
      have hc:=congr_arg (Int.cast : ℤ → ℂ) (hd i j)
      simpa only [Int.cast_ite,Int.cast_one,Int.cast_zero,Int.cast_neg] using hc
    have hstep : ∀ m : ℕ, m < 5 → cyc6_pow_int m * cyc6_pow_int 1 = cyc6_pow_int (m + 1):=by
      intro m hm
      interval_cases m<;>exact mat_mul_eq_of_list _ _ _ (by decide)
    fin_cases k
    · change (cyc6_pow_int 0).map Int.cast = 1;rw [h0];ext i j;by_cases hij : i = j<;>simp [Matrix.one_apply,hij]
    · simpa using h1
    · change (cyc6_pow_int 2).map Int.cast = cyc6_mat ^ 2
      rw [← hstep 1 (by omega),← mat_map_mul,h1,sq]
    · change (cyc6_pow_int 3).map Int.cast = cyc6_mat ^ 3
      rw [← hstep 2 (by omega),← mat_map_mul,← hstep 1 (by omega),← mat_map_mul,h1,pow_succ,pow_succ,pow_one]
    · change (cyc6_pow_int 4).map Int.cast = cyc6_mat ^ 4
      rw [← hstep 3 (by omega),← mat_map_mul,← hstep 2 (by omega),← mat_map_mul,← hstep 1 (by omega),← mat_map_mul,h1]
      simp [pow_succ,Matrix.mul_assoc]
    · change (cyc6_pow_int 5).map Int.cast = cyc6_mat ^ 5
      rw [← hstep 4 (by omega),← mat_map_mul,← hstep 3 (by omega),← mat_map_mul,← hstep 2 (by omega),← mat_map_mul,← hstep 1 (by omega),← mat_map_mul,h1]
      simp [pow_succ,Matrix.mul_assoc]
  have hcyc_sum00 : ∀ v : Fin 6 → ℂ, (∑ k : Fin 6, v k • cyc6_mat ^ k.1) 0 0 = v 0:=by
    intro v;simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      have he:=congr_fun (congr_fun (hcyc_pow k) 0) 0
      simp only [Matrix.map_apply] at he;rw [← he]
      have hz : ∀ r : Fin 6, r ≠ 0 → cyc6_pow_int r.1 0 0 = 0:=by decide
      simp [hz k hk]
    · intro h';exact absurd (Finset.mem_univ _) h'
  have hcyc_sum40 : ∀ v : Fin 6 → ℂ, (∑ k : Fin 6, v k • cyc6_mat ^ k.1) 4 0 = v 4:=by
    intro v;simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    rw [Finset.sum_eq_single 4]
    · have he:=congr_fun (congr_fun (hcyc_pow 4) 4) 0
      simp only [Matrix.map_apply] at he;rw [← he]
      have ho : cyc6_pow_int 4 4 0 = 1:=by decide
      simp [ho]
    · intro k _ hk
      have he:=congr_fun (congr_fun (hcyc_pow k) 4) 0
      simp only [Matrix.map_apply] at he;rw [← he]
      have hz : ∀ r : Fin 6, r ≠ 4 → cyc6_pow_int r.1 4 0 = 0:=by decide
      simp [hz k hk]
    · intro h';exact absurd (Finset.mem_univ _) h'
  have hy_free : y 4 = 0 ∧ y 22 = 0 ∧ y 26 = 0:=by
    have hR_eq : R = Q - (α • (Bi * P8_mat * B) + β • (Bi * P6_mat * B) + γ • (Bi * T6_mat * B)):=by
      simp [R,Q,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
    let triple_int (M : Matrix (Fin 14) (Fin 14) ℤ) (r c : Fin 14) : ℤ :=
      (List.finRange 14).foldl (fun acc a =>
        acc + (List.finRange 14).foldl (fun acc2 b=>acc2 + BMinv_int r a * M a b * BM_int b c) 0) 0
    have htriple : ∀ (M : Matrix (Fin 14) (Fin 14) ℤ) (r c : Fin 14),
        ((BMinv_int.map (Int.cast : ℤ → ℂ)) * (M.map (Int.cast : ℤ → ℂ)) * (BM_int.map (Int.cast : ℤ → ℂ))) r c =
        (triple_int M r c : ℂ):=by
      intro M r c
      have hfl : ∀ (f : Fin 14 → ℤ), (List.finRange 14).foldl (fun acc k=>acc + f k) 0 = ∑ k : Fin 14, f k :=
        fun f=>(sum_eq_foldl_fin f).symm
      simp only [triple_int,hfl,Matrix.mul_apply,Matrix.map_apply,Int.cast_sum,Int.cast_mul,Finset.sum_mul]
      rw [Finset.sum_comm]
    have hP8_ent : ∀ r c, (Bi * P8_mat * B) r c = (34104 : ℂ)⁻¹ * (triple_int P8_7_int r c : ℂ):=by
      intro r c;simp only [B,Bi,P8_mat,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.smul_apply,smul_eq_mul]
      rw [htriple];ring
    have hP6_ent : ∀ r c, (Bi * P6_mat * B) r c = (34104 : ℂ)⁻¹ * (triple_int P6_7_int r c : ℂ):=by
      intro r c;simp only [B,Bi,P6_mat,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.smul_apply,smul_eq_mul]
      rw [htriple];ring
    have hT6_ent : ∀ r c, (Bi * T6_mat * B) r c = (4872 : ℂ)⁻¹ * (triple_int T6_int r c : ℂ):=by
      intro r c;simp only [B,Bi,T6_mat,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.smul_apply,smul_eq_mul]
      rw [htriple];ring
    have h22 : (Bi * P8_mat * B) 2 2 = 1 ∧ (Bi * P6_mat * B) 2 2 = 0 ∧ (Bi * T6_mat * B) 2 2 = 0:=by
      rw [hP8_ent,hP6_ent,hT6_ent]
      rw [show triple_int P8_7_int 2 2 = 34104 by decide,
          show triple_int P6_7_int 2 2 = 0 by decide,
          show triple_int T6_int 2 2 = 0 by decide]
      norm_num
    have h88 : (Bi * P8_mat * B) 8 8 = 0 ∧ (Bi * P6_mat * B) 8 8 = 1 ∧ (Bi * T6_mat * B) 8 8 = 1:=by
      rw [hP8_ent,hP6_ent,hT6_ent]
      rw [show triple_int P8_7_int 8 8 = 0 by decide,
          show triple_int P6_7_int 8 8 = 34104 by decide,
          show triple_int T6_int 8 8 = 4872 by decide]
      norm_num
    have h128 : (Bi * P8_mat * B) 12 8 = 0 ∧ (Bi * P6_mat * B) 12 8 = 0 ∧ (Bi * T6_mat * B) 12 8 = 2:=by
      rw [hP8_ent,hP6_ent,hT6_ent]
      rw [show triple_int P8_7_int 12 8 = 0 by decide,
          show triple_int P6_7_int 12 8 = 0 by decide,
          show triple_int T6_int 12 8 = 9744 by decide]
      norm_num
    have hQ4 : Q 2 2 = x 4:=by
      have h1:=congr_fun (congr_fun hx 2) 2
      simp only [Matrix.of_apply, show ¬((2 : Fin 14).1 < 2 ∧ (2 : Fin 14).1 < 2) by decide,
        show 2 ≤ (2 : Fin 14).1 ∧ (2 : Fin 14).1 < 8 ∧ 2 ≤ (2 : Fin 14).1 ∧ (2 : Fin 14).1 < 8 by decide,
        and_self, true_and, and_true, false_and, and_false, ↓reduceDIte] at h1
      exact h1.trans (hcyc_sum00 _)
    have hQ22 : Q 8 8 = x 22:=by
      have h1:=congr_fun (congr_fun hx 8) 8
      dsimp only [Matrix.of_apply] at h1
      rw [dif_neg (by decide),dif_neg (by decide),dif_neg (by decide),dif_neg (by decide),dif_pos (by decide)] at h1
      exact h1.trans (hcyc_sum00 _)
    have hQ26 : Q 12 8 = x 26:=by
      have h1:=congr_fun (congr_fun hx 12) 8
      dsimp only [Matrix.of_apply] at h1
      rw [dif_neg (by decide),dif_neg (by decide),dif_neg (by decide),dif_neg (by decide),dif_pos (by decide)] at h1
      exact h1.trans (hcyc_sum40 _)
    have hR4 : R 2 2 = y 4:=by
      have h1:=congr_fun (congr_fun hy 2) 2
      simp only [Matrix.of_apply, show ¬((2 : Fin 14).1 < 2 ∧ (2 : Fin 14).1 < 2) by decide,
        show 2 ≤ (2 : Fin 14).1 ∧ (2 : Fin 14).1 < 8 ∧ 2 ≤ (2 : Fin 14).1 ∧ (2 : Fin 14).1 < 8 by decide,
        and_self, true_and, and_true, false_and, and_false, ↓reduceDIte] at h1
      exact h1.trans (hcyc_sum00 _)
    have hR22 : R 8 8 = y 22:=by
      have h1:=congr_fun (congr_fun hy 8) 8
      dsimp only [Matrix.of_apply] at h1
      rw [dif_neg (by decide),dif_neg (by decide),dif_neg (by decide),dif_neg (by decide),dif_pos (by decide)] at h1
      exact h1.trans (hcyc_sum00 _)
    have hR26 : R 12 8 = y 26:=by
      have h1:=congr_fun (congr_fun hy 12) 8
      dsimp only [Matrix.of_apply] at h1
      rw [dif_neg (by decide),dif_neg (by decide),dif_neg (by decide),dif_neg (by decide),dif_pos (by decide)] at h1
      exact h1.trans (hcyc_sum40 _)
    refine ⟨?_, ?_, ?_⟩
    · rw [← hR4,hR_eq];simp [hQ4,h22,α]
    · rw [← hR22,hR_eq];simp [hQ22,h88,β,γ]
    · rw [← hR26,hR_eq];simp [hQ26,h128,γ]
  let piv:=piv25
  let yPiv : Fin 25 → ℂ:=fun k=>y (piv k)
  have hS_zero : (S_piv_int.map (Int.cast : ℤ → ℂ)).mulVec yPiv = 0:=by
    let selR:=selR25
    let selC:=selC25
    have hR_sum : R = ∑ p : Fin 28, y p • (Q28_int p).map (Int.cast : ℤ → ℂ):=by
      rw [hy];ext i j
      simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,Matrix.of_apply]
      have hslice : ∀ (s0 : ℕ) (hs : s0 + 6 ≤ 28) (f : Fin 28 → ℂ),
          (∀ p : Fin 28, ¬(s0 ≤ p.1 ∧ p.1 < s0 + 6) → f p = 0) →
          (∑ p : Fin 28, f p) = ∑ k : Fin 6, f ⟨s0 + k.1, by omega⟩:=by
        intro s0 hs f hf
        let S : Finset (Fin 28):=Finset.univ.image fun k : Fin 6=>(⟨s0 + k.1, by omega⟩ : Fin 28)
        have h1 : (∑ p : Fin 28, f p) = ∑ p ∈ S, f p:=by
          symm;refine Finset.sum_subset (Finset.subset_univ S) fun p _ hp=>hf p fun ⟨hlo, hhi⟩=>hp ?_
          exact Finset.mem_image.mpr ⟨⟨p.1 - s0, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only;omega)⟩
        rw [h1,Finset.sum_image (fun a _ b _ h=>Fin.ext (by have:=congr_arg Fin.val h;dsimp only at this;omega))]
      have hQ0 : ∀ p : Fin 28, Q28_int p i j = 0 → y p * (Q28_int p i j : ℂ) = 0:=by
        intro p h0;rw [h0];simp
      by_cases hi : i.1 < 2<;>by_cases hj : j.1 < 2
      · rw [dif_pos ⟨hi,hj⟩]
        symm;rw [Finset.sum_eq_single ⟨i.1 * 2 + j.1,by omega⟩]
        · have h1 : Q28_int ⟨i.1 * 2 + j.1, by omega⟩ i j = 1:=by
            dsimp only [Q28_int,Matrix.of_apply]
            rw [dif_pos (show i.1 * 2 + j.1 < 4 by omega)]
            simp [hi,hj]
          rw [h1];simp
        · intro p _ hp
          apply hQ0
          dsimp only [Q28_int,Matrix.of_apply]
          by_cases hp4 : p.1 < 4
          · rw [dif_pos hp4,if_neg (by intro ⟨heq,_,_⟩;exact hp (Fin.ext heq.symm))]
          · rw [dif_neg hp4]
            by_cases hp10 : p.1 < 10
            · rw [dif_pos hp10,dif_neg (by omega)]
            · rw [dif_neg hp10]
              by_cases hp16 : p.1 < 16
              · rw [dif_pos hp16,dif_neg (by omega)]
              · rw [dif_neg hp16]
                by_cases hp22 : p.1 < 22
                · rw [dif_pos hp22,dif_neg (by omega)]
                · rw [dif_neg hp22,dif_neg (by omega)]
        · intro h';exact absurd (Finset.mem_univ _) h'
      · rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
        symm;refine Finset.sum_eq_zero fun p _=>hQ0 p ?_
        dsimp only [Q28_int,Matrix.of_apply]
        by_cases hp4 : p.1 < 4
        · rw [dif_pos hp4,if_neg (by omega)]
        · rw [dif_neg hp4]
          by_cases hp10 : p.1 < 10
          · rw [dif_pos hp10,dif_neg (by omega)]
          · rw [dif_neg hp10]
            by_cases hp16 : p.1 < 16
            · rw [dif_pos hp16,dif_neg (by omega)]
            · rw [dif_neg hp16]
              by_cases hp22 : p.1 < 22
              · rw [dif_pos hp22,dif_neg (by omega)]
              · rw [dif_neg hp22,dif_neg (by omega)]
      · rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)]
        symm;refine Finset.sum_eq_zero fun p _=>hQ0 p ?_
        dsimp only [Q28_int,Matrix.of_apply]
        by_cases hp4 : p.1 < 4
        · rw [dif_pos hp4,if_neg (by omega)]
        · rw [dif_neg hp4]
          by_cases hp10 : p.1 < 10
          · rw [dif_pos hp10,dif_neg (by omega)]
          · rw [dif_neg hp10]
            by_cases hp16 : p.1 < 16
            · rw [dif_pos hp16,dif_neg (by omega)]
            · rw [dif_neg hp16]
              by_cases hp22 : p.1 < 22
              · rw [dif_pos hp22,dif_neg (by omega)]
              · rw [dif_neg hp22,dif_neg (by omega)]
      · push_neg at hi hj
        by_cases hi8 : i.1 < 8<;>by_cases hj8 : j.1 < 8
        · rw [dif_neg (by omega),dif_pos ⟨hi,hi8,hj,hj8⟩]
          rw [hslice 4 (by omega) _ (fun p hp=>hQ0 p (by
            dsimp only [Q28_int,Matrix.of_apply]
            by_cases hp4 : p.1 < 4
            · rw [dif_pos hp4,if_neg (by omega)]
            · rw [dif_neg hp4,dif_neg (by omega)]
              by_cases hp16 : p.1 < 16
              · rw [dif_pos hp16,dif_neg (by omega)]
              · rw [dif_neg hp16]
                by_cases hp22 : p.1 < 22
                · rw [dif_pos hp22,dif_neg (by omega)]
                · rw [dif_neg hp22,dif_neg (by omega)]))]
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          have hk:=congr_fun (congr_fun (hcyc_pow k) ⟨i.1 - 2, by omega⟩) ⟨j.1 - 2, by omega⟩
          rw [Matrix.map_apply] at hk
          dsimp only [Q28_int,Matrix.of_apply]
          rw [dif_neg (by omega),dif_pos (by omega),dif_pos ⟨hi,hi8,hj,hj8⟩]
          rw [show (4 + k.1) - 4 = k.1 by omega]
          exact hk.symm
        · rw [dif_neg (by omega),dif_neg (by omega),dif_pos ⟨hi,hi8,by omega⟩]
          rw [hslice 10 (by omega) _ (fun p hp=>hQ0 p (by
            dsimp only [Q28_int,Matrix.of_apply]
            by_cases hp4 : p.1 < 4
            · rw [dif_pos hp4,if_neg (by omega)]
            · rw [dif_neg hp4]
              by_cases hp10 : p.1 < 10
              · rw [dif_pos hp10,dif_neg (by omega)]
              · rw [dif_neg hp10,dif_neg (by omega)]
                by_cases hp22 : p.1 < 22
                · rw [dif_pos hp22,dif_neg (by omega)]
                · rw [dif_neg hp22,dif_neg (by omega)]))]
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          have hk:=congr_fun (congr_fun (hcyc_pow k) ⟨i.1 - 2, by omega⟩) ⟨j.1 - 8, by omega⟩
          rw [Matrix.map_apply] at hk
          dsimp only [Q28_int,Matrix.of_apply]
          rw [dif_neg (by omega),dif_neg (by omega),dif_pos (by omega),dif_pos ⟨hi,hi8,by omega⟩]
          rw [show (10 + k.1) - 10 = k.1 by omega]
          exact hk.symm
        · rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos ⟨by omega,hj,hj8⟩]
          rw [hslice 16 (by omega) _ (fun p hp=>hQ0 p (by
            dsimp only [Q28_int,Matrix.of_apply]
            by_cases hp4 : p.1 < 4
            · rw [dif_pos hp4,if_neg (by omega)]
            · rw [dif_neg hp4]
              by_cases hp10 : p.1 < 10
              · rw [dif_pos hp10,dif_neg (by omega)]
              · rw [dif_neg hp10]
                by_cases hp16 : p.1 < 16
                · rw [dif_pos hp16,dif_neg (by omega)]
                · rw [dif_neg hp16,dif_neg (by omega),dif_neg (by omega)]))]
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          have hk:=congr_fun (congr_fun (hcyc_pow k) ⟨i.1 - 8, by omega⟩) ⟨j.1 - 2, by omega⟩
          rw [Matrix.map_apply] at hk
          dsimp only [Q28_int,Matrix.of_apply]
          rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos (by omega),dif_pos ⟨by omega,hj,hj8⟩]
          rw [show (16 + k.1) - 16 = k.1 by omega]
          exact hk.symm
        · rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos ⟨by omega,by omega⟩]
          rw [hslice 22 (by omega) _ (fun p hp=>hQ0 p (by
            dsimp only [Q28_int,Matrix.of_apply]
            by_cases hp4 : p.1 < 4
            · rw [dif_pos hp4,if_neg (by omega)]
            · rw [dif_neg hp4]
              by_cases hp10 : p.1 < 10
              · rw [dif_pos hp10,dif_neg (by omega)]
              · rw [dif_neg hp10]
                by_cases hp16 : p.1 < 16
                · rw [dif_pos hp16,dif_neg (by omega)]
                · rw [dif_neg hp16,dif_pos (by omega),dif_neg (by omega)]))]
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          have hk:=congr_fun (congr_fun (hcyc_pow k) ⟨i.1 - 8, by omega⟩) ⟨j.1 - 8, by omega⟩
          rw [Matrix.map_apply] at hk
          dsimp only [Q28_int,Matrix.of_apply]
          rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos ⟨by omega,by omega⟩]
          rw [show (22 + k.1) - 22 = k.1 by omega]
          exact hk.symm
    let comm_int:=comm28_int
    have hcomm_eq : ∀ (m k : Fin 25), comm_int (piv k) (selR m) (selC m) = S_piv_int m k:=comm28_eq_Spiv
    funext m
    have he:=congr_fun (congr_fun hRS (selR m)) (selC m)
    have hsub : (AdS_B_int.map (Int.cast : ℤ → ℂ) * R - R * AdS_B_int.map (Int.cast : ℤ → ℂ)) (selR m) (selC m) = 0 :=
      sub_eq_zero.mpr he
    rw [hR_sum,Matrix.mul_sum,Matrix.sum_mul,← Finset.sum_sub_distrib,Matrix.sum_apply] at hsub
    have hterm : ∀ p : Fin 28,
        (AdS_B_int.map (Int.cast : ℤ → ℂ) * (y p • (Q28_int p).map (Int.cast : ℤ → ℂ)) -
         (y p • (Q28_int p).map (Int.cast : ℤ → ℂ)) * AdS_B_int.map (Int.cast : ℤ → ℂ)) (selR m) (selC m) =
        y p * (comm_int p (selR m) (selC m) : ℂ):=by
      intro p
      simp only [Matrix.sub_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.map_apply, comm_int, comm28_int, (sum_eq_foldl_fin _).symm,
        Int.cast_sum, Int.cast_sub, Int.cast_mul, Finset.mul_sum, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum,← Finset.mul_sum,← mul_sub]
    simp_rw [hterm] at hsub
    let S : Finset (Fin 28):=Finset.univ.image piv
    have hpiv_inj : Function.Injective piv:=by decide
    have hdrop : (∑ p : Fin 28, y p * (comm_int p (selR m) (selC m) : ℂ)) =
        ∑ p ∈ S, y p * (comm_int p (selR m) (selC m) : ℂ):=by
      symm;refine Finset.sum_subset (Finset.subset_univ S) fun p _ hp => ?_
      have hfree : p = 4 ∨ p = 22 ∨ p = 26:=by
        by_contra h;push Not at h
        have hex : ∀ q : Fin 28, q ≠ 4 → q ≠ 22 → q ≠ 26 → ∃ k : Fin 25, piv k = q:=by decide
        obtain ⟨k, hk⟩:=hex p h.1 h.2.1 h.2.2
        exact hp (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩)
      rcases hfree with rfl | rfl | rfl<;>simp [hy_free.1,hy_free.2.1,hy_free.2.2]
    rw [hdrop,Finset.sum_image (fun a _ b _ h=>hpiv_inj h)] at hsub
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,Pi.zero_apply,yPiv]
    rw [← hsub]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcomm_eq m k,mul_comm]
  have hyPiv0 : yPiv = 0:=by
    have hmul:=congr_arg ((L25_int.map (Int.cast : ℤ → ℂ)).mulVec) hS_zero
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_zero] at hmul
    have hLS : (L25_int.map (Int.cast : ℤ → ℂ)) * (S_piv_int.map (Int.cast : ℤ → ℂ)) =
        (423864 : ℂ) • 1:=by
      ext i j
      have hij:=congr_arg (Int.cast : ℤ → ℂ) (congr_fun (congr_fun L25_mul_Spiv i) j)
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_ofNat, Int.cast_ite, Int.cast_one, Int.cast_zero] at hij ⊢
      exact hij
    rw [hLS,Matrix.smul_mulVec,Matrix.one_mulVec] at hmul
    exact smul_eq_zero.mp hmul |>.resolve_left (by norm_num)
  have hy0 : ∀ p : Fin 28, y p = 0:=by
    intro p
    by_cases hp4 : p = 4
    · rw [hp4];exact hy_free.1
    · by_cases hp22 : p = 22
      · rw [hp22];exact hy_free.2.1
      · by_cases hp26 : p = 26
        · rw [hp26];exact hy_free.2.2
        · have hex : ∀ q : Fin 28, q ≠ 4 → q ≠ 22 → q ≠ 26 → ∃ k : Fin 25, piv k = q:=by decide
          obtain ⟨k, hk⟩:=hex p hp4 hp22 hp26
          rw [← hk];exact congr_fun hyPiv0 k
  have hR0 : R = 0:=by
    rw [hy];ext i j;simp [hy0]
  have hPsub : P - (α • P8_mat + β • P6_mat + γ • T6_mat) = 0:=by
    calc P - (α • P8_mat + β • P6_mat + γ • T6_mat)
        = (B * Bi) * (P - (α • P8_mat + β • P6_mat + γ • T6_mat)) * (B * Bi):=by rw [hBBi,Matrix.one_mul,Matrix.mul_one]
      _ = B * R * Bi:=by simp only [R,Matrix.mul_assoc]
      _ = 0:=by rw [hR0,Matrix.mul_zero,Matrix.zero_mul]
  exact ⟨α, β, γ, sub_eq_zero.mp hPsub⟩
private def br14 (u v : Fin 14 → ℂ) : Fin 14 → ℂ :=
  g2Coord (g2FromCoord u * g2FromCoord v - g2FromCoord v * g2FromCoord u)
private lemma phiIrr_isLiePrimitive : IsLiePrimitive (Set.range fun g=>(phiIrr g).1):=by
  intro L hL hLbr hLinv
  let W : Submodule ℂ (Fin 14 → ℂ) :=
    { carrier:={ v | g2FromCoord v ∈ L }
      zero_mem':=by simp [g2FromCoord,L.zero_mem]
      add_mem':=fun {u v} hu hv=>by
        show g2FromCoord (u + v) ∈ L;rw [g2FromCoord_add];exact L.add_mem hu hv
      smul_mem':=fun c {v} hv=>by
        show g2FromCoord (c • v) ∈ L;rw [g2FromCoord_smul];exact L.smul_mem c hv }
  have hWbr : ∀ u ∈ W, ∀ v ∈ W, br14 u v ∈ W:=by
    intro u hu v hv
    show g2FromCoord (g2Coord (g2FromCoord u * g2FromCoord v - g2FromCoord v * g2FromCoord u)) ∈ L
    have hmem : g2FromCoord u * g2FromCoord v - g2FromCoord v * g2FromCoord u ∈ g2LieSubmodule:=by
      intro x y
      have hX:=g2FromCoord_mem u;have hY:=g2FromCoord_mem v
      have hXY : (g2FromCoord u * g2FromCoord v).mulVec (octCross x y) =
          octCross ((g2FromCoord u * g2FromCoord v).mulVec x) y +
          octCross ((g2FromCoord u).mulVec x) ((g2FromCoord v).mulVec y) +
          octCross ((g2FromCoord v).mulVec x) ((g2FromCoord u).mulVec y) +
          octCross x ((g2FromCoord u * g2FromCoord v).mulVec y):=by
        rw [← Matrix.mulVec_mulVec, hY x y, Matrix.mulVec_add, hX, hX,
            Matrix.mulVec_mulVec, Matrix.mulVec_mulVec];abel
      have hYX : (g2FromCoord v * g2FromCoord u).mulVec (octCross x y) =
          octCross ((g2FromCoord v * g2FromCoord u).mulVec x) y +
          octCross ((g2FromCoord v).mulVec x) ((g2FromCoord u).mulVec y) +
          octCross ((g2FromCoord u).mulVec x) ((g2FromCoord v).mulVec y) +
          octCross x ((g2FromCoord v * g2FromCoord u).mulVec y):=by
        rw [← Matrix.mulVec_mulVec, hX x y, Matrix.mulVec_add, hY, hY,
            Matrix.mulVec_mulVec, Matrix.mulVec_mulVec];abel
      rw [Matrix.sub_mulVec,hXY,hYX,Matrix.sub_mulVec,Matrix.sub_mulVec]
      have hsubL : ∀ a b c : Fin 7 → ℂ, octCross (a - b) c = octCross a c - octCross b c:=by
        intro a b c;funext i;fin_cases i<;>simp [octCross]<;>ring
      have hsubR : ∀ a b c : Fin 7 → ℂ, octCross a (b - c) = octCross a b - octCross a c:=by
        intro a b c;funext i;fin_cases i<;>simp [octCross]<;>ring
      rw [hsubL,hsubR];abel
    rw [g2FromCoord_g2Coord hmem]
    exact hLbr _ hu _ hv
  have hWinv : ∀ g, ∀ v ∈ W, (g2AdMatrix (phiIrr g).1).mulVec v ∈ W:=by
    intro g v hv
    show g2FromCoord ((g2AdMatrix (phiIrr g).1).mulVec v) ∈ L
    have hv' : v = g2Coord (g2FromCoord v):=(g2Coord_g2FromCoord v).symm
    rw [hv', g2AdMatrix_mulVec (phiIrr_isG2 g) (g2FromCoord_mem v),
        g2FromCoord_g2Coord (conj_mem_g2 (phiIrr_isG2 g) (g2FromCoord_mem v))]
    exact hLinv _ ⟨g, rfl⟩ _ hv
  obtain ⟨P, hP_idem, hP_mem, hP_fix, hP_comm⟩:=exists_herm_proj G_frob G_frob_herm G_frob_pos W
  have hPS : AdS_mat * P = P * AdS_mat:=by
    rw [← g2AdMatrix_S,← phiIrr_apply_sl27 sl27S]
    exact hP_comm _ (g2AdMatrix_real (phiIrr_real _) (phiIrr_orth _))
      (g2AdMatrix_pres_Gfrob (phiIrr_isG2 _) (phiIrr_orth _)) (hWinv _)
  have hPT : AdT_mat * P = P * AdT_mat:=by
    rw [← g2AdMatrix_T,← phiIrr_apply_sl27 sl27T]
    exact hP_comm _ (g2AdMatrix_real (phiIrr_real _) (phiIrr_orth _))
      (g2AdMatrix_pres_Gfrob (phiIrr_isG2 _) (phiIrr_orth _)) (hWinv _)
  obtain ⟨α, β, γ, hP_eq⟩:=comm_AdS_AdT_span P hPS hPT
  have hP2 : (α * α) • P8_mat + (β * β - 7 * γ * γ) • P6_mat + (2 * β * γ) • T6_mat =
      α • P8_mat + β • P6_mat + γ • T6_mat:=by
    have:=hP_idem;rw [hP_eq] at this
    have hexp : (α • P8_mat + β • P6_mat + γ • T6_mat) * (α • P8_mat + β • P6_mat + γ • T6_mat) =
        (α * α) • P8_mat + (β * β - 7 * γ * γ) • P6_mat + (2 * β * γ) • T6_mat:=by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        P8_sq, P6_sq, P8_mul_P6, P6_mul_P8, P8_mul_T6, T6_mul_P8, P6_mul_T6, T6_mul_P6, T6_sq,
        smul_smul, smul_zero, add_zero, zero_add]
      module
    exact hexp.symm.trans this
  have hlin_ind : ∀ a b c : ℂ, a • P8_mat + b • P6_mat + c • T6_mat = 0 → a = 0 ∧ b = 0 ∧ c = 0:=by
    intro a b c h
    have e00:=congr_fun (congr_fun h 0) 0
    have e11:=congr_fun (congr_fun h 1) 1
    have e16:=congr_fun (congr_fun h 1) 6
    simp [P8_mat,P8_7_int,P6_mat,P6_7_int,T6_mat,T6_int] at e00 e11 e16
    have ha : a = 0:=by linear_combination e00
    have hc : c = 0:=by linear_combination (7 * e16 + e00 - e11) / 8
    have hb : b = 0:=by linear_combination e11 + hc
    exact ⟨ha, hb, hc⟩
  have hdiff : (α * α - α) • P8_mat + (β * β - 7 * γ * γ - β) • P6_mat + (2 * β * γ - γ) • T6_mat = 0:=by
    have:=sub_eq_zero.mpr hP2;convert this using 1;module
  obtain ⟨hα, hβ, hγ⟩:=hlin_ind _ _ _ hdiff
  have hα_cases : α = 0 ∨ α = 1:=by
    rcases mul_eq_zero.mp (show α * (α - 1) = 0 by linear_combination hα) with h | h <;>
      [exact Or.inl h;exact Or.inr (sub_eq_zero.mp h)]
  have hβγ_cases : (γ = 0 ∧ (β = 0 ∨ β = 1)) ∨ (β = 1 / 2 ∧ γ * γ = -(1 : ℂ) / 28):=by
    rcases mul_eq_zero.mp (show γ * (2 * β - 1) = 0 by linear_combination hγ) with hg0 | hb2
    · left;refine ⟨hg0, ?_⟩
      rw [hg0] at hβ
      rcases mul_eq_zero.mp (show β * (β - 1) = 0 by linear_combination hβ) with h | h <;>
        [exact Or.inl h;exact Or.inr (sub_eq_zero.mp h)]
    · right;have hb : β = 1 / 2:=by linear_combination hb2 / 2
      refine ⟨hb, ?_⟩;rw [hb] at hβ;linear_combination -hβ / 7
  let mv14_int (M : Matrix (Fin 14) (Fin 14) ℤ) (v : Fin 14 → ℤ) : Fin 14 → ℤ :=
    fun i=>(List.finRange 14).foldl (fun acc k=>acc + M i k * v k) 0
  let g2C_int (D : Matrix (Fin 7) (Fin 7) ℤ) : Fin 14 → ℤ :=
    fun k=>match k.1 with
      | 0=>D 2 3 | 1=>D 2 4 | 2=>D 2 5 | 3=>D 2 6 | 4=>D 3 4 | 5=>D 4 5 | 6=>D 4 6
      | 7=>D 5 6 | 8=>D 0 1 | 9=>D 0 2 | 10=>D 0 3 | 11=>D 0 4 | 12=>D 0 5 | _=>D 0 6
  let g2FC_int (c : Fin 14 → ℤ) : Matrix (Fin 7) (Fin 7) ℤ :=
    Matrix.of fun i j=>(List.finRange 14).foldl (fun acc k=>acc + c k * g2B_int k i j) 0
  let br14_int (u v : Fin 14 → ℤ) : Fin 14 → ℤ :=
    let U:=g2FC_int u;let V:=g2FC_int v
    g2C_int (Matrix.of fun i j=>(List.finRange 7).foldl (fun acc r=>acc + U i r * V r j - V i r * U r j) 0)
  have hfold14 : ∀ (f : Fin 14 → ℤ), (List.finRange 14).foldl (fun acc k=>acc + f k) 0 = ∑ k : Fin 14, f k:=by
    intro f
    have hfl : ∀ (l : List (Fin 14)) (init : ℤ), l.foldl (fun acc x=>acc + f x) init = init + (l.map f).sum:=by
      intro l;induction l with
      | nil=>intro init;simp
      | cons x xs ih=>intro init;simp [List.foldl,ih,add_assoc]
    rw [hfl,zero_add,← List.sum_toFinset (f:=f) (List.nodup_finRange 14)]
    exact Finset.sum_congr (by ext k;simp) (fun _ _=>rfl)
  have hfold7 : ∀ (f : Fin 7 → ℤ), (List.finRange 7).foldl (fun acc k=>acc + f k) 0 = ∑ k : Fin 7, f k:=by
    intro f
    have hfl : ∀ (l : List (Fin 7)) (init : ℤ), l.foldl (fun acc x=>acc + f x) init = init + (l.map f).sum:=by
      intro l;induction l with
      | nil=>intro init;simp
      | cons x xs ih=>intro init;simp [List.foldl,ih,add_assoc]
    rw [hfl,zero_add,← List.sum_toFinset (f:=f) (List.nodup_finRange 7)]
    exact Finset.sum_congr (by ext k;simp) (fun _ _=>rfl)
  have hmv14_cast : ∀ (M : Matrix (Fin 14) (Fin 14) ℤ) (v : Fin 14 → ℤ),
      (M.map (Int.cast : ℤ → ℂ)).mulVec (fun k=>(v k : ℂ)) = fun i=>(mv14_int M v i : ℂ):=by
    intro M v;funext i
    simp only [mv14_int,hfold14,Matrix.mulVec,dotProduct,Matrix.map_apply,Int.cast_sum,Int.cast_mul]
  have hfc_cast : ∀ (c : Fin 14 → ℤ),
      g2FromCoord (fun k=>(c k : ℂ)) = (g2FC_int c).map (Int.cast : ℤ → ℂ):=by
    intro c;ext i j
    simp only [g2FromCoord, g2FC_int, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply,
      smul_eq_mul, hfold14, Int.cast_sum, Int.cast_mul, g2B]
  have hbr14_cast : ∀ (u v : Fin 14 → ℤ),
      br14 (fun k=>(u k : ℂ)) (fun k=>(v k : ℂ)) = fun k=>(br14_int u v k : ℂ):=by
    intro u v;funext k
    have hmat : g2FromCoord (fun r=>(u r : ℂ)) * g2FromCoord (fun r=>(v r : ℂ)) -
        g2FromCoord (fun r=>(v r : ℂ)) * g2FromCoord (fun r=>(u r : ℂ)) =
        (Matrix.of fun i j=>(List.finRange 7).foldl (fun acc r=>acc + g2FC_int u i r * g2FC_int v r j - g2FC_int v i r * g2FC_int u r j) 0).map (Int.cast : ℤ → ℂ):=by
      rw [hfc_cast,hfc_cast];ext i j
      have hrew : (fun acc r=>acc + g2FC_int u i r * g2FC_int v r j - g2FC_int v i r * g2FC_int u r j) =
          (fun acc r=>acc + (g2FC_int u i r * g2FC_int v r j - g2FC_int v i r * g2FC_int u r j)):=by funext acc r;ring
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, hrew, hfold7,
        Int.cast_sum, Int.cast_sub, Int.cast_mul, Finset.sum_sub_distrib]
    simp only [br14,hmat,br14_int]
    fin_cases k<;>rfl
  have hcol_e : ∀ (M : Matrix (Fin 14) (Fin 14) ℤ) (j : Fin 14),
      (M.map (Int.cast : ℤ → ℂ)).mulVec (Pi.single j 1) = fun i=>(M i j : ℂ):=by
    intro M j;funext i
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,Pi.single_apply]
    rw [Finset.sum_eq_single j (fun b _ hb=>by simp [hb]) (fun h=>absurd (Finset.mem_univ _) h)];simp
  have hbr14_smL : ∀ (c : ℂ) u v, br14 (c • u) v = c • br14 u v:=fun c u v=>by
    funext k;simp only [br14,g2FromCoord_smul,Matrix.smul_mul,Matrix.mul_smul]
    fin_cases k<;>simp [g2Coord]<;>ring
  have hbr14_smR : ∀ (c : ℂ) u v, br14 u (c • v) = c • br14 u v:=fun c u v=>by
    funext k;simp only [br14,g2FromCoord_smul,Matrix.smul_mul,Matrix.mul_smul]
    fin_cases k<;>simp [g2Coord]<;>ring
  have hw_V8 : P6_mat.mulVec (br14 (P8_mat.mulVec (Pi.single 0 1)) (P8_mat.mulVec (Pi.single 2 1))) ≠ 0:=by
    intro h0
    have h1:=congr_fun h0 1
    simp only [P8_mat, P6_mat, Matrix.smul_mulVec, hcol_e, hbr14_smL, hbr14_smR, hbr14_cast,
      Matrix.mulVec_smul, hmv14_cast, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    have hne : mv14_int P6_7_int (br14_int (fun i=>P8_7_int i 0) (fun i=>P8_7_int i 2)) 1 ≠ 0:=by decide
    have hne_c : (mv14_int P6_7_int (br14_int (fun i=>P8_7_int i 0) (fun i=>P8_7_int i 2)) 1 : ℂ) ≠ 0:=by exact_mod_cast hne
    exact absurd h1 (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hne_c)))
  have hw_V6 : P8_mat.mulVec (br14 (P6_mat.mulVec (Pi.single 0 1)) (P6_mat.mulVec (Pi.single 1 1))) ≠ 0:=by
    intro h0
    have h4:=congr_fun h0 4
    simp only [P8_mat, P6_mat, Matrix.smul_mulVec, hcol_e, hbr14_smL, hbr14_smR, hbr14_cast,
      Matrix.mulVec_smul, hmv14_cast, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h4
    have hne : mv14_int P8_7_int (br14_int (fun i=>P6_7_int i 0) (fun i=>P6_7_int i 1)) 4 ≠ 0:=by decide
    have hne_c : (mv14_int P8_7_int (br14_int (fun i=>P6_7_int i 0) (fun i=>P6_7_int i 1)) 4 : ℂ) ≠ 0:=by exact_mod_cast hne
    exact absurd h4 (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hne_c)))
  have hw_V3 : ∀ g0 : ℂ, g0 * g0 = -(1 : ℂ) / 28 →
      let P3:=((1 : ℂ) / 2) • P6_mat + g0 • T6_mat
      let P3s:=((1 : ℂ) / 2) • P6_mat - g0 • T6_mat
      P3s.mulVec (br14 (P3.mulVec (Pi.single 0 1)) (P3.mulVec (Pi.single 1 1))) ≠ 0:=by
    intro g0 hg0 P3 P3s h0
    have h2:=congr_fun h0 2
    let p0 : Fin 14 → ℂ:=P6_mat.mulVec (Pi.single 0 1)
    let p1 : Fin 14 → ℂ:=P6_mat.mulVec (Pi.single 1 1)
    let t0 : Fin 14 → ℂ:=T6_mat.mulVec (Pi.single 0 1)
    let t1 : Fin 14 → ℂ:=T6_mat.mulVec (Pi.single 1 1)
    have hbr_lin : br14 (((1 : ℂ) / 2) • p0 + g0 • t0) (((1 : ℂ) / 2) • p1 + g0 • t1) =
        ((1 : ℂ) / 4) • br14 p0 p1 + (g0 / 2) • (br14 p0 t1 + br14 t0 p1) + (g0 * g0) • br14 t0 t1:=by
      have haddL : ∀ u₁ u₂ v, br14 (u₁ + u₂) v = br14 u₁ v + br14 u₂ v:=fun u₁ u₂ v=>by
        funext k;simp only [br14,g2FromCoord_add,Matrix.add_mul,Matrix.mul_add]
        fin_cases k<;>simp [g2Coord]<;>ring
      have haddR : ∀ u v₁ v₂, br14 u (v₁ + v₂) = br14 u v₁ + br14 u v₂:=fun u v₁ v₂=>by
        funext k;simp only [br14,g2FromCoord_add,Matrix.add_mul,Matrix.mul_add]
        fin_cases k<;>simp [g2Coord]<;>ring
      simp only [haddL,haddR,hbr14_smL,hbr14_smR]
      funext k;simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
    have h2_val : P3s.mulVec (br14 (P3.mulVec (Pi.single 0 1)) (P3.mulVec (Pi.single 1 1))) 2 =
        ((1 / 8 : ℂ) * P6_mat.mulVec (br14 p0 p1) 2 +
         (-(1 : ℂ) / 28) * ((1 / 2 : ℂ) * P6_mat.mulVec (br14 t0 t1) 2 -
           (1 / 2 : ℂ) * T6_mat.mulVec (br14 p0 t1 + br14 t0 p1) 2)) +
        g0 * ((1 / 4 : ℂ) * P6_mat.mulVec (br14 p0 t1 + br14 t0 p1) 2 -
          (1 / 4 : ℂ) * T6_mat.mulVec (br14 p0 p1) 2 -
          (-(1 : ℂ) / 28) * T6_mat.mulVec (br14 t0 t1) 2):=by
      have hP3_0 : P3.mulVec (Pi.single 0 1) = ((1 : ℂ) / 2) • p0 + g0 • t0:=by
        rw [show P3 = ((1 : ℂ) / 2) • P6_mat + g0 • T6_mat from rfl,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec]
      have hP3_1 : P3.mulVec (Pi.single 1 1) = ((1 : ℂ) / 2) • p1 + g0 • t1:=by
        rw [show P3 = ((1 : ℂ) / 2) • P6_mat + g0 • T6_mat from rfl,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec]
      rw [hP3_0,hP3_1,hbr_lin]
      simp only [P3s, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hg0]
      linear_combination (-(1 / 2 : ℂ) * ((T6_mat.mulVec (br14 p0 t1)) 2 + (T6_mat.mulVec (br14 t0 p1)) 2)) * hg0
    have hpp : ∀ (i : Fin 14), P6_mat.mulVec (br14 p0 p1) i = (343 : ℂ)⁻¹ * (mv14_int P6_7_int (br14_int (fun r=>P6_7_int r 0) (fun r=>P6_7_int r 1)) i : ℂ):=fun i=>by
      simp only [p0,p1,P6_mat,Matrix.smul_mulVec,hcol_e,hbr14_smL,hbr14_smR,hbr14_cast,Matrix.mulVec_smul,hmv14_cast,Pi.smul_apply,smul_eq_mul];ring
    have htt : ∀ (i : Fin 14), P6_mat.mulVec (br14 t0 t1) i = (7 : ℂ)⁻¹ * (mv14_int P6_7_int (br14_int (fun r=>T6_int r 0) (fun r=>T6_int r 1)) i : ℂ):=fun i=>by
      simp only [t0,t1,P6_mat,T6_mat,Matrix.smul_mulVec,hcol_e,hbr14_cast,Matrix.mulVec_smul,hmv14_cast,Pi.smul_apply,smul_eq_mul]
    have htp : ∀ (i : Fin 14), T6_mat.mulVec (br14 p0 t1 + br14 t0 p1) i = (7 : ℂ)⁻¹ * ((mv14_int T6_int (br14_int (fun r=>P6_7_int r 0) (fun r=>T6_int r 1)) i : ℂ) + (mv14_int T6_int (br14_int (fun r=>T6_int r 0) (fun r=>P6_7_int r 1)) i : ℂ)):=fun i=>by
      simp only [p0,p1,t0,t1,P6_mat,T6_mat,Matrix.smul_mulVec,hcol_e,hbr14_smL,hbr14_smR,hbr14_cast,Matrix.mulVec_add,Matrix.mulVec_smul,hmv14_cast,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
    have hpt : ∀ (i : Fin 14), P6_mat.mulVec (br14 p0 t1 + br14 t0 p1) i = (49 : ℂ)⁻¹ * ((mv14_int P6_7_int (br14_int (fun r=>P6_7_int r 0) (fun r=>T6_int r 1)) i : ℂ) + (mv14_int P6_7_int (br14_int (fun r=>T6_int r 0) (fun r=>P6_7_int r 1)) i : ℂ)):=fun i=>by
      simp only [p0,p1,t0,t1,P6_mat,T6_mat,Matrix.smul_mulVec,hcol_e,hbr14_smL,hbr14_smR,hbr14_cast,Matrix.mulVec_add,Matrix.mulVec_smul,hmv14_cast,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
    have htpp : ∀ (i : Fin 14), T6_mat.mulVec (br14 p0 p1) i = (49 : ℂ)⁻¹ * (mv14_int T6_int (br14_int (fun r=>P6_7_int r 0) (fun r=>P6_7_int r 1)) i : ℂ):=fun i=>by
      simp only [p0,p1,P6_mat,T6_mat,Matrix.smul_mulVec,hcol_e,hbr14_smL,hbr14_smR,hbr14_cast,Matrix.mulVec_smul,hmv14_cast,Pi.smul_apply,smul_eq_mul];ring
    have httt : ∀ (i : Fin 14), T6_mat.mulVec (br14 t0 t1) i = (mv14_int T6_int (br14_int (fun r=>T6_int r 0) (fun r=>T6_int r 1)) i : ℂ):=fun i=>by
      simp only [t0,t1,T6_mat,hcol_e,hbr14_cast,hmv14_cast]
    have hcoeff_re : (1 / 8 : ℂ) * P6_mat.mulVec (br14 p0 p1) 2 +
        (-(1 : ℂ) / 28) * ((1 / 2 : ℂ) * P6_mat.mulVec (br14 t0 t1) 2 -
          (1 / 2 : ℂ) * T6_mat.mulVec (br14 p0 t1 + br14 t0 p1) 2) = 1 / 14:=by
      rw [hpp 2,htt 2,htp 2]
      have hre_int :
          mv14_int P6_7_int (br14_int (fun r=>P6_7_int r 0) (fun r=>P6_7_int r 1)) 2 -
          7 * mv14_int P6_7_int (br14_int (fun r=>T6_int r 0) (fun r=>T6_int r 1)) 2 +
          7 * (mv14_int T6_int (br14_int (fun r=>P6_7_int r 0) (fun r=>T6_int r 1)) 2 +
               mv14_int T6_int (br14_int (fun r=>T6_int r 0) (fun r=>P6_7_int r 1)) 2) =
          196:=by decide
      have hre_c:=congr_arg (Int.cast : ℤ → ℂ) hre_int
      push_cast at hre_c
      linear_combination hre_c / 2744
    have hcoeff_im : (1 / 4 : ℂ) * P6_mat.mulVec (br14 p0 t1 + br14 t0 p1) 2 -
        (1 / 4 : ℂ) * T6_mat.mulVec (br14 p0 p1) 2 -
        (-(1 : ℂ) / 28) * T6_mat.mulVec (br14 t0 t1) 2 = 5 / 7:=by
      rw [hpt 2,htpp 2,httt 2]
      have him_int :
          (mv14_int P6_7_int (br14_int (fun r=>P6_7_int r 0) (fun r=>T6_int r 1)) 2 +
           mv14_int P6_7_int (br14_int (fun r=>T6_int r 0) (fun r=>P6_7_int r 1)) 2) -
          mv14_int T6_int (br14_int (fun r=>P6_7_int r 0) (fun r=>P6_7_int r 1)) 2 +
          7 * mv14_int T6_int (br14_int (fun r=>T6_int r 0) (fun r=>T6_int r 1)) 2 =
          140:=by decide
      have him_c:=congr_arg (Int.cast : ℤ → ℂ) him_int
      push_cast at him_c
      linear_combination him_c / 196
    rw [h2_val,hcoeff_re,hcoeff_im] at h2
    have hg0_re : g0.re = 0:=by
      have him:=congr_arg Complex.im hg0;simp [Complex.mul_im] at him
      have hre:=congr_arg Complex.re hg0;simp [Complex.mul_re] at hre
      rcases mul_eq_zero.mp (show g0.re * g0.im = 0 by linarith) with h | h
      · exact h
      · exfalso;rw [h] at hre;nlinarith [sq_nonneg g0.re]
    have hre:=congr_arg Complex.re h2
    simp [Complex.mul_re,hg0_re] at hre
  rcases hα_cases with rfl | rfl
  · rcases hβγ_cases with ⟨rfl, rfl | rfl⟩ | ⟨rfl, hg0⟩
    · -- (0, 0, 0): L = ⊥
      left;ext X;simp only [Submodule.mem_bot];constructor
      · intro hX
        have hv : g2Coord X ∈ W:=by show g2FromCoord (g2Coord X) ∈ L;rw [g2FromCoord_g2Coord (hL hX)];exact hX
        have:=hP_fix _ hv;rw [hP_eq] at this;simp at this
        rw [← g2FromCoord_g2Coord (hL hX),← this];simp [g2FromCoord]
      · rintro rfl;exact L.zero_mem
    · -- (0, 1, 0): L = V6, killed by hw_V6!
      exfalso;apply hw_V6
      have hu : P6_mat.mulVec (Pi.single 0 1) ∈ W:=by have:=hP_mem (Pi.single 0 1);rwa [hP_eq,zero_smul,one_smul,zero_smul,zero_add,add_zero] at this
      have hv : P6_mat.mulVec (Pi.single 1 1) ∈ W:=by have:=hP_mem (Pi.single 1 1);rwa [hP_eq,zero_smul,one_smul,zero_smul,zero_add,add_zero] at this
      have hfix:=hP_fix _ (hWbr _ hu _ hv)
      rw [hP_eq,zero_smul,one_smul,zero_smul,zero_add,add_zero] at hfix
      have hmul:=congr_arg P8_mat.mulVec hfix
      rw [Matrix.mulVec_mulVec,P8_mul_P6,Matrix.zero_mulVec] at hmul
      exact hmul.symm
    · -- (0, 1/2, ±i/(2√7)): L = V3 or V3*, killed by hw_V3!
      exfalso;apply hw_V3 γ hg0
      have hPe : P = ((1 : ℂ) / 2) • P6_mat + γ • T6_mat:=by rw [hP_eq];simp
      have hu:=hP_mem (Pi.single 0 1);have hv:=hP_mem (Pi.single 1 1)
      rw [hPe] at hu hv
      have hfix:=hP_fix _ (hWbr _ hu _ hv)
      rw [hPe] at hfix
      have hmul:=congr_arg ((((1 : ℂ) / 2) • P6_mat - γ • T6_mat).mulVec) hfix
      have hprod : (((1 : ℂ) / 2) • P6_mat - γ • T6_mat) * (((1 : ℂ) / 2) • P6_mat + γ • T6_mat) = 0:=by
        simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          P6_sq, P6_mul_T6, T6_mul_P6, T6_sq, smul_sub, smul_add, smul_smul]
        rw [show γ * (γ * -7) = (1 : ℂ) / 4 by linear_combination -7 * hg0]
        module
      rw [Matrix.mulVec_mulVec,hprod,Matrix.zero_mulVec] at hmul
      exact hmul.symm
  · rcases hβγ_cases with ⟨rfl, rfl | rfl⟩ | ⟨rfl, hg0⟩
    · -- (1, 0, 0): L = V8, killed by hw_V8!
      exfalso;apply hw_V8
      have hPe : P = P8_mat:=by rw [hP_eq];simp
      have hu:=hP_mem (Pi.single 0 1);have hv:=hP_mem (Pi.single 2 1)
      rw [hPe] at hu hv
      have hfix:=hP_fix _ (hWbr _ hu _ hv)
      rw [hPe] at hfix
      have hmul:=congr_arg P6_mat.mulVec hfix
      rw [Matrix.mulVec_mulVec,P6_mul_P8,Matrix.zero_mulVec] at hmul
      exact hmul.symm
    · -- (1, 1, 0): L = 𝔤₂!
      right;refine le_antisymm hL (fun X hX => ?_)
      have:=hP_mem (g2Coord X);rw [hP_eq,one_smul,one_smul,zero_smul,add_zero,P8_add_P6,Matrix.one_mulVec] at this
      change g2FromCoord (g2Coord X) ∈ L at this
      rwa [g2FromCoord_g2Coord hX] at this
    · -- (1, 1/2, ±i/(2√7)): L = V8 ⊕ V3 or V8 ⊕ V3*, killed by hw_V8 + conjugation!
      exfalso;apply hw_V8
      have hPe : P = P8_mat + ((1 : ℂ) / 2) • P6_mat + γ • T6_mat:=by rw [hP_eq];simp
      have hu : P8_mat.mulVec (Pi.single 0 1) ∈ W:=by
        have:=hP_mem (P8_mat.mulVec (Pi.single 0 1))
        rw [hPe, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
            Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            P8_sq, P6_mul_P8, T6_mul_P8] at this
        simpa only [Matrix.zero_mulVec,smul_zero,add_zero] using this
      have hv : P8_mat.mulVec (Pi.single 2 1) ∈ W:=by
        have:=hP_mem (P8_mat.mulVec (Pi.single 2 1))
        rw [hPe, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
            Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            P8_sq, P6_mul_P8, T6_mul_P8] at this
        simpa only [Matrix.zero_mulVec,smul_zero,add_zero] using this
      let b:=br14 (P8_mat.mulVec (Pi.single 0 1)) (P8_mat.mulVec (Pi.single 2 1))
      have hfix:=hP_fix b (hWbr _ hu _ hv)
      rw [hPe] at hfix
      have hmul:=congr_arg ((((1 : ℂ) / 2) • P6_mat - γ • T6_mat).mulVec) hfix
      have hprod : (((1 : ℂ) / 2) • P6_mat - γ • T6_mat) * (P8_mat + ((1 : ℂ) / 2) • P6_mat + γ • T6_mat) = 0:=by
        simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          P6_mul_P8, T6_mul_P8, P6_sq, P6_mul_T6, T6_mul_P6, T6_sq, smul_sub, smul_add, smul_smul, smul_zero]
        rw [show γ * (γ * -7) = (1 : ℂ) / 4 by linear_combination -7 * hg0]
        module
      rw [Matrix.mulVec_mulVec,hprod,Matrix.zero_mulVec] at hmul
      have hb_real : ∀ i : Fin 14, (b i).im = 0:=by
        have hbeq : b = ((49 : ℂ)⁻¹) • fun k=>(br14_int (fun r=>P8_7_int r 0) (fun r=>P8_7_int r 2) k : ℂ):=by
          simp only [b,P8_mat,Matrix.smul_mulVec,hcol_e,hbr14_smL,hbr14_smR,hbr14_cast,smul_smul]
          congr 1;norm_num
        intro i;rw [hbeq]
        have h49 : ((49 : ℂ)⁻¹).im = 0:=by
          rw [show (49 : ℂ)⁻¹ = (((49 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast;rfl,Complex.ofReal_im]
        simp only [Pi.smul_apply,smul_eq_mul,Complex.mul_im,Complex.intCast_im,h49,mul_zero,zero_mul,add_zero]
      have hreal_mv : ∀ (c : ℝ) (M : Matrix (Fin 14) (Fin 14) ℤ) (v : Fin 14 → ℂ),
          (∀ k, (v k).im = 0) → ∀ i, (((c : ℂ) • M.map (Int.cast : ℤ → ℂ)).mulVec v i).im = 0:=by
        intro c M v hv i
        rw [Matrix.smul_mulVec]
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
          Matrix.map_apply, Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero]
        have hsum_im : (∑ k : Fin 14, (M i k : ℂ) * v k).im = 0:=by
          rw [Complex.im_sum]
          refine Finset.sum_eq_zero fun k _ => ?_
          simp [Complex.mul_im,hv k]
        rw [hsum_im,mul_zero]
      have hP6b_real : ∀ i : Fin 14, (P6_mat.mulVec b i).im = 0:=by
        have hP6c : P6_mat = (((7 : ℝ)⁻¹ : ℝ) : ℂ) • P6_7_int.map (Int.cast : ℤ → ℂ):=by
          unfold P6_mat;congr 1;push_cast;rfl
        rw [hP6c];exact hreal_mv _ _ _ hb_real
      have hT6b_real : ∀ i : Fin 14, (T6_mat.mulVec b i).im = 0:=by
        have hT6c : T6_mat = ((1 : ℝ) : ℂ) • T6_int.map (Int.cast : ℤ → ℂ):=by
          unfold T6_mat;simp
        rw [hT6c];exact hreal_mv _ _ _ hb_real
      have hγ_re : γ.re = 0:=by
        have:=congr_arg Complex.im hg0;simp [Complex.mul_im] at this
        have hre:=congr_arg Complex.re hg0;simp [Complex.mul_re] at hre
        rcases mul_eq_zero.mp (show γ.re * γ.im = 0 by linarith) with h | h
        · exact h
        · exfalso;rw [h] at hre;nlinarith [sq_nonneg γ.re]
      funext i
      have hi:=congr_fun hmul.symm i
      simp only [Matrix.sub_mulVec,Matrix.smul_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hi
      have hre:=congr_arg Complex.re hi
      simp [Complex.mul_re,hγ_re,hT6b_real,hP6b_real] at hre
      apply Complex.ext
      · exact hre
      · exact hP6b_real i
private def b_v6_7_int : Matrix (Fin 3) (Fin 14) ℤ:=Matrix.of ![
![0,0,0,0,0,-1,0,0,-2,0,0,0,-2,0],
![0,7,0,0,0,0,0,0,0,0,0,0,0,0],
![0,0,5,0,0,0,0,-3,0,0,-2,0,0,0]
]
/-- The standard embedding `SL₃(ℂ) ↪ G₂(ℂ)` fixing `e₀` via `w₀ = e₁ - i e₂`, `w₁ = e₃ - i e₄`,
`w₂ = e₆ - i e₅` (with `e₀ × wₐ = i wₐ`, `wₐ × w̄ᵦ = 2i δₐᵦ e₀`, `wₐ × wᵦ = -2i εₐᵦᵧ w̄ᵧ`). -/
private def sl3BasisU : Matrix (Fin 7) (Fin 7) ℂ :=
  Matrix.of ![
![1,0,0,0,0,0,0],
![0,1,0,0,1,0,0],
![0,-Complex.I,0,0,Complex.I,0,0],
![0,0,1,0,0,1,0],
![0,0,-Complex.I,0,0,Complex.I,0],
![0,0,0,-Complex.I,0,0,Complex.I],
![0,0,0,1,0,0,1]
  ]
private noncomputable def sl3BasisUinv : Matrix (Fin 7) (Fin 7) ℂ :=
  Matrix.of ![
![1,0,0,0,0,0,0],
![0,(2 : ℂ)⁻¹,Complex.I / 2,0,0,0,0],
![0,0,0,(2 : ℂ)⁻¹,Complex.I / 2,0,0],
![0,0,0,0,0,Complex.I / 2,(2 : ℂ)⁻¹],
![0,(2 : ℂ)⁻¹,-Complex.I / 2,0,0,0,0],
![0,0,0,(2 : ℂ)⁻¹,-Complex.I / 2,0,0],
![0,0,0,0,0,-Complex.I / 2,(2 : ℂ)⁻¹]
  ]
private lemma sl3BasisU_mul_inv : sl3BasisU * sl3BasisUinv = 1:=by
  ext i j;fin_cases i<;>fin_cases j <;>
    simp [sl3BasisU,sl3BasisUinv,Matrix.mul_apply,Fin.sum_univ_seven] <;>
    ring_nf<;>simp [Complex.I_sq]<;>norm_num
private lemma sl3BasisUinv_mul : sl3BasisUinv * sl3BasisU = 1 :=
  mul_eq_one_comm.mp sl3BasisU_mul_inv
private def sl3Block (A : Matrix.GeneralLinearGroup (Fin 3) ℂ) : Matrix (Fin 7) (Fin 7) ℂ :=
  let B:=(A⁻¹.1).transpose
  Matrix.of fun i j =>
    if i = 0 ∧ j = 0 then 1
    else if h : 1 ≤ i.1 ∧ i.1 ≤ 3 ∧ 1 ≤ j.1 ∧ j.1 ≤ 3 then A.1 ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
    else if h : 4 ≤ i.1 ∧ 4 ≤ j.1 then B ⟨i.1 - 4, by omega⟩ ⟨j.1 - 4, by omega⟩
    else 0
private noncomputable def sl3EmbedMat (A : Matrix.GeneralLinearGroup (Fin 3) ℂ) : Matrix (Fin 7) (Fin 7) ℂ :=
  sl3BasisU * sl3Block A * sl3BasisUinv
private lemma sl3Block_one : sl3Block 1 = 1:=by
  ext i j;fin_cases i<;>fin_cases j<;>simp [sl3Block,Matrix.one_apply]
private lemma sl3Block_mul (A B : Matrix.GeneralLinearGroup (Fin 3) ℂ) :
    sl3Block (A * B) = sl3Block A * sl3Block B:=by
  have hsum_blk : ∀ (s0 : ℕ) (hs : s0 + 3 ≤ 7) (f : Fin 7 → ℂ),
      (∀ k : Fin 7, ¬(s0 ≤ k.1 ∧ k.1 < s0 + 3) → f k = 0) →
      (∑ k : Fin 7, f k) = ∑ r : Fin 3, f ⟨s0 + r.1, by omega⟩:=by
    intro s0 hs f hf
    let S : Finset (Fin 7):=Finset.univ.image fun r : Fin 3=>(⟨s0 + r.1, by omega⟩ : Fin 7)
    have h1 : (∑ k : Fin 7, f k) = ∑ k ∈ S, f k:=by
      symm;refine Finset.sum_subset (Finset.subset_univ S) fun k _ hk=>hf k fun ⟨hlo, hhi⟩=>hk ?_
      exact Finset.mem_image.mpr ⟨⟨k.1 - s0, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only;omega)⟩
    rw [h1,Finset.sum_image (fun a _ b _ h=>Fin.ext (by have:=congr_arg Fin.val h;dsimp only at this;omega))]
  have hB : ((A * B)⁻¹.1).transpose = (A⁻¹.1).transpose * (B⁻¹.1).transpose:=by
    rw [mul_inv_rev,Units.val_mul,Matrix.transpose_mul]
  ext i j;rw [Matrix.mul_apply]
  by_cases hi0 : i = 0
  · subst hi0;by_cases hj0 : j = 0
    · subst hj0;rw [Finset.sum_eq_single 0]
      · simp [sl3Block]
      · intro k _ hk;simp [sl3Block,hk]
      · intro h';exact absurd (Finset.mem_univ _) h'
    · simp only [sl3Block,Matrix.of_apply]
      rw [if_neg (by simp [hj0]), dif_neg (by omega), dif_neg (by omega)]
      symm;refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk0 : k = 0
      · subst hk0;simp [sl3Block,hj0]
      · simp [sl3Block,hk0]
  · by_cases hi3 : i.1 ≤ 3
    · have hi1 : 1 ≤ i.1:=by have : i.1 ≠ 0:=fun h=>hi0 (Fin.ext h);omega
      by_cases hj0 : j = 0
      · subst hj0;simp only [sl3Block,Matrix.of_apply]
        rw [if_neg (by simp [hi0]), dif_neg (by omega), dif_neg (by omega)]
        symm;refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk0 : k = 0
        · subst hk0;exact mul_eq_zero_of_left (by simp only [sl3Block,Matrix.of_apply];rw [if_neg (by simp [hi0]), dif_neg (by omega), dif_neg (by omega)]) _
        · exact mul_eq_zero_of_right _ (by rw [if_neg (by simp [hk0]), dif_neg (by omega), dif_neg (by omega)])
      · by_cases hj3 : j.1 ≤ 3
        · have hj1 : 1 ≤ j.1:=by have : j.1 ≠ 0:=fun h=>hj0 (Fin.ext h);omega
          rw [hsum_blk 1 (by omega) _ (fun k hk=>by
            simp only [sl3Block,Matrix.of_apply]
            rw [if_neg (by intro ⟨h1,_⟩;exact hi0 h1),dif_neg (by omega),dif_neg (by omega),zero_mul])]
          simp only [sl3Block,Matrix.of_apply]
          rw [if_neg (by simp [hi0]), dif_pos ⟨hi1, hi3, hj1, hj3⟩, Units.val_mul, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [if_neg (by simp [hi0]), dif_pos ⟨hi1, hi3, by omega, by omega⟩,
              if_neg (by intro ⟨h1, _⟩;have:=congr_arg Fin.val h1;change 1 + r.1 = 0 at this;omega),
              dif_pos ⟨by omega, by omega, hj1, hj3⟩]
          have hr : (⟨1 + r.1 - 1, by omega⟩ : Fin 3) = r:=Fin.ext (by simp)
          simp only [hr]
        · simp only [sl3Block,Matrix.of_apply]
          rw [if_neg (by simp [hi0]), dif_neg (by omega), dif_neg (by omega)]
          symm;refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hk3 : k.1 ≤ 3
          · exact mul_eq_zero_of_right _ (by rw [if_neg (by intro ⟨_,h2⟩;have:=congr_arg Fin.val h2;dsimp at this;omega),dif_neg (by omega),dif_neg (by omega)])
          · exact mul_eq_zero_of_left (by rw [if_neg (by simp [hi0]), dif_neg (by omega), dif_neg (by omega)]) _
    · have hi4 : 4 ≤ i.1:=by omega
      by_cases hj4 : 4 ≤ j.1
      · rw [hsum_blk 4 (by omega) _ (fun k hk=>by
          simp only [sl3Block,Matrix.of_apply]
          rw [if_neg (by simp [hi0]), dif_neg (by omega), dif_neg (by omega), zero_mul])]
        simp only [sl3Block,Matrix.of_apply]
        rw [if_neg (by simp [hi0]), dif_neg (by omega), dif_pos ⟨hi4, hj4⟩, hB, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [if_neg (by simp [hi0]), dif_neg (by omega), dif_pos ⟨hi4, by omega⟩,
            if_neg (by intro ⟨h1, _⟩;have:=congr_arg Fin.val h1;change 4 + r.1 = 0 at this;omega),
            dif_neg (by omega), dif_pos ⟨by omega, hj4⟩]
        have hr : (⟨4 + r.1 - 4, by omega⟩ : Fin 3) = r:=Fin.ext (by simp)
        simp only [hr]
      · simp only [sl3Block,Matrix.of_apply]
        rw [if_neg (by simp [hi0]), dif_neg (by omega), dif_neg (by omega)]
        symm;refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk4 : 4 ≤ k.1
        · exact mul_eq_zero_of_right _ (by rw [if_neg (by intro ⟨h1,_⟩;have:=congr_arg Fin.val h1;dsimp at this;omega),dif_neg (by omega),dif_neg (by omega)])
        · exact mul_eq_zero_of_left (by rw [if_neg (by simp [hi0]), dif_neg (by omega), dif_neg (by omega)]) _
private lemma sl3Embed_one : sl3EmbedMat 1 = 1:=by
  simp [sl3EmbedMat,sl3Block_one,sl3BasisU_mul_inv]
private lemma sl3Embed_mul (A B : Matrix.GeneralLinearGroup (Fin 3) ℂ) :
    sl3EmbedMat (A * B) = sl3EmbedMat A * sl3EmbedMat B:=by
  simp only [sl3EmbedMat,sl3Block_mul,Matrix.mul_assoc]
  congr 1;congr 1;rw [← Matrix.mul_assoc sl3BasisUinv,sl3BasisUinv_mul,Matrix.one_mul]
private noncomputable def sl3Embed : Matrix.GeneralLinearGroup (Fin 3) ℂ →* Matrix.GeneralLinearGroup (Fin 7) ℂ where
  toFun:=fun A => ⟨sl3EmbedMat A, sl3EmbedMat A⁻¹,
    by rw [← sl3Embed_mul,mul_inv_cancel,sl3Embed_one],
    by rw [← sl3Embed_mul,inv_mul_cancel,sl3Embed_one]⟩
  map_one':=Units.ext sl3Embed_one
  map_mul':=fun A B=>Units.ext (sl3Embed_mul A B)
private lemma sl3Embed_fix_e0 (A : Matrix.GeneralLinearGroup (Fin 3) ℂ) :
    (sl3Embed A).1.mulVec (Pi.single 0 1) = Pi.single 0 1:=by
  have h1 : sl3BasisUinv.mulVec (Pi.single 0 1) = Pi.single 0 1:=by
    funext i;fin_cases i<;>simp [sl3BasisUinv,Matrix.mulVec,dotProduct,Pi.single_apply,Fin.sum_univ_seven]
  have h2 : (sl3Block A).mulVec (Pi.single 0 1) = Pi.single 0 1:=by
    funext i;fin_cases i<;>simp [sl3Block,Matrix.mulVec,dotProduct,Pi.single_apply,Fin.sum_univ_seven]
  have h3 : sl3BasisU.mulVec (Pi.single 0 1) = Pi.single 0 1:=by
    funext i;fin_cases i<;>simp [sl3BasisU,Matrix.mulVec,dotProduct,Pi.single_apply,Fin.sum_univ_seven]
  change (sl3BasisU * sl3Block A * sl3BasisUinv).mulVec (Pi.single 0 1) = Pi.single 0 1
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,h1,h2,h3]
private noncomputable def sl3W (a : Fin 7) : Fin 7 → ℂ:=sl3BasisU.mulVec (Pi.single a 1)
private lemma sl3W_cross_00 : octCross (sl3W 0) (sl3W 0) = 0:=by
  funext i;fin_cases i<;>simp [sl3W,sl3BasisU,octCross,Matrix.mulVec,dotProduct,Pi.single_apply,Fin.sum_univ_seven]
private lemma sl3W_cross_0p (p : Fin 3) : octCross (sl3W 0) (sl3W ⟨1 + p.1, by omega⟩) = Complex.I • sl3W ⟨1 + p.1, by omega⟩:=by
  fin_cases p<;>funext i<;>fin_cases i <;>
    simp [sl3W,sl3BasisU,octCross,Matrix.mulVec,dotProduct,Pi.single_apply,Fin.sum_univ_seven] <;>
    ring_nf<;>simp [Complex.I_sq]
private lemma sl3W_cross_0q (q : Fin 3) : octCross (sl3W 0) (sl3W ⟨4 + q.1, by omega⟩) = (-Complex.I) • sl3W ⟨4 + q.1, by omega⟩:=by
  fin_cases q<;>funext i<;>fin_cases i <;>
    simp [sl3W,sl3BasisU,octCross,Matrix.mulVec,dotProduct,Pi.single_apply,Fin.sum_univ_seven] <;>
    ring_nf<;>simp [Complex.I_sq]
private lemma sl3W_cross_pq (p q : Fin 3) : octCross (sl3W ⟨1 + p.1, by omega⟩) (sl3W ⟨4 + q.1, by omega⟩) =
    (if p = q then 2 * Complex.I else 0) • sl3W 0:=by
  fin_cases p<;>fin_cases q<;>funext i<;>fin_cases i <;>
    simp [sl3W,sl3BasisU,octCross,Matrix.mulVec,dotProduct,Pi.single_apply,Fin.sum_univ_seven] <;>
    ring_nf<;>simp [Complex.I_sq]
private lemma sl3W_cross_pp_0 (q : Fin 3) : octCross (sl3W ⟨1 + 0, by omega⟩) (sl3W ⟨1 + q.1, by omega⟩) =
    if (0 : Fin 3) = q then 0
    else if (0 + 1) % 3 = q.1 then (-2 * Complex.I) • sl3W ⟨4 + (0 + 2) % 3, by omega⟩
    else (2 * Complex.I) • sl3W ⟨4 + (0 + 1) % 3, by omega⟩:=by
  fin_cases q<;>funext i<;>fin_cases i <;>
    simp [sl3W,sl3BasisU,octCross,Matrix.mulVec,dotProduct,Pi.single_apply,Fin.sum_univ_seven] <;>
    ring_nf<;>simp [Complex.I_sq]
private lemma sl3W_cross_pp_1 (q : Fin 3) : octCross (sl3W ⟨1 + 1, by omega⟩) (sl3W ⟨1 + q.1, by omega⟩) =
    if (1 : Fin 3) = q then 0
    else if (1 + 1) % 3 = q.1 then (-2 * Complex.I) • sl3W ⟨4 + (1 + 2) % 3, by omega⟩
    else (2 * Complex.I) • sl3W ⟨4 + (1 + 1) % 3, by omega⟩:=by
  fin_cases q<;>funext i<;>fin_cases i <;>
    simp [sl3W,sl3BasisU,octCross,Matrix.mulVec,dotProduct,Pi.single_apply,Fin.sum_univ_seven] <;>
    ring_nf<;>simp [Complex.I_sq]
private lemma sl3W_cross_pp_2 (q : Fin 3) : octCross (sl3W ⟨1 + 2, by omega⟩) (sl3W ⟨1 + q.1, by omega⟩) =
    if (2 : Fin 3) = q then 0
    else if (2 + 1) % 3 = q.1 then (-2 * Complex.I) • sl3W ⟨4 + (2 + 2) % 3, by omega⟩
    else (2 * Complex.I) • sl3W ⟨4 + (2 + 1) % 3, by omega⟩:=by
  fin_cases q<;>funext i<;>fin_cases i <;>
    simp [sl3W,sl3BasisU,octCross,Matrix.mulVec,dotProduct,Pi.single_apply,Fin.sum_univ_seven] <;>
    ring_nf<;>simp [Complex.I_sq]
private lemma sl3W_cross_pp (p q : Fin 3) : octCross (sl3W ⟨1 + p.1, by omega⟩) (sl3W ⟨1 + q.1, by omega⟩) =
    if p = q then 0
    else if (p.1 + 1) % 3 = q.1 then (-2 * Complex.I) • sl3W ⟨4 + (p.1 + 2) % 3, by omega⟩
    else (2 * Complex.I) • sl3W ⟨4 + (p.1 + 1) % 3, by omega⟩:=by
  fin_cases p
  · exact sl3W_cross_pp_0 q
  · exact sl3W_cross_pp_1 q
  · exact sl3W_cross_pp_2 q
private lemma sl3W_cross_qq_0 (q : Fin 3) : octCross (sl3W ⟨4 + 0, by omega⟩) (sl3W ⟨4 + q.1, by omega⟩) =
    if (0 : Fin 3) = q then 0
    else if (0 + 1) % 3 = q.1 then (2 * Complex.I) • sl3W ⟨1 + (0 + 2) % 3, by omega⟩
    else (-2 * Complex.I) • sl3W ⟨1 + (0 + 1) % 3, by omega⟩:=by
  fin_cases q<;>funext i<;>fin_cases i <;>
    simp [sl3W,sl3BasisU,octCross,Matrix.mulVec,dotProduct,Pi.single_apply,Fin.sum_univ_seven] <;>
    ring_nf<;>simp [Complex.I_sq]
private lemma sl3W_cross_qq_1 (q : Fin 3) : octCross (sl3W ⟨4 + 1, by omega⟩) (sl3W ⟨4 + q.1, by omega⟩) =
    if (1 : Fin 3) = q then 0
    else if (1 + 1) % 3 = q.1 then (2 * Complex.I) • sl3W ⟨1 + (1 + 2) % 3, by omega⟩
    else (-2 * Complex.I) • sl3W ⟨1 + (1 + 1) % 3, by omega⟩:=by
  fin_cases q<;>funext i<;>fin_cases i <;>
    simp [sl3W,sl3BasisU,octCross,Matrix.mulVec,dotProduct,Pi.single_apply,Fin.sum_univ_seven] <;>
    ring_nf<;>simp [Complex.I_sq]
private lemma sl3W_cross_qq_2 (q : Fin 3) : octCross (sl3W ⟨4 + 2, by omega⟩) (sl3W ⟨4 + q.1, by omega⟩) =
    if (2 : Fin 3) = q then 0
    else if (2 + 1) % 3 = q.1 then (2 * Complex.I) • sl3W ⟨1 + (2 + 2) % 3, by omega⟩
    else (-2 * Complex.I) • sl3W ⟨1 + (2 + 1) % 3, by omega⟩:=by
  fin_cases q<;>funext i<;>fin_cases i <;>
    simp [sl3W,sl3BasisU,octCross,Matrix.mulVec,dotProduct,Pi.single_apply,Fin.sum_univ_seven] <;>
    ring_nf<;>simp [Complex.I_sq]
private lemma sl3W_cross_qq (p q : Fin 3) : octCross (sl3W ⟨4 + p.1, by omega⟩) (sl3W ⟨4 + q.1, by omega⟩) =
    if p = q then 0
    else if (p.1 + 1) % 3 = q.1 then (2 * Complex.I) • sl3W ⟨1 + (p.1 + 2) % 3, by omega⟩
    else (-2 * Complex.I) • sl3W ⟨1 + (p.1 + 1) % 3, by omega⟩:=by
  fin_cases p
  · exact sl3W_cross_qq_0 q
  · exact sl3W_cross_qq_1 q
  · exact sl3W_cross_qq_2 q
private lemma sl3Embed_mulVec_w (A : Matrix.GeneralLinearGroup (Fin 3) ℂ) (a : Fin 7) :
    (sl3Embed A).1.mulVec (sl3W a) = sl3BasisU.mulVec ((sl3Block A).mulVec (Pi.single a 1)):=by
  show (sl3BasisU * sl3Block A * sl3BasisUinv).mulVec (sl3BasisU.mulVec (Pi.single a 1)) = _
  rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,sl3BasisUinv_mul,Matrix.mul_one,← Matrix.mulVec_mulVec]
private lemma sl3Embed_mulVec_0 (A : Matrix.GeneralLinearGroup (Fin 3) ℂ) :
    (sl3Embed A).1.mulVec (sl3W 0) = sl3W 0:=by
  rw [sl3Embed_mulVec_w];congr 1;funext i
  fin_cases i<;>simp [sl3Block,Matrix.mulVec,dotProduct,Pi.single_apply,Fin.sum_univ_seven]
private lemma sl3Embed_mulVec_p (A : Matrix.GeneralLinearGroup (Fin 3) ℂ) (p : Fin 3) :
    (sl3Embed A).1.mulVec (sl3W ⟨1 + p.1, by omega⟩) = ∑ r : Fin 3, A.1 r p • sl3W ⟨1 + r.1, by omega⟩:=by
  rw [sl3Embed_mulVec_w]
  have hblk : (sl3Block A).mulVec (Pi.single ⟨1 + p.1, by omega⟩ 1) =
      ∑ r : Fin 3, A.1 r p • Pi.single (⟨1 + r.1, by omega⟩ : Fin 7) (1 : ℂ):=by
    funext i;fin_cases i<;>fin_cases p <;>
      simp [sl3Block,Matrix.mulVec,dotProduct,Pi.single_apply,Fin.sum_univ_seven,Fin.sum_univ_three]
  rw [hblk,Matrix.mulVec_sum];refine Finset.sum_congr rfl fun r _ => ?_;rw [Matrix.mulVec_smul];rfl
private lemma sl3Embed_mulVec_q (A : Matrix.GeneralLinearGroup (Fin 3) ℂ) (q : Fin 3) :
    (sl3Embed A).1.mulVec (sl3W ⟨4 + q.1, by omega⟩) = ∑ r : Fin 3, (A⁻¹.1).transpose r q • sl3W ⟨4 + r.1, by omega⟩:=by
  rw [sl3Embed_mulVec_w]
  have hblk : (sl3Block A).mulVec (Pi.single ⟨4 + q.1, by omega⟩ 1) =
      ∑ r : Fin 3, (A⁻¹.1).transpose r q • Pi.single (⟨4 + r.1, by omega⟩ : Fin 7) (1 : ℂ):=by
    funext i;fin_cases i<;>fin_cases q <;>
      simp [sl3Block,Matrix.mulVec,dotProduct,Pi.single_apply,Fin.sum_univ_seven,Fin.sum_univ_three]
  rw [hblk,Matrix.mulVec_sum];refine Finset.sum_congr rfl fun r _ => ?_;rw [Matrix.mulVec_smul];rfl
private lemma sl3_cof_A (A : Matrix.GeneralLinearGroup (Fin 3) ℂ) (hdet : A.1.det = 1) (i j : Fin 3) :
    (A⁻¹.1).transpose i j =
    A.1 ⟨(i.1 + 1) % 3, by omega⟩ ⟨(j.1 + 1) % 3, by omega⟩ *
    A.1 ⟨(i.1 + 2) % 3, by omega⟩ ⟨(j.1 + 2) % 3, by omega⟩ -
    A.1 ⟨(i.1 + 1) % 3, by omega⟩ ⟨(j.1 + 2) % 3, by omega⟩ *
    A.1 ⟨(i.1 + 2) % 3, by omega⟩ ⟨(j.1 + 1) % 3, by omega⟩:=by
  have hinv_eq : A⁻¹.1 = Matrix.adjugate A.1:=by
    have:=Matrix.mul_adjugate A.1;rw [hdet,one_smul] at this
    calc A⁻¹.1 = A⁻¹.1 * (A.1 * Matrix.adjugate A.1):=by rw [this,Matrix.mul_one]
      _ = (A⁻¹.1 * A.1) * Matrix.adjugate A.1:=(Matrix.mul_assoc _ _ _).symm
      _ = Matrix.adjugate A.1:=by rw [show A⁻¹.1 * A.1 = 1 from congr_arg Units.val (inv_mul_cancel A),Matrix.one_mul]
  rw [Matrix.transpose_apply,hinv_eq,Matrix.adjugate_apply]
  fin_cases i<;>fin_cases j<;>simp [Matrix.det_fin_three,Matrix.updateRow_apply]<;>ring
private lemma sl3_cof_B (A : Matrix.GeneralLinearGroup (Fin 3) ℂ) (hdet : A.1.det = 1) (i j : Fin 3) :
    A.1 i j =
    (A⁻¹.1).transpose ⟨(i.1 + 1) % 3, by omega⟩ ⟨(j.1 + 1) % 3, by omega⟩ *
    (A⁻¹.1).transpose ⟨(i.1 + 2) % 3, by omega⟩ ⟨(j.1 + 2) % 3, by omega⟩ -
    (A⁻¹.1).transpose ⟨(i.1 + 1) % 3, by omega⟩ ⟨(j.1 + 2) % 3, by omega⟩ *
    (A⁻¹.1).transpose ⟨(i.1 + 2) % 3, by omega⟩ ⟨(j.1 + 1) % 3, by omega⟩:=by
  have hdet_inv : (A⁻¹.1).det = 1:=by
    have:=congr_arg Matrix.det (show A.1 * A⁻¹.1 = 1 from congr_arg Units.val (mul_inv_cancel A))
    rw [Matrix.det_mul,hdet,one_mul,Matrix.det_one] at this;exact this
  have hinv_eq : A.1 = Matrix.adjugate (A⁻¹.1):=by
    have:=Matrix.mul_adjugate A⁻¹.1;rw [hdet_inv,one_smul] at this
    calc A.1 = A.1 * (A⁻¹.1 * Matrix.adjugate A⁻¹.1):=by rw [this,Matrix.mul_one]
      _ = (A.1 * A⁻¹.1) * Matrix.adjugate A⁻¹.1:=(Matrix.mul_assoc _ _ _).symm
      _ = Matrix.adjugate A⁻¹.1:=by rw [show A.1 * A⁻¹.1 = 1 from congr_arg Units.val (mul_inv_cancel A),Matrix.one_mul]
  rw [hinv_eq,Matrix.adjugate_apply]
  fin_cases i<;>fin_cases j<;>simp [Matrix.det_fin_three,Matrix.updateRow_apply,Matrix.transpose_apply]<;>ring
private lemma sl3Embed_pres_pq (A : Matrix.GeneralLinearGroup (Fin 3) ℂ) (p q : Fin 3) :
    octCross ((sl3Embed A).1.mulVec (sl3W ⟨1 + p.1, by omega⟩)) ((sl3Embed A).1.mulVec (sl3W ⟨4 + q.1, by omega⟩)) =
    (sl3Embed A).1.mulVec (octCross (sl3W ⟨1 + p.1, by omega⟩) (sl3W ⟨4 + q.1, by omega⟩)):=by
  have hAB : (∑ r : Fin 3, A.1 r p * (A⁻¹.1).transpose r q) = if p = q then 1 else 0:=by
    have:=congr_fun (congr_fun (show A.1.transpose * (A⁻¹.1).transpose = 1 by
      rw [← Matrix.transpose_mul, show A⁻¹.1 * A.1 = 1 from congr_arg Units.val (inv_mul_cancel A),
          Matrix.transpose_one]) p) q
    simpa [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] using this
  rw [sl3Embed_mulVec_p,sl3Embed_mulVec_q,sl3W_cross_pq,Matrix.mulVec_smul,sl3Embed_mulVec_0,octCross_sum_left]
  have hstep : (∑ r : Fin 3, octCross (A.1 r p • sl3W ⟨1 + r.1, by omega⟩) (∑ s : Fin 3, (A⁻¹.1).transpose s q • sl3W ⟨4 + s.1, by omega⟩)) =
      ∑ r : Fin 3, ∑ s : Fin 3, (A.1 r p * ((A⁻¹.1).transpose s q * if r = s then 2 * Complex.I else 0)) • sl3W 0 :=
    Finset.sum_congr rfl fun r _=>by
      rw [octCross_sum_right]
      refine Finset.sum_congr rfl fun s _=>by
        rw [octCross_smul_left,octCross_smul_right,sl3W_cross_pq,smul_smul,smul_smul,mul_assoc]
  rw [hstep]
  have hsum : (∑ r : Fin 3, ∑ s : Fin 3, (A.1 r p * ((A⁻¹.1).transpose s q * if r = s then 2 * Complex.I else 0)) • sl3W 0) =
      (∑ r : Fin 3, A.1 r p * (A⁻¹.1).transpose r q * (2 * Complex.I)) • sl3W 0:=by
    rw [Finset.sum_smul];refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single r (fun s _ hs=>by rw [if_neg (Ne.symm hs),mul_zero,mul_zero,zero_smul]) (fun h=>absurd (Finset.mem_univ _) h)]
    rw [if_pos rfl,← mul_assoc]
  rw [hsum,← Finset.sum_mul,hAB];split_ifs<;>simp
private lemma sl3Embed_pres_pp (A : Matrix.GeneralLinearGroup (Fin 3) ℂ) (hdet : A.1.det = 1) (p q : Fin 3) :
    octCross ((sl3Embed A).1.mulVec (sl3W ⟨1 + p.1, by omega⟩)) ((sl3Embed A).1.mulVec (sl3W ⟨1 + q.1, by omega⟩)) =
    (sl3Embed A).1.mulVec (octCross (sl3W ⟨1 + p.1, by omega⟩) (sl3W ⟨1 + q.1, by omega⟩)):=by
  rw [sl3Embed_mulVec_p,sl3Embed_mulVec_p,octCross_sum_left]
  have hstep : (∑ r : Fin 3, octCross (A.1 r p • sl3W ⟨1 + r.1, by omega⟩) (∑ s : Fin 3, A.1 s q • sl3W ⟨1 + s.1, by omega⟩)) =
      ∑ r : Fin 3, ∑ s : Fin 3, A.1 r p • A.1 s q • octCross (sl3W ⟨1 + r.1, by omega⟩) (sl3W ⟨1 + s.1, by omega⟩) :=
    Finset.sum_congr rfl fun r _=>by
      rw [octCross_sum_right]
      refine Finset.sum_congr rfl fun s _=>by rw [octCross_smul_left,octCross_smul_right]
  rw [hstep]
  have hw1 : sl3W ⟨1 + (0 : Fin 3).1, by omega⟩ = sl3W 1:=rfl
  have hw2 : sl3W ⟨1 + (1 : Fin 3).1, by omega⟩ = sl3W 2:=rfl
  have hw3 : sl3W ⟨1 + (2 : Fin 3).1, by omega⟩ = sl3W 3:=rfl
  have hw4 : sl3W ⟨4 + (0 : Fin 3).1, by omega⟩ = sl3W 4:=rfl
  have hw5 : sl3W ⟨4 + (1 : Fin 3).1, by omega⟩ = sl3W 5:=rfl
  have hw6 : sl3W ⟨4 + (2 : Fin 3).1, by omega⟩ = sl3W 6:=rfl
  have hw1' : sl3W ⟨1 + 0, by omega⟩ = sl3W 1:=rfl
  have hw2' : sl3W ⟨1 + 1, by omega⟩ = sl3W 2:=rfl
  have hw3' : sl3W ⟨1 + 2, by omega⟩ = sl3W 3:=rfl
  have hw4' : sl3W ⟨4 + 0, by omega⟩ = sl3W 4:=rfl
  have hw5' : sl3W ⟨4 + 1, by omega⟩ = sl3W 5:=rfl
  have hw6' : sl3W ⟨4 + 2, by omega⟩ = sl3W 6:=rfl
  have h0 : (⟨0, by omega⟩ : Fin 3) = 0:=rfl
  have h1 : (⟨1, by omega⟩ : Fin 3) = 1:=rfl
  have h2 : (⟨2, by omega⟩ : Fin 3) = 2:=rfl
  have hp00 : octCross (sl3W 1) (sl3W 1) = 0:=by simpa using sl3W_cross_pp 0 0
  have hp11 : octCross (sl3W 2) (sl3W 2) = 0:=by simpa using sl3W_cross_pp 1 1
  have hp22 : octCross (sl3W 3) (sl3W 3) = 0:=by simpa using sl3W_cross_pp 2 2
  have hp01 : octCross (sl3W 1) (sl3W 2) = (-2 * Complex.I) • sl3W 6:=by simpa using sl3W_cross_pp 0 1
  have hp10 : octCross (sl3W 2) (sl3W 1) = (2 * Complex.I) • sl3W 6:=by simpa using sl3W_cross_pp 1 0
  have hp02 : octCross (sl3W 1) (sl3W 3) = (2 * Complex.I) • sl3W 5:=by simpa using sl3W_cross_pp 0 2
  have hp20 : octCross (sl3W 3) (sl3W 1) = (-2 * Complex.I) • sl3W 5:=by simpa using sl3W_cross_pp 2 0
  have hp12 : octCross (sl3W 2) (sl3W 3) = (-2 * Complex.I) • sl3W 4:=by simpa using sl3W_cross_pp 1 2
  have hp21 : octCross (sl3W 3) (sl3W 2) = (2 * Complex.I) • sl3W 4:=by simpa using sl3W_cross_pp 2 1
  have hc00 : (A⁻¹.1).transpose 0 0 = A.1 1 1 * A.1 2 2 - A.1 1 2 * A.1 2 1:=by simpa using sl3_cof_A A hdet 0 0
  have hc01 : (A⁻¹.1).transpose 0 1 = A.1 1 2 * A.1 2 0 - A.1 1 0 * A.1 2 2:=by simpa using sl3_cof_A A hdet 0 1
  have hc02 : (A⁻¹.1).transpose 0 2 = A.1 1 0 * A.1 2 1 - A.1 1 1 * A.1 2 0:=by simpa using sl3_cof_A A hdet 0 2
  have hc10 : (A⁻¹.1).transpose 1 0 = A.1 2 1 * A.1 0 2 - A.1 2 2 * A.1 0 1:=by simpa using sl3_cof_A A hdet 1 0
  have hc11 : (A⁻¹.1).transpose 1 1 = A.1 2 2 * A.1 0 0 - A.1 2 0 * A.1 0 2:=by simpa using sl3_cof_A A hdet 1 1
  have hc12 : (A⁻¹.1).transpose 1 2 = A.1 2 0 * A.1 0 1 - A.1 2 1 * A.1 0 0:=by simpa using sl3_cof_A A hdet 1 2
  have hc20 : (A⁻¹.1).transpose 2 0 = A.1 0 1 * A.1 1 2 - A.1 0 2 * A.1 1 1:=by simpa using sl3_cof_A A hdet 2 0
  have hc21 : (A⁻¹.1).transpose 2 1 = A.1 0 2 * A.1 1 0 - A.1 0 0 * A.1 1 2:=by simpa using sl3_cof_A A hdet 2 1
  have hc22 : (A⁻¹.1).transpose 2 2 = A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0:=by simpa using sl3_cof_A A hdet 2 2
  have hgq0 : (sl3Embed A).1.mulVec (sl3W 4) = ∑ r : Fin 3, (A⁻¹.1).transpose r 0 • sl3W ⟨4 + r.1, by omega⟩:=sl3Embed_mulVec_q A 0
  have hgq1 : (sl3Embed A).1.mulVec (sl3W 5) = ∑ r : Fin 3, (A⁻¹.1).transpose r 1 • sl3W ⟨4 + r.1, by omega⟩:=sl3Embed_mulVec_q A 1
  have hgq2 : (sl3Embed A).1.mulVec (sl3W 6) = ∑ r : Fin 3, (A⁻¹.1).transpose r 2 • sl3W ⟨4 + r.1, by omega⟩:=sl3Embed_mulVec_q A 2
  fin_cases p<;>fin_cases q<;>dsimp only <;>
    simp only [Fin.sum_univ_three, h0, h1, h2, hw1, hw2, hw3, hw1', hw2', hw3', hp00, hp11, hp22, hp01, hp10, hp02, hp20, hp12, hp21,
      Matrix.mulVec_zero, Matrix.mulVec_smul, hgq0, hgq1, hgq2, hw4, hw5, hw6, hw4', hw5', hw6',
      hc00, hc01, hc02, hc10, hc11, hc12, hc20, hc21, hc22,
      smul_zero, zero_smul, add_zero, zero_add, Finset.smul_sum, smul_smul, Fin.zero_eta, Fin.mk_one] <;>
    (funext i;simp only [Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul];ring)
private lemma sl3Embed_pres_qq (A : Matrix.GeneralLinearGroup (Fin 3) ℂ) (hdet : A.1.det = 1) (p q : Fin 3) :
    octCross ((sl3Embed A).1.mulVec (sl3W ⟨4 + p.1, by omega⟩)) ((sl3Embed A).1.mulVec (sl3W ⟨4 + q.1, by omega⟩)) =
    (sl3Embed A).1.mulVec (octCross (sl3W ⟨4 + p.1, by omega⟩) (sl3W ⟨4 + q.1, by omega⟩)):=by
  rw [sl3Embed_mulVec_q,sl3Embed_mulVec_q,octCross_sum_left]
  have hstep : (∑ r : Fin 3, octCross ((A⁻¹.1).transpose r p • sl3W ⟨4 + r.1, by omega⟩) (∑ s : Fin 3, (A⁻¹.1).transpose s q • sl3W ⟨4 + s.1, by omega⟩)) =
      ∑ r : Fin 3, ∑ s : Fin 3, (A⁻¹.1).transpose r p • (A⁻¹.1).transpose s q • octCross (sl3W ⟨4 + r.1, by omega⟩) (sl3W ⟨4 + s.1, by omega⟩) :=
    Finset.sum_congr rfl fun r _=>by
      rw [octCross_sum_right]
      refine Finset.sum_congr rfl fun s _=>by rw [octCross_smul_left,octCross_smul_right]
  rw [hstep]
  have hw1 : sl3W ⟨1 + (0 : Fin 3).1, by omega⟩ = sl3W 1:=rfl
  have hw2 : sl3W ⟨1 + (1 : Fin 3).1, by omega⟩ = sl3W 2:=rfl
  have hw3 : sl3W ⟨1 + (2 : Fin 3).1, by omega⟩ = sl3W 3:=rfl
  have hw4 : sl3W ⟨4 + (0 : Fin 3).1, by omega⟩ = sl3W 4:=rfl
  have hw5 : sl3W ⟨4 + (1 : Fin 3).1, by omega⟩ = sl3W 5:=rfl
  have hw6 : sl3W ⟨4 + (2 : Fin 3).1, by omega⟩ = sl3W 6:=rfl
  have hw1' : sl3W ⟨1 + 0, by omega⟩ = sl3W 1:=rfl
  have hw2' : sl3W ⟨1 + 1, by omega⟩ = sl3W 2:=rfl
  have hw3' : sl3W ⟨1 + 2, by omega⟩ = sl3W 3:=rfl
  have hw4' : sl3W ⟨4 + 0, by omega⟩ = sl3W 4:=rfl
  have hw5' : sl3W ⟨4 + 1, by omega⟩ = sl3W 5:=rfl
  have hw6' : sl3W ⟨4 + 2, by omega⟩ = sl3W 6:=rfl
  have h0 : (⟨0, by omega⟩ : Fin 3) = 0:=rfl
  have h1 : (⟨1, by omega⟩ : Fin 3) = 1:=rfl
  have h2 : (⟨2, by omega⟩ : Fin 3) = 2:=rfl
  have hq00 : octCross (sl3W 4) (sl3W 4) = 0:=by simpa using sl3W_cross_qq 0 0
  have hq11 : octCross (sl3W 5) (sl3W 5) = 0:=by simpa using sl3W_cross_qq 1 1
  have hq22 : octCross (sl3W 6) (sl3W 6) = 0:=by simpa using sl3W_cross_qq 2 2
  have hq01 : octCross (sl3W 4) (sl3W 5) = (2 * Complex.I) • sl3W 3:=by simpa using sl3W_cross_qq 0 1
  have hq10 : octCross (sl3W 5) (sl3W 4) = (-2 * Complex.I) • sl3W 3:=by simpa using sl3W_cross_qq 1 0
  have hq02 : octCross (sl3W 4) (sl3W 6) = (-2 * Complex.I) • sl3W 2:=by simpa using sl3W_cross_qq 0 2
  have hq20 : octCross (sl3W 6) (sl3W 4) = (2 * Complex.I) • sl3W 2:=by simpa using sl3W_cross_qq 2 0
  have hq12 : octCross (sl3W 5) (sl3W 6) = (2 * Complex.I) • sl3W 1:=by simpa using sl3W_cross_qq 1 2
  have hq21 : octCross (sl3W 6) (sl3W 5) = (-2 * Complex.I) • sl3W 1:=by simpa using sl3W_cross_qq 2 1
  have hc00 : A.1 0 0 = (A⁻¹.1).transpose 1 1 * (A⁻¹.1).transpose 2 2 - (A⁻¹.1).transpose 1 2 * (A⁻¹.1).transpose 2 1:=by simpa using sl3_cof_B A hdet 0 0
  have hc01 : A.1 0 1 = (A⁻¹.1).transpose 1 2 * (A⁻¹.1).transpose 2 0 - (A⁻¹.1).transpose 1 0 * (A⁻¹.1).transpose 2 2:=by simpa using sl3_cof_B A hdet 0 1
  have hc02 : A.1 0 2 = (A⁻¹.1).transpose 1 0 * (A⁻¹.1).transpose 2 1 - (A⁻¹.1).transpose 1 1 * (A⁻¹.1).transpose 2 0:=by simpa using sl3_cof_B A hdet 0 2
  have hc10 : A.1 1 0 = (A⁻¹.1).transpose 2 1 * (A⁻¹.1).transpose 0 2 - (A⁻¹.1).transpose 2 2 * (A⁻¹.1).transpose 0 1:=by simpa using sl3_cof_B A hdet 1 0
  have hc11 : A.1 1 1 = (A⁻¹.1).transpose 2 2 * (A⁻¹.1).transpose 0 0 - (A⁻¹.1).transpose 2 0 * (A⁻¹.1).transpose 0 2:=by simpa using sl3_cof_B A hdet 1 1
  have hc12 : A.1 1 2 = (A⁻¹.1).transpose 2 0 * (A⁻¹.1).transpose 0 1 - (A⁻¹.1).transpose 2 1 * (A⁻¹.1).transpose 0 0:=by simpa using sl3_cof_B A hdet 1 2
  have hc20 : A.1 2 0 = (A⁻¹.1).transpose 0 1 * (A⁻¹.1).transpose 1 2 - (A⁻¹.1).transpose 0 2 * (A⁻¹.1).transpose 1 1:=by simpa using sl3_cof_B A hdet 2 0
  have hc21 : A.1 2 1 = (A⁻¹.1).transpose 0 2 * (A⁻¹.1).transpose 1 0 - (A⁻¹.1).transpose 0 0 * (A⁻¹.1).transpose 1 2:=by simpa using sl3_cof_B A hdet 2 1
  have hc22 : A.1 2 2 = (A⁻¹.1).transpose 0 0 * (A⁻¹.1).transpose 1 1 - (A⁻¹.1).transpose 0 1 * (A⁻¹.1).transpose 1 0:=by simpa using sl3_cof_B A hdet 2 2
  have hgp0 : (sl3Embed A).1.mulVec (sl3W 1) = ∑ r : Fin 3, A.1 r 0 • sl3W ⟨1 + r.1, by omega⟩:=sl3Embed_mulVec_p A 0
  have hgp1 : (sl3Embed A).1.mulVec (sl3W 2) = ∑ r : Fin 3, A.1 r 1 • sl3W ⟨1 + r.1, by omega⟩:=sl3Embed_mulVec_p A 1
  have hgp2 : (sl3Embed A).1.mulVec (sl3W 3) = ∑ r : Fin 3, A.1 r 2 • sl3W ⟨1 + r.1, by omega⟩:=sl3Embed_mulVec_p A 2
  fin_cases p<;>fin_cases q<;>dsimp only <;>
    simp only [Fin.sum_univ_three, h0, h1, h2, hw4, hw5, hw6, hw4', hw5', hw6', hq00, hq11, hq22, hq01, hq10, hq02, hq20, hq12, hq21,
      Matrix.mulVec_zero, Matrix.mulVec_smul, hgp0, hgp1, hgp2, hw1, hw2, hw3, hw1', hw2', hw3',
      hc00, hc01, hc02, hc10, hc11, hc12, hc20, hc21, hc22,
      smul_zero, zero_smul, add_zero, zero_add, Finset.smul_sum, smul_smul, Fin.zero_eta, Fin.mk_one] <;>
    (funext i;simp only [Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul];ring)
private lemma sl3Embed_isG2 (A : Matrix.GeneralLinearGroup (Fin 3) ℂ) (hdet : A.1.det = 1) :
    IsG2 (sl3Embed A).1:=by
  have hunit : IsUnit (sl3Embed A).1:=(sl3Embed A).isUnit
  have hoct_skew : ∀ u v : Fin 7 → ℂ, octCross v u = -octCross u v:=fun u v=>by
    funext i;fin_cases i<;>simp [octCross]<;>ring
  have hpres_0p : ∀ p : Fin 3, octCross ((sl3Embed A).1.mulVec (sl3W 0)) ((sl3Embed A).1.mulVec (sl3W ⟨1 + p.1, by omega⟩)) =
      (sl3Embed A).1.mulVec (octCross (sl3W 0) (sl3W ⟨1 + p.1, by omega⟩)):=by
    intro p;rw [sl3Embed_mulVec_0,sl3Embed_mulVec_p,sl3W_cross_0p,octCross_sum_right,Matrix.mulVec_smul,sl3Embed_mulVec_p,Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [octCross_smul_right,sl3W_cross_0p,smul_smul,smul_smul,mul_comm]
  have hpres_0q : ∀ q : Fin 3, octCross ((sl3Embed A).1.mulVec (sl3W 0)) ((sl3Embed A).1.mulVec (sl3W ⟨4 + q.1, by omega⟩)) =
      (sl3Embed A).1.mulVec (octCross (sl3W 0) (sl3W ⟨4 + q.1, by omega⟩)):=by
    intro q;rw [sl3Embed_mulVec_0,sl3Embed_mulVec_q,sl3W_cross_0q,octCross_sum_right,Matrix.mulVec_smul,sl3Embed_mulVec_q,Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [octCross_smul_right,sl3W_cross_0q,smul_smul,smul_smul,mul_comm]
  have hpres_w : ∀ a b : Fin 7, octCross ((sl3Embed A).1.mulVec (sl3W a)) ((sl3Embed A).1.mulVec (sl3W b)) = (sl3Embed A).1.mulVec (octCross (sl3W a) (sl3W b)):=by
    intro a b
    have hsplit : ∀ x : Fin 7, x = 0 ∨ (∃ p : Fin 3, x = ⟨1 + p.1, by omega⟩) ∨ (∃ q : Fin 3, x = ⟨4 + q.1, by omega⟩):=by
      intro x;fin_cases x
      · left;rfl
      · right;left;exact ⟨0, rfl⟩
      · right;left;exact ⟨1, rfl⟩
      · right;left;exact ⟨2, rfl⟩
      · right;right;exact ⟨0, rfl⟩
      · right;right;exact ⟨1, rfl⟩
      · right;right;exact ⟨2, rfl⟩
    rcases hsplit a with rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩<;>rcases hsplit b with rfl | ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [sl3Embed_mulVec_0,sl3W_cross_00,Matrix.mulVec_zero]
    · exact hpres_0p q
    · exact hpres_0q q
    · rw [hoct_skew,hpres_0p p,hoct_skew (sl3W 0),Matrix.mulVec_neg]
    · exact sl3Embed_pres_pp A hdet p q
    · exact sl3Embed_pres_pq A p q
    · rw [hoct_skew,hpres_0q p,hoct_skew (sl3W 0),Matrix.mulVec_neg]
    · rw [hoct_skew,sl3Embed_pres_pq A q p,hoct_skew (sl3W ⟨1 + q.1,by omega⟩),Matrix.mulVec_neg]
    · exact sl3Embed_pres_qq A hdet p q
  have hdecomp : ∀ x : Fin 7 → ℂ, x = ∑ a : Fin 7, (sl3BasisUinv.mulVec x) a • sl3W a:=by
    intro x
    have h1 : sl3BasisUinv.mulVec x = ∑ a : Fin 7, (sl3BasisUinv.mulVec x) a • Pi.single a (1 : ℂ):=by
      funext i;simp [Finset.sum_apply,Pi.single_apply]
    calc x = (sl3BasisU * sl3BasisUinv).mulVec x:=by rw [sl3BasisU_mul_inv,Matrix.one_mulVec]
      _ = sl3BasisU.mulVec (sl3BasisUinv.mulVec x):=(Matrix.mulVec_mulVec _ _ _).symm
      _ = sl3BasisU.mulVec (∑ a : Fin 7, (sl3BasisUinv.mulVec x) a • Pi.single a (1 : ℂ)):=congr_arg sl3BasisU.mulVec h1
      _ = ∑ a : Fin 7, (sl3BasisUinv.mulVec x) a • sl3W a:=by simp only [Matrix.mulVec_sum,Matrix.mulVec_smul,sl3W]
  refine ⟨hunit, fun u v => ?_⟩
  conv_lhs=>rw [hdecomp u,hdecomp v]
  conv_rhs=>rw [hdecomp u,hdecomp v]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, octCross_sum_left, octCross_sum_right,
    octCross_smul_left, octCross_smul_right, hpres_w]
private lemma sl3Embed_injective : Function.Injective sl3Embed:=by
  intro A B hAB
  have heq : sl3Block A = sl3Block B:=by
    have h1:=congr_arg Units.val hAB
    change sl3BasisU * sl3Block A * sl3BasisUinv = sl3BasisU * sl3Block B * sl3BasisUinv at h1
    calc sl3Block A
        = (sl3BasisUinv * sl3BasisU) * sl3Block A * (sl3BasisUinv * sl3BasisU):=by rw [sl3BasisUinv_mul,Matrix.one_mul,Matrix.mul_one]
      _ = sl3BasisUinv * (sl3BasisU * sl3Block A * sl3BasisUinv) * sl3BasisU:=by simp only [Matrix.mul_assoc]
      _ = sl3BasisUinv * (sl3BasisU * sl3Block B * sl3BasisUinv) * sl3BasisU:=by rw [h1]
      _ = (sl3BasisUinv * sl3BasisU) * sl3Block B * (sl3BasisUinv * sl3BasisU):=by simp only [Matrix.mul_assoc]
      _ = sl3Block B:=by rw [sl3BasisUinv_mul,Matrix.one_mul,Matrix.mul_one]
  apply Units.ext;ext i j
  have hij:=congr_fun (congr_fun heq ⟨i.1 + 1, by omega⟩) ⟨j.1 + 1, by omega⟩
  simpa [sl3Block, show 1 ≤ i.1 + 1 by omega, show i.1 + 1 ≤ 3 by omega,
    show 1 ≤ j.1 + 1 by omega, show j.1 + 1 ≤ 3 by omega] using hij
private def mv14_i (M : Matrix (Fin 14) (Fin 14) ℤ) (v : Fin 14 → ℤ) : Fin 14 → ℤ :=
  fun i=>(List.finRange 14).foldl (fun acc k=>acc + M i k * v k) 0
private def bil14_i (u v : Fin 14 → ℤ) : ℤ :=
  (List.finRange 14).foldl (fun acc i=>acc + (List.finRange 14).foldl (fun acc2 j=>acc2 + u i * G_frob_int i j * v j) 0) 0
private lemma hmv14_i (M : Matrix (Fin 14) (Fin 14) ℤ) (v : Fin 14 → ℤ) :
    (M.map (Int.cast : ℤ → ℂ)).mulVec (fun k=>(v k : ℂ)) = fun i=>(mv14_i M v i : ℂ):=by
  funext i;simp only [mv14_i,(sum_eq_foldl_fin _).symm,Matrix.mulVec,dotProduct,Matrix.map_apply,Int.cast_sum,Int.cast_mul]
private lemma hbil14_i (u v : Fin 14 → ℤ) :
    (∑ i : Fin 14, ∑ j : Fin 14, (u i : ℂ) * G_frob i j * (v j : ℂ)) = (bil14_i u v : ℂ):=by
  simp only [bil14_i,G_frob,Matrix.map_apply,(sum_eq_foldl_fin _).symm,Int.cast_sum,Int.cast_mul]
private lemma g2AdMatrix_one : g2AdMatrix 1 = 1:=by
  ext i j
  change g2Coord (1 * g2B j * (1 : Matrix (Fin 7) (Fin 7) ℂ)⁻¹) i = (1 : Matrix (Fin 14) (Fin 14) ℂ) i j
  rw [inv_one,Matrix.one_mul,Matrix.mul_one]
  have : g2B j = g2FromCoord (Pi.single j 1):=by simp [g2FromCoord,Pi.single_apply]
  rw [this,g2Coord_g2FromCoord];simp [Matrix.one_apply,Pi.single_apply]
private lemma g2LieSubmodule_br (X : Matrix (Fin 7) (Fin 7) ℂ) (hX : X ∈ g2LieSubmodule)
    (Y : Matrix (Fin 7) (Fin 7) ℂ) (hY : Y ∈ g2LieSubmodule) : X * Y - Y * X ∈ g2LieSubmodule:=by
  intro u v
  have hXY : (X * Y).mulVec (octCross u v) =
      octCross ((X * Y).mulVec u) v + octCross (X.mulVec u) (Y.mulVec v) +
      octCross (Y.mulVec u) (X.mulVec v) + octCross u ((X * Y).mulVec v):=by
    rw [← Matrix.mulVec_mulVec, hY u v, Matrix.mulVec_add, hX, hX,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec];abel
  have hYX : (Y * X).mulVec (octCross u v) =
      octCross ((Y * X).mulVec u) v + octCross (Y.mulVec u) (X.mulVec v) +
      octCross (X.mulVec u) (Y.mulVec v) + octCross u ((Y * X).mulVec v):=by
    rw [← Matrix.mulVec_mulVec, hX u v, Matrix.mulVec_add, hY, hY,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec];abel
  rw [Matrix.sub_mulVec,hXY,hYX,Matrix.sub_mulVec,Matrix.sub_mulVec]
  have hsubL : ∀ a b c : Fin 7 → ℂ, octCross (a - b) c = octCross a c - octCross b c:=by
    intro a b c;funext i;fin_cases i<;>simp [octCross]<;>ring
  have hsubR : ∀ a b c : Fin 7 → ℂ, octCross a (b - c) = octCross a b - octCross a c:=by
    intro a b c;funext i;fin_cases i<;>simp [octCross]<;>ring
  rw [hsubL,hsubR];abel
private noncomputable def iSqrt7 : ℂ:=Complex.I * Real.sqrt 7
private lemma iSqrt7_sq : iSqrt7 * iSqrt7 = -7:=by
  unfold iSqrt7
  rw [show Complex.I * Real.sqrt 7 * (Complex.I * Real.sqrt 7) = (Complex.I * Complex.I) * ((Real.sqrt 7 : ℂ) * Real.sqrt 7) by ring,
      Complex.I_mul_I]
  have h7 : (Real.sqrt 7 : ℂ) * Real.sqrt 7 = 7:=by
    norm_cast;exact Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 7)
  rw [h7];ring
private noncomputable def bV6 (k : Fin 3) : Fin 14 → ℂ:=fun i=>(b_v6_7_int k i : ℂ) / 7
private lemma P6_bV6 (k : Fin 3) : P6_mat.mulVec (bV6 k) = bV6 k:=by
  have hd : ((List.finRange 3).all fun r=>(List.finRange 14).all fun i =>
      mv14_i P6_7_int (b_v6_7_int r) i == 7 * b_v6_7_int r i) = true:=by decide
  have hb : bV6 k = (7 : ℂ)⁻¹ • fun j=>(b_v6_7_int k j : ℂ):=by
    funext j;simp [bV6,div_eq_inv_mul]
  rw [hb,P6_mat,Matrix.smul_mulVec,Matrix.mulVec_smul,hmv14_i]
  funext i;simp only [Pi.smul_apply,smul_eq_mul]
  have hi:=beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hd k (List.mem_finRange k)) i (List.mem_finRange i))
  rw [hi];push_cast;ring
private noncomputable def vV3 (k : Fin 3) : Fin 14 → ℂ :=
  bV6 k - (iSqrt7 / 7) • T6_mat.mulVec (bV6 k)
private lemma T6_vV3 (k : Fin 3) : T6_mat.mulVec (vV3 k) = iSqrt7 • vV3 k:=by
  have hT2 : T6_mat.mulVec (T6_mat.mulVec (bV6 k)) = (-7 : ℂ) • bV6 k:=by
    rw [Matrix.mulVec_mulVec,T6_sq,Matrix.smul_mulVec,P6_bV6 k]
  unfold vV3
  rw [Matrix.mulVec_sub,Matrix.mulVec_smul,hT2,smul_sub,smul_smul,smul_smul]
  have hsq : iSqrt7 * iSqrt7 / 7 = -1:=by linear_combination iSqrt7_sq / 7
  funext i;simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination (T6_mat.mulVec (bV6 k)) i * hsq
private lemma bV6_in_V3_proj (k : Fin 3) :
    ((1 : ℂ) / 2) • (P6_mat.mulVec (bV6 k)) - (iSqrt7 / 14) • T6_mat.mulVec (bV6 k) = ((1 : ℂ) / 2) • vV3 k:=by
  rw [P6_bV6 k];unfold vV3;funext i;simp [Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring
private noncomputable def rho3Mat (g : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)) : Matrix (Fin 3) (Fin 3) ℂ :=
  let A:=g2AdMatrix (phiIrr g).1
  let norms : Fin 3 → ℂ:=![2 / 7,2,8 / 7]
  Matrix.of fun a b =>
    (∑ i, ∑ j, bV6 a i * G_frob i j * (A.mulVec (bV6 b)) j) / norms a +
    iSqrt7 * (∑ i, ∑ j, (T6_mat.mulVec (bV6 a)) i * G_frob i j * (A.mulVec (bV6 b)) j) / (7 * norms a)
private lemma bV6_orth : ∀ a b : Fin 3,
    (∑ i, ∑ j, bV6 a i * G_frob i j * bV6 b j) = if a = b then (![2 / 7,2,8 / 7] : Fin 3 → ℂ) a else 0:=by
  intro a b
  have hsum : (∑ i : Fin 14, ∑ j : Fin 14, bV6 a i * G_frob i j * bV6 b j) =
      (49 : ℂ)⁻¹ * (bil14_i (b_v6_7_int a) (b_v6_7_int b) : ℂ):=by
    rw [← hbil14_i,Finset.mul_sum];refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum];refine Finset.sum_congr rfl fun j _=>by simp only [bV6];ring
  rw [hsum]
  have hd : ∀ r s : Fin 3, bil14_i (b_v6_7_int r) (b_v6_7_int s) =
      if r = s then (![14,98,56] : Fin 3 → ℤ) r else 0:=by decide
  rw [hd a b];fin_cases a<;>fin_cases b<;>norm_num
private lemma bV6_T6_orth : ∀ a b : Fin 3,
    (∑ i, ∑ j, bV6 a i * G_frob i j * (T6_mat.mulVec (bV6 b)) j) = 0:=by
  intro a b
  have hTb : T6_mat.mulVec (bV6 b) = (7 : ℂ)⁻¹ • fun j=>(mv14_i T6_int (b_v6_7_int b) j : ℂ):=by
    have hb : bV6 b = (7 : ℂ)⁻¹ • fun j=>(b_v6_7_int b j : ℂ):=by funext j;simp [bV6,div_eq_inv_mul]
    rw [hb,T6_mat,Matrix.mulVec_smul,hmv14_i]
  rw [hTb]
  have hsum : (∑ i : Fin 14, ∑ j : Fin 14, bV6 a i * G_frob i j * ((7 : ℂ)⁻¹ • fun j=>(mv14_i T6_int (b_v6_7_int b) j : ℂ)) j) =
      (49 : ℂ)⁻¹ * (bil14_i (b_v6_7_int a) (mv14_i T6_int (b_v6_7_int b)) : ℂ):=by
    rw [← hbil14_i,Finset.mul_sum];refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum];refine Finset.sum_congr rfl fun j _=>by simp only [bV6,Pi.smul_apply,smul_eq_mul];ring
  rw [hsum]
  have hd : ∀ r s : Fin 3, bil14_i (b_v6_7_int r) (mv14_i T6_int (b_v6_7_int s)) = 0:=by decide
  rw [hd a b];simp
private lemma T6_G_skew (u v : Fin 14 → ℂ) :
    (∑ i, ∑ j, (T6_mat.mulVec u) i * G_frob i j * v j) =
    -(∑ i, ∑ j, u i * G_frob i j * (T6_mat.mulVec v) j):=by
  have hmat : T6_mat.transpose * G_frob = -(G_frob * T6_mat):=by
    have h : T6_int.transpose * G_frob_int = -(G_frob_int * T6_int):=by
      have h1 : T6_int.transpose * G_frob_int = Matrix.of (fun i j => -((List.finRange 14).foldl (fun acc k=>acc + G_frob_int i k * T6_int k j) 0)):=mat_mul_eq_of_list _ _ _ (by decide)
      rw [h1];ext i j;rw [Matrix.neg_apply,Matrix.mul_apply,sum_eq_foldl_fin];rfl
    unfold T6_mat G_frob
    rw [mat_map_transpose,mat_map_mul,mat_map_mul,h];ext i j;simp
  have hL : (∑ i, ∑ j, (T6_mat.mulVec u) i * G_frob i j * v j) =
      ∑ a, ∑ b, u a * (T6_mat.transpose * G_frob) a b * v b:=by
    simp only [Matrix.mulVec,dotProduct,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,Finset.mul_sum]
    conv_lhs=>arg 2;ext i;rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _=>Finset.sum_congr rfl fun i _=>by ring
  have hR : (∑ i, ∑ j, u i * G_frob i j * (T6_mat.mulVec v) j) =
      ∑ a, ∑ b, u a * (G_frob * T6_mat) a b * v b:=by
    simp only [Matrix.mulVec,dotProduct,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _=>Finset.sum_congr rfl fun i _=>by ring
  rw [hL,hR,hmat];simp [Finset.sum_neg_distrib]
private lemma bV6_T6_T6_orth : ∀ a b : Fin 3,
    (∑ i, ∑ j, (T6_mat.mulVec (bV6 a)) i * G_frob i j * (T6_mat.mulVec (bV6 b)) j) =
    if a = b then 7 * (![2 / 7,2,8 / 7] : Fin 3 → ℂ) a else 0:=by
  intro a b
  rw [T6_G_skew,Matrix.mulVec_mulVec,T6_sq,Matrix.smul_mulVec,P6_bV6 b]
  have : (∑ i, ∑ j, bV6 a i * G_frob i j * ((-7 : ℂ) • bV6 b) j) =
      -7 * (∑ i, ∑ j, bV6 a i * G_frob i j * bV6 b j):=by
    rw [Finset.mul_sum];refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum];refine Finset.sum_congr rfl fun j _=>by simp;ring
  rw [this,bV6_orth];by_cases h : a = b<;>simp [h]
private lemma vV3_span_V6 (w : Fin 14 → ℂ) (hw : P6_mat.mulVec w = w) :
    ∃ a b : Fin 3 → ℂ, w = (∑ k : Fin 3, a k • bV6 k) + (∑ k : Fin 3, b k • T6_mat.mulVec (bV6 k)):=by
  let basis6 : Fin 6 → Fin 14 → ℂ:=fun k =>
    if h : k.1 < 3 then bV6 ⟨k.1, h⟩ else T6_mat.mulVec (bV6 ⟨k.1 - 3, by omega⟩)
  have hmem6 : ∀ k : Fin 6, P6_mat.mulVec (basis6 k) = basis6 k:=by
    intro k;dsimp only [basis6]
    by_cases hk : k.1 < 3
    · rw [dif_pos hk];exact P6_bV6 ⟨k.1, hk⟩
    · rw [dif_neg hk,Matrix.mulVec_mulVec,P6_mul_T6]
  have horth6 : ∀ r s : Fin 6,
      (∑ i, ∑ j, basis6 r i * G_frob i j * basis6 s j) =
      if r = s then (![2 / 7,2,8 / 7,2,14,8] : Fin 6 → ℂ) r else 0:=by
    intro r s
    fin_cases r<;>fin_cases s <;>
      simp [basis6,bV6_orth,bV6_T6_orth,bV6_T6_T6_orth,T6_G_skew]<;>norm_num
  let norms6 : Fin 6 → ℂ:=![2 / 7,2,8 / 7,2,14,8]
  have hli6 : LinearIndependent ℂ basis6:=by
    rw [Fintype.linearIndependent_iff];intro c hc r
    have hdot : (∑ i, ∑ j, basis6 r i * G_frob i j * (∑ s : Fin 6, c s • basis6 s) j) = 0:=by
      rw [hc];simp
    have : (∑ i, ∑ j, basis6 r i * G_frob i j * (∑ s : Fin 6, c s • basis6 s) j) =
        c r * norms6 r:=by
      calc _ = ∑ s : Fin 6, c s * (∑ i, ∑ j, basis6 r i * G_frob i j * basis6 s j):=by
            simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
            conv_lhs=>arg 2;ext i;rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by ring
        _ = c r * norms6 r:=by
            rw [Finset.sum_eq_single r]
            · simp [horth6,norms6]
            · intro s _ hs;simp [horth6,Ne.symm hs]
            · intro h';exact absurd (Finset.mem_univ _) h'
    rw [this] at hdot
    exact (mul_eq_zero.mp hdot).resolve_right (by fin_cases r<;>norm_num [norms6])
  have hdim_range : Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin P6_mat)) ≤ 6:=by
    have hsum:=LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin P6_mat)
    have hdim8 : 8 ≤ Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin P6_mat)):=by
      have hle : LinearMap.range (Matrix.mulVecLin P8_mat) ≤ LinearMap.ker (Matrix.mulVecLin P6_mat):=by
        rintro _ ⟨v, rfl⟩;show P6_mat.mulVec (P8_mat.mulVec v) = 0
        rw [Matrix.mulVec_mulVec,P6_mul_P8,Matrix.zero_mulVec]
      calc 8 ≤ Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin P8_mat)):=by
            let cols8 : Fin 8 → Fin 14:=![0,2,3,4,6,8,9,11]
            let rows8 : Fin 8 → Fin 14:=![0,1,2,3,4,5,6,11]
            let sub8 : Matrix (Fin 8) (Fin 8) ℤ:=Matrix.of fun i j=>P8_7_int (rows8 i) (cols8 j)
            let inv8 : Matrix (Fin 8) (Fin 8) ℤ:=Matrix.of ![
![2,0,0,0,0,0,0,0],
![0,0,7,0,1,0,0,0],
![0,0,0,2,0,0,0,0],
![0,0,0,0,2,0,0,0],
![0,-4,0,0,0,0,2,0],
![-1,0,0,0,0,7,0,0],
![0,-10,0,0,0,0,-2,0],
![0,0,0,0,0,0,0,2]
            ]
            have hinv8 : inv8 * sub8 = (14 : ℤ) • 1:=mat_mul_eq_of_list _ _ _ (by decide)
            have hli8 : LinearIndependent ℂ (fun j : Fin 8=>P8_mat.mulVec (Pi.single (cols8 j) 1)):=by
              rw [Fintype.linearIndependent_iff];intro c hc
              have hzero : (sub8.map (Int.cast : ℤ → ℂ)).mulVec c = 0:=by
                funext i
                have hi:=congr_fun hc (rows8 i)
                simp only [P8_mat, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.map_apply,
                  smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
                  Finset.mem_univ, ↓reduceIte, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hi
                have : (7 : ℂ)⁻¹ * (∑ j : Fin 8, c j * (P8_7_int (rows8 i) (cols8 j) : ℂ)) = 0:=by
                  rw [Finset.mul_sum];convert hi using 1;refine Finset.sum_congr rfl fun j _=>by ring
                have hsum0:=(mul_eq_zero.mp this).resolve_left (by norm_num)
                simpa [sub8,Matrix.mulVec,dotProduct,mul_comm] using hsum0
              have hm:=congr_arg ((inv8.map (Int.cast : ℤ → ℂ)).mulVec) hzero
              rw [Matrix.mulVec_mulVec,Matrix.mulVec_zero] at hm
              have hcast : inv8.map (Int.cast : ℤ → ℂ) * sub8.map (Int.cast : ℤ → ℂ) = (14 : ℂ) • 1:=by
                ext i j
                have:=congr_arg (Int.cast : ℤ → ℂ) (congr_fun (congr_fun hinv8 i) j)
                simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
                  smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_ofNat, Int.cast_ite, Int.cast_one, Int.cast_zero] at this ⊢
                exact this
              rw [hcast,Matrix.smul_mulVec,Matrix.one_mulVec] at hm
              exact congr_fun ((smul_eq_zero.mp hm).resolve_left (by norm_num))
            have hle_sp : Submodule.span ℂ (Set.range fun j : Fin 8=>P8_mat.mulVec (Pi.single (cols8 j) 1)) ≤
                LinearMap.range (Matrix.mulVecLin P8_mat):=by
              rw [Submodule.span_le];rintro _ ⟨j, rfl⟩;exact ⟨_, rfl⟩
            have hge:=Submodule.finrank_mono hle_sp
            rw [finrank_span_eq_card hli8,Fintype.card_fin] at hge
            exact hge
        _ ≤ Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin P6_mat)):=Submodule.finrank_mono hle
    have h14 : Module.finrank ℂ (Fin 14 → ℂ) = 14:=Module.finrank_fin_fun ℂ
    omega
  have hspan_eq : Submodule.span ℂ (Set.range basis6) = LinearMap.range (Matrix.mulVecLin P6_mat):=by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Submodule.span_le];rintro _ ⟨k, rfl⟩;exact ⟨basis6 k, hmem6 k⟩
    · rw [finrank_span_eq_card hli6,Fintype.card_fin];exact hdim_range
  have hw_in : w ∈ Submodule.span ℂ (Set.range basis6):=by rw [hspan_eq];exact ⟨w, hw⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at hw_in
  obtain ⟨c, hc⟩:=hw_in
  refine ⟨fun k=>c ⟨k.1, by omega⟩, fun k=>c ⟨k.1 + 3, by omega⟩, ?_⟩
  rw [← hc,Fin.sum_univ_six,Fin.sum_univ_three,Fin.sum_univ_three]
  simp [basis6];abel
private lemma rho3_action (g : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)) (k : Fin 3) :
    (g2AdMatrix (phiIrr g).1).mulVec (vV3 k) = ∑ a : Fin 3, rho3Mat g a k • vV3 a:=by
  set A:=g2AdMatrix (phiIrr g).1
  have hcomm_T6 : A * T6_mat = T6_mat * A:=by
    let H : Subgroup (Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)) :=
      { carrier:={ y | g2AdMatrix (phiIrr y).1 * T6_mat = T6_mat * g2AdMatrix (phiIrr y).1 }
        one_mem':=by
          change g2AdMatrix (phiIrr 1).1 * T6_mat = T6_mat * g2AdMatrix (phiIrr 1).1
          rw [map_one,Units.val_one,g2AdMatrix_one,Matrix.one_mul,Matrix.mul_one]
        mul_mem':=fun {a b} ha hb=>by
          change g2AdMatrix (phiIrr (a * b)).1 * T6_mat = T6_mat * g2AdMatrix (phiIrr (a * b)).1
          rw [map_mul, Units.val_mul, g2AdMatrix_mul (phiIrr_isG2 a) (phiIrr_isG2 b),
              Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
        inv_mem':=fun {a} ha=>by
          have h1 : g2AdMatrix (phiIrr a).1 * g2AdMatrix (phiIrr a⁻¹).1 = 1:=by
            rw [← g2AdMatrix_mul (phiIrr_isG2 a) (phiIrr_isG2 a⁻¹), show (phiIrr a).1 * (phiIrr a⁻¹).1 = 1 by change (phiIrr a * phiIrr a⁻¹).1 = 1;rw [← map_mul,mul_inv_cancel,map_one];rfl, g2AdMatrix_one]
          have h2 : g2AdMatrix (phiIrr a⁻¹).1 * g2AdMatrix (phiIrr a).1 = 1:=by
            rw [← g2AdMatrix_mul (phiIrr_isG2 a⁻¹) (phiIrr_isG2 a), show (phiIrr a⁻¹).1 * (phiIrr a).1 = 1 by change (phiIrr a⁻¹ * phiIrr a).1 = 1;rw [← map_mul,inv_mul_cancel,map_one];rfl, g2AdMatrix_one]
          calc g2AdMatrix (phiIrr a⁻¹).1 * T6_mat
              = g2AdMatrix (phiIrr a⁻¹).1 * T6_mat * (g2AdMatrix (phiIrr a).1 * g2AdMatrix (phiIrr a⁻¹).1):=by rw [h1,Matrix.mul_one]
            _ = g2AdMatrix (phiIrr a⁻¹).1 * (T6_mat * g2AdMatrix (phiIrr a).1) * g2AdMatrix (phiIrr a⁻¹).1:=by simp only [Matrix.mul_assoc]
            _ = (g2AdMatrix (phiIrr a⁻¹).1 * g2AdMatrix (phiIrr a).1) * T6_mat * g2AdMatrix (phiIrr a⁻¹).1:=by rw [← ha];simp only [Matrix.mul_assoc]
            _ = T6_mat * g2AdMatrix (phiIrr a⁻¹).1:=by rw [h2,Matrix.one_mul] }
    have hall : ∀ x : SL27, sl27ToGL32 x ∈ H:=by
      have hle : Subgroup.closure ({sl27S, sl27T} : Set SL27) ≤ H.comap sl27ToGL32:=by
        rw [Subgroup.closure_le];intro x hx;rcases hx with rfl | rfl
        · change g2AdMatrix (phiIrr (sl27ToGL32 sl27S)).1 * T6_mat = _
          rw [phiIrr_apply_sl27,g2AdMatrix_S,T6_comm_S]
        · change g2AdMatrix (phiIrr (sl27ToGL32 sl27T)).1 * T6_mat = _
          rw [phiIrr_apply_sl27,g2AdMatrix_T,T6_comm_T]
      rw [sl27_gen] at hle;exact fun x=>hle (Subgroup.mem_top x)
    obtain ⟨x, rfl⟩:=sl27ToGL32_surjective g;exact hall x
  have hcomm_P6 : A * P6_mat = P6_mat * A:=by
    have h1 : A * (T6_mat * T6_mat) = (T6_mat * T6_mat) * A:=by
      rw [← Matrix.mul_assoc,hcomm_T6,Matrix.mul_assoc,hcomm_T6,← Matrix.mul_assoc]
    rw [T6_sq,Matrix.mul_smul,Matrix.smul_mul] at h1
    exact smul_right_injective _ (by norm_num : (-7 : ℂ) ≠ 0) h1
  have hAb_in : P6_mat.mulVec (A.mulVec (bV6 k)) = A.mulVec (bV6 k):=by
    rw [Matrix.mulVec_mulVec,← hcomm_P6,← Matrix.mulVec_mulVec,P6_bV6 k]
  obtain ⟨c, d, hcd⟩:=vV3_span_V6 (A.mulVec (bV6 k)) hAb_in
  have hc_val : ∀ a : Fin 3, c a = (∑ i, ∑ j, bV6 a i * G_frob i j * (A.mulVec (bV6 k)) j) / (![2 / 7,2,8 / 7] : Fin 3 → ℂ) a:=by
    intro a;rw [hcd]
    have : (∑ i, ∑ j, bV6 a i * G_frob i j * ((∑ r : Fin 3, c r • bV6 r) + (∑ r : Fin 3, d r • T6_mat.mulVec (bV6 r))) j) =
        c a * (![2 / 7,2,8 / 7] : Fin 3 → ℂ) a:=by
      simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      have h1 : (∑ i, ∑ j, ∑ r : Fin 3, bV6 a i * G_frob i j * (c r * bV6 r j)) =
          ∑ r : Fin 3, c r * (∑ i, ∑ j, bV6 a i * G_frob i j * bV6 r j):=by
        conv_lhs=>arg 2;ext i;rw [Finset.sum_comm]
        rw [Finset.sum_comm];refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum];refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum];refine Finset.sum_congr rfl fun j _=>by ring
      have h2 : (∑ i, ∑ j, ∑ r : Fin 3, bV6 a i * G_frob i j * (d r * (T6_mat.mulVec (bV6 r)) j)) = 0:=by
        conv_lhs=>arg 2;ext i;rw [Finset.sum_comm]
        rw [Finset.sum_comm];refine Finset.sum_eq_zero fun r _ => ?_
        calc (∑ i, ∑ j, bV6 a i * G_frob i j * (d r * (T6_mat.mulVec (bV6 r)) j))
            = d r * (∑ i, ∑ j, bV6 a i * G_frob i j * (T6_mat.mulVec (bV6 r)) j):=by
              rw [Finset.mul_sum];refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum];refine Finset.sum_congr rfl fun j _=>by ring
          _ = 0:=by rw [bV6_T6_orth,mul_zero]
      rw [h1,h2,add_zero,Finset.sum_eq_single a]
      · simp [bV6_orth]
      · intro r _ hr;simp [bV6_orth,Ne.symm hr]
      · intro h';exact absurd (Finset.mem_univ _) h'
    rw [this,mul_div_cancel_right₀];fin_cases a<;>norm_num
  have hd_val : ∀ a : Fin 3, d a = (∑ i, ∑ j, (T6_mat.mulVec (bV6 a)) i * G_frob i j * (A.mulVec (bV6 k)) j) / (7 * (![2 / 7,2,8 / 7] : Fin 3 → ℂ) a):=by
    intro a;rw [hcd]
    have : (∑ i, ∑ j, (T6_mat.mulVec (bV6 a)) i * G_frob i j * ((∑ r : Fin 3, c r • bV6 r) + (∑ r : Fin 3, d r • T6_mat.mulVec (bV6 r))) j) =
        d a * (7 * (![2 / 7,2,8 / 7] : Fin 3 → ℂ) a):=by
      simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      have h1 : (∑ i, ∑ j, ∑ r : Fin 3, (T6_mat.mulVec (bV6 a)) i * G_frob i j * (c r * bV6 r j)) = 0:=by
        conv_lhs=>arg 2;ext i;rw [Finset.sum_comm]
        rw [Finset.sum_comm];refine Finset.sum_eq_zero fun r _ => ?_
        calc _ = c r * (∑ i, ∑ j, (T6_mat.mulVec (bV6 a)) i * G_frob i j * bV6 r j):=by
              rw [Finset.mul_sum];refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum];refine Finset.sum_congr rfl fun j _=>by ring
          _ = 0:=by rw [T6_G_skew,bV6_T6_orth,neg_zero,mul_zero]
      have h2 : (∑ i, ∑ j, ∑ r : Fin 3, (T6_mat.mulVec (bV6 a)) i * G_frob i j * (d r * (T6_mat.mulVec (bV6 r)) j)) =
          ∑ r : Fin 3, d r * (∑ i, ∑ j, (T6_mat.mulVec (bV6 a)) i * G_frob i j * (T6_mat.mulVec (bV6 r)) j):=by
        conv_lhs=>arg 2;ext i;rw [Finset.sum_comm]
        rw [Finset.sum_comm];refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum];refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum];refine Finset.sum_congr rfl fun j _=>by ring
      rw [h1,zero_add,h2,Finset.sum_eq_single a]
      · simp [bV6_T6_T6_orth]
      · intro r _ hr;simp [bV6_T6_T6_orth,Ne.symm hr]
      · intro h';exact absurd (Finset.mem_univ _) h'
    rw [this,mul_div_cancel_right₀];fin_cases a<;>norm_num
  have hAv : A.mulVec (vV3 k) = ∑ a : Fin 3, (c a + iSqrt7 * d a) • vV3 a:=by
    unfold vV3
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_mulVec,hcomm_T6,← Matrix.mulVec_mulVec,hcd]
    simp only [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul,
      smul_add, Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]
    have hT2 : ∀ a : Fin 3, T6_mat.mulVec (T6_mat.mulVec (bV6 a)) = (-7 : ℂ) • bV6 a:=fun a=>by
      rw [Matrix.mulVec_mulVec,T6_sq,Matrix.smul_mulVec,P6_bV6 a]
    simp only [hT2,smul_smul,smul_sub]
    have hsq : iSqrt7 * (iSqrt7 / 7) + 1 = 0:=by linear_combination iSqrt7_sq / 7
    funext i;simp only [Pi.sub_apply,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Fin.sum_univ_three]
    linear_combination (d 0 * (T6_mat.mulVec (bV6 0)) i + d 1 * (T6_mat.mulVec (bV6 1)) i + d 2 * (T6_mat.mulVec (bV6 2)) i) * hsq
  rw [hAv];refine Finset.sum_congr rfl fun a _ => ?_
  congr 1;simp only [rho3Mat,Matrix.of_apply,hc_val,hd_val];ring
private lemma vV3_li : LinearIndependent ℂ vV3:=by
  rw [Fintype.linearIndependent_iff];intro c hc r
  have hdot:=congr_arg (fun w => ∑ i, ∑ j, bV6 r i * G_frob i j * w j) hc
  simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero] at hdot
  have h1 : ∀ a b : Fin 3,
      (∑ i, ∑ j, bV6 a i * G_frob i j * vV3 b j) = if a = b then (![2 / 7,2,8 / 7] : Fin 3 → ℂ) a else 0:=by
    intro a b;unfold vV3
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib]
    have ht : (∑ i, ∑ j, bV6 a i * G_frob i j * (iSqrt7 / 7 * (T6_mat.mulVec (bV6 b)) j)) = 0:=by
      calc _ = (iSqrt7 / 7) * (∑ i, ∑ j, bV6 a i * G_frob i j * (T6_mat.mulVec (bV6 b)) j):=by
            rw [Finset.mul_sum];refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum];refine Finset.sum_congr rfl fun j _=>by ring
        _ = 0:=by rw [bV6_T6_orth,mul_zero]
    rw [ht,sub_zero,bV6_orth]
  have hsum : (∑ i, ∑ j, bV6 r i * G_frob i j * (∑ k : Fin 3, c k • vV3 k) j) =
      c r * (![2 / 7,2,8 / 7] : Fin 3 → ℂ) r:=by
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    conv_lhs=>arg 2;ext i;rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single r]
    · calc _ = c r * (∑ i, ∑ j, bV6 r i * G_frob i j * vV3 r j):=by
            rw [Finset.mul_sum];refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum];refine Finset.sum_congr rfl fun j _=>by ring
        _ = _:=by simp [h1]
    · intro k _ hk
      calc _ = c k * (∑ i, ∑ j, bV6 r i * G_frob i j * vV3 k j):=by
            rw [Finset.mul_sum];refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum];refine Finset.sum_congr rfl fun j _=>by ring
        _ = 0:=by simp [h1,Ne.symm hk]
    · intro h';exact absurd (Finset.mem_univ _) h'
  rw [hsum] at hdot
  exact (mul_eq_zero.mp hdot).resolve_right (by fin_cases r<;>norm_num)
private lemma rho3Mat_one : rho3Mat 1 = 1:=by
  have h:=fun k=>rho3_action 1 k
  have hAd1 : g2AdMatrix (phiIrr 1).1 = 1:=by rw [map_one,Units.val_one,g2AdMatrix_one]
  ext a b
  have hb:=h b;rw [hAd1,Matrix.one_mulVec] at hb
  have hdiff : ∑ r : Fin 3, (rho3Mat 1 r b - if r = b then 1 else 0) • vV3 r = 0:=by
    simp only [sub_smul,Finset.sum_sub_distrib,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    exact sub_eq_zero.mpr hb.symm
  have:=(Fintype.linearIndependent_iff.mp vV3_li) _ hdiff a
  simpa [Matrix.one_apply] using sub_eq_zero.mp this
private lemma rho3Mat_mul (g h : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)) :
    rho3Mat (g * h) = rho3Mat g * rho3Mat h:=by
  ext a b
  have h1:=rho3_action (g * h) b
  have h2:=rho3_action h b
  have hAd : g2AdMatrix (phiIrr (g * h)).1 = g2AdMatrix (phiIrr g).1 * g2AdMatrix (phiIrr h).1:=by
    rw [map_mul,Units.val_mul];exact g2AdMatrix_mul (phiIrr_isG2 g) (phiIrr_isG2 h)
  rw [hAd,← Matrix.mulVec_mulVec,h2,Matrix.mulVec_sum] at h1
  simp only [Matrix.mulVec_smul,rho3_action,Finset.smul_sum,smul_smul] at h1
  have hswap : (∑ r : Fin 3, ∑ s : Fin 3, (rho3Mat h r b * rho3Mat g s r) • vV3 s) =
      ∑ s : Fin 3, (rho3Mat g * rho3Mat h) s b • vV3 s:=by
    rw [Finset.sum_comm];refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_smul];congr 1;simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _=>mul_comm _ _
  rw [hswap] at h1
  have hdiff : ∑ s : Fin 3, (rho3Mat (g * h) s b - (rho3Mat g * rho3Mat h) s b) • vV3 s = 0:=by
    simp only [sub_smul,Finset.sum_sub_distrib];exact sub_eq_zero.mpr h1.symm
  exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp vV3_li) _ hdiff a)
private noncomputable def rho3 : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2) →* Matrix.GeneralLinearGroup (Fin 3) ℂ where
  toFun:=fun g => ⟨rho3Mat g, rho3Mat g⁻¹,
    by rw [← rho3Mat_mul,mul_inv_cancel,rho3Mat_one],
    by rw [← rho3Mat_mul,inv_mul_cancel,rho3Mat_one]⟩
  map_one':=Units.ext rho3Mat_one
  map_mul':=fun g h=>Units.ext (rho3Mat_mul g h)
private lemma rho3Mat_of_int4 (A4 : Matrix (Fin 14) (Fin 14) ℤ)
    (g : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2))
    (hA : g2AdMatrix (phiIrr g).1 = (4 : ℂ)⁻¹ • A4.map (Int.cast : ℤ → ℂ)) (a b : Fin 3) :
    rho3Mat g a b =
      (196 : ℂ)⁻¹ * (bil14_i (b_v6_7_int a) (mv14_i A4 (b_v6_7_int b)) : ℂ) / (![2 / 7,2,8 / 7] : Fin 3 → ℂ) a +
      iSqrt7 * ((196 : ℂ)⁻¹ * (bil14_i (mv14_i T6_int (b_v6_7_int a)) (mv14_i A4 (b_v6_7_int b)) : ℂ)) / (7 * (![2 / 7,2,8 / 7] : Fin 3 → ℂ) a):=by
  have hb : ∀ r : Fin 3, bV6 r = (7 : ℂ)⁻¹ • fun j=>(b_v6_7_int r j : ℂ):=fun r=>by funext j;simp [bV6,div_eq_inv_mul]
  have hAb : (g2AdMatrix (phiIrr g).1).mulVec (bV6 b) = (28 : ℂ)⁻¹ • fun j=>(mv14_i A4 (b_v6_7_int b) j : ℂ):=by
    rw [hA,hb b,Matrix.smul_mulVec,Matrix.mulVec_smul,hmv14_i,smul_smul];congr 1;norm_num
  have hTa : T6_mat.mulVec (bV6 a) = (7 : ℂ)⁻¹ • fun j=>(mv14_i T6_int (b_v6_7_int a) j : ℂ):=by
    rw [T6_mat,hb a,Matrix.mulVec_smul,hmv14_i]
  have hs1 : (∑ i : Fin 14, ∑ j : Fin 14, bV6 a i * G_frob i j * ((g2AdMatrix (phiIrr g).1).mulVec (bV6 b)) j) =
      (196 : ℂ)⁻¹ * (bil14_i (b_v6_7_int a) (mv14_i A4 (b_v6_7_int b)) : ℂ):=by
    rw [hAb,← hbil14_i,Finset.mul_sum];refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum];refine Finset.sum_congr rfl fun j _=>by simp only [bV6,Pi.smul_apply,smul_eq_mul];ring
  have hs2 : (∑ i : Fin 14, ∑ j : Fin 14, (T6_mat.mulVec (bV6 a)) i * G_frob i j * ((g2AdMatrix (phiIrr g).1).mulVec (bV6 b)) j) =
      (196 : ℂ)⁻¹ * (bil14_i (mv14_i T6_int (b_v6_7_int a)) (mv14_i A4 (b_v6_7_int b)) : ℂ):=by
    rw [hTa,hAb,← hbil14_i,Finset.mul_sum];refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum];refine Finset.sum_congr rfl fun j _=>by simp only [Pi.smul_apply,smul_eq_mul];ring
  simp only [rho3Mat,Matrix.of_apply,hs1,hs2]
private lemma rho3_S_det : (rho3 (sl27ToGL32 sl27S)).1.det = 1:=by
  have hA : g2AdMatrix (phiIrr (sl27ToGL32 sl27S)).1 = (4 : ℂ)⁻¹ • AdS4_int.map (Int.cast : ℤ → ℂ):=by
    rw [phiIrr_apply_sl27,g2AdMatrix_S];rfl
  have h1 : ∀ a b : Fin 3, bil14_i (b_v6_7_int a) (mv14_i AdS4_int (b_v6_7_int b)) =
      (![![-28,0,28], ![0,-196,-196], ![28,-196,0]] : Fin 3 → Fin 3 → ℤ) a b:=by decide
  have h2 : ∀ a b : Fin 3, bil14_i (mv14_i T6_int (b_v6_7_int a)) (mv14_i AdS4_int (b_v6_7_int b)) =
      (![![0,196,-196], ![-196,0,-196], ![196,196,0]] : Fin 3 → Fin 3 → ℤ) a b:=by decide
  have hS : rho3Mat (sl27ToGL32 sl27S) = Matrix.of ![
![-1 / 2,iSqrt7 / 2,1 / 2 - iSqrt7 / 2],
![-iSqrt7 / 14,-1 / 2,-1 / 2 - iSqrt7 / 14],
![1 / 8 + iSqrt7 / 8,-7 / 8 + iSqrt7 / 8,0]
  ]:=by
    ext a b;rw [rho3Mat_of_int4 AdS4_int _ hA a b,h1 a b,h2 a b]
    fin_cases a<;>fin_cases b<;>norm_num<;>ring
  change (rho3Mat (sl27ToGL32 sl27S)).det = 1
  rw [hS,Matrix.det_fin_three]
  simp only [Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  ring_nf
  have hi2 : iSqrt7 ^ 2 = -7:=by rw [sq,iSqrt7_sq]
  have hi3 : iSqrt7 ^ 3 = -7 * iSqrt7:=by rw [pow_succ,hi2]
  simp only [hi2,hi3]
  ring
private lemma rho3_T_det : (rho3 (sl27ToGL32 sl27T)).1.det = 1:=by
  have hA : g2AdMatrix (phiIrr (sl27ToGL32 sl27T)).1 = (4 : ℂ)⁻¹ • AdT4_int.map (Int.cast : ℤ → ℂ):=by
    rw [phiIrr_apply_sl27,g2AdMatrix_T];rfl
  have h1 : ∀ a b : Fin 3, bil14_i (b_v6_7_int a) (mv14_i AdT4_int (b_v6_7_int b)) =
      (![![-28,0,-28], ![98,-98,0], ![42,-98,56]] : Fin 3 → Fin 3 → ℤ) a b:=by decide
  have h2 : ∀ a b : Fin 3, bil14_i (mv14_i T6_int (b_v6_7_int a)) (mv14_i AdT4_int (b_v6_7_int b)) =
      (![![0,196,196], ![98,686,0], ![-98,-294,392]] : Fin 3 → Fin 3 → ℤ) a b:=by decide
  have hT : rho3Mat (sl27ToGL32 sl27T) = Matrix.of ![
![-1 / 2,iSqrt7 / 2,-1 / 2 + iSqrt7 / 2],
![1 / 4 + iSqrt7 / 28,-1 / 4 + iSqrt7 / 4,0],
![3 / 16 - iSqrt7 / 16,-7 / 16 - 3 * iSqrt7 / 16,1 / 4 + iSqrt7 / 4]
  ]:=by
    ext a b;rw [rho3Mat_of_int4 AdT4_int _ hA a b,h1 a b,h2 a b]
    fin_cases a<;>fin_cases b<;>norm_num<;>ring
  change (rho3Mat (sl27ToGL32 sl27T)).det = 1
  rw [hT,Matrix.det_fin_three]
  simp only [Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  ring_nf
  have hi2 : iSqrt7 ^ 2 = -7:=by rw [sq,iSqrt7_sq]
  have hi3 : iSqrt7 ^ 3 = -7 * iSqrt7:=by rw [pow_succ,hi2]
  simp only [hi2,hi3]
  ring
private lemma rho3_det_one (g : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)) : (rho3 g).1.det = 1:=by
  let H : Subgroup SL27 :=
    { carrier:={ x | (rho3 (sl27ToGL32 x)).1.det = 1 }
      one_mem':=by simp [map_one]
      mul_mem':=fun {a b} ha hb=>by
        change (rho3 (sl27ToGL32 a)).1.det = 1 at ha
        change (rho3 (sl27ToGL32 b)).1.det = 1 at hb
        change (rho3 (sl27ToGL32 (a * b))).1.det = 1
        simp [map_mul,Matrix.det_mul,ha,hb]
      inv_mem':=fun {a} ha=>by
        change (rho3 (sl27ToGL32 a)).1.det = 1 at ha
        have h : (rho3 (sl27ToGL32 a)).1 * (rho3 (sl27ToGL32 a⁻¹)).1 = 1:=by
          change (rho3 (sl27ToGL32 a) * rho3 (sl27ToGL32 a⁻¹)).1 = 1
          rw [← map_mul,← map_mul,mul_inv_cancel,map_one,map_one];rfl
        have hd:=congr_arg Matrix.det h
        rw [Matrix.det_mul,ha,one_mul,Matrix.det_one] at hd;exact hd }
  have hle : Subgroup.closure ({sl27S, sl27T} : Set SL27) ≤ H:=by
    rw [Subgroup.closure_le];intro x hx;rcases hx with rfl | rfl
    · exact rho3_S_det
    · exact rho3_T_det
  rw [sl27_gen] at hle
  obtain ⟨x, rfl⟩:=sl27ToGL32_surjective g;exact hle (Subgroup.mem_top x)
private lemma rho3_injective : Function.Injective rho3:=by
  rw [injective_iff_map_eq_one];intro g hg
  have hmat : rho3Mat g = 1:=congr_arg Units.val hg
  set A:=g2AdMatrix (phiIrr g).1
  have hfix_v : ∀ k : Fin 3, A.mulVec (vV3 k) = vV3 k:=fun k=>by
    have:=rho3_action g k;rw [hmat] at this;simpa [Matrix.one_apply] using this
  have hfix_b : ∀ k : Fin 3, A.mulVec (bV6 k) = bV6 k ∧ A.mulVec (T6_mat.mulVec (bV6 k)) = T6_mat.mulVec (bV6 k):=by
    intro k
    have hAr : ∀ r s, (A r s).im = 0:=fun r s =>
      Complex.conj_eq_iff_im.mp (g2AdMatrix_real (phiIrr_real g) (phiIrr_orth g) r s)
    have hb : ∀ r, (bV6 k r).im = 0:=fun r=>by simp [bV6]
    have hT : ∀ r, (T6_mat.mulVec (bV6 k) r).im = 0:=fun r=>by
      simp only [T6_mat, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.im_sum, Complex.mul_im,
        Complex.intCast_im, zero_mul, hb, mul_zero, add_zero, Finset.sum_const_zero]
    have hAb : ∀ r, (A.mulVec (bV6 k) r).im = 0:=fun r=>by
      simp only [Matrix.mulVec,dotProduct,Complex.im_sum,Complex.mul_im,hAr,hb,zero_mul,mul_zero,add_zero,Finset.sum_const_zero]
    have hATb : ∀ r, (A.mulVec (T6_mat.mulVec (bV6 k)) r).im = 0:=fun r=>by
      change (∑ x, A r x * (T6_mat.mulVec (bV6 k)) x).im = 0
      rw [Complex.im_sum];refine Finset.sum_eq_zero fun x _=>by
        rw [Complex.mul_im,hAr,hT,zero_mul,mul_zero,add_zero]
    have hre_c : (iSqrt7 / 7).re = 0:=by
      simp [iSqrt7,div_eq_mul_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    have him_c : (iSqrt7 / 7).im = Real.sqrt 7 / 7:=by
      simp [iSqrt7,div_eq_mul_inv,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    have hfv:=hfix_v k;unfold vV3 at hfv
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul] at hfv
    constructor<;>funext i
    · have hi:=congr_arg Complex.re (congr_fun hfv i)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.sub_re, Complex.mul_re,
        hre_c, hATb i, hT i, zero_mul, mul_zero, sub_zero] at hi
      apply Complex.ext
      · exact hi
      · rw [hAb i,hb i]
    · have hi:=congr_arg Complex.im (congr_fun hfv i)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.sub_im, Complex.mul_im,
        hAb i, hb i, hre_c, him_c, hATb i, hT i, zero_mul, mul_zero, add_zero, zero_sub] at hi
      have hc_ne : -(Real.sqrt 7 / 7) ≠ 0:=neg_ne_zero.mpr (div_ne_zero (by positivity) (by norm_num))
      have heq:=mul_left_cancel₀ hc_ne (by linarith : -(Real.sqrt 7 / 7) * (A.mulVec (T6_mat.mulVec (bV6 k)) i).re = -(Real.sqrt 7 / 7) * (T6_mat.mulVec (bV6 k) i).re)
      apply Complex.ext
      · exact heq
      · rw [hATb i,hT i]
  let Lfix : Submodule ℂ (Matrix (Fin 7) (Fin 7) ℂ) :=
    { carrier:={ X | X ∈ g2LieSubmodule ∧ (phiIrr g).1 * X * (phiIrr g).1⁻¹ = X }
      zero_mem' := ⟨g2LieSubmodule.zero_mem, by simp⟩
      add_mem':=fun {X Y} hX hY => ⟨g2LieSubmodule.add_mem hX.1 hY.1, by simp [Matrix.mul_add,Matrix.add_mul,hX.2,hY.2]⟩
      smul_mem':=fun c {X} hX => ⟨g2LieSubmodule.smul_mem c hX.1, by simp [Matrix.mul_smul,Matrix.smul_mul,hX.2]⟩ }
  have hLfix_V6 : ∀ w : Fin 14 → ℂ, P6_mat.mulVec w = w → g2FromCoord w ∈ Lfix:=by
    intro w hw
    obtain ⟨c, d, rfl⟩:=vV3_span_V6 w hw
    set w0 : Fin 14 → ℂ:=(∑ k : Fin 3, c k • bV6 k) + (∑ k : Fin 3, d k • T6_mat.mulVec (bV6 k))
    have hAw : A.mulVec w0 = w0:=by
      simp [w0,Matrix.mulVec_add,Matrix.mulVec_sum,Matrix.mulVec_smul,hfix_b]
    refine ⟨g2FromCoord_mem w0, ?_⟩
    have:=g2AdMatrix_mulVec (phiIrr_isG2 g) (g2FromCoord_mem w0)
    rw [g2Coord_g2FromCoord] at this
    rw [← g2FromCoord_g2Coord (conj_mem_g2 (phiIrr_isG2 g) (g2FromCoord_mem w0)),← this,hAw]
  have hLfix_br : ∀ X ∈ Lfix, ∀ Y ∈ Lfix, X * Y - Y * X ∈ Lfix:=by
    intro X hX Y hY
    refine ⟨g2LieSubmodule_br X hX.1 Y hY.1, ?_⟩
    have hg_u:=(Matrix.isUnit_iff_isUnit_det _).mp (phiIrr_isG2 g).1
    have hinv_g : (phiIrr g).1⁻¹ * (phiIrr g).1 = 1:=Matrix.nonsing_inv_mul _ hg_u
    calc (phiIrr g).1 * (X * Y - Y * X) * (phiIrr g).1⁻¹
        = ((phiIrr g).1 * X * (phiIrr g).1⁻¹) * ((phiIrr g).1 * Y * (phiIrr g).1⁻¹) -
          ((phiIrr g).1 * Y * (phiIrr g).1⁻¹) * ((phiIrr g).1 * X * (phiIrr g).1⁻¹):=by
          simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
          congr 1<;>rw [← Matrix.mul_assoc (phiIrr g).1⁻¹ (phiIrr g).1,hinv_g,Matrix.one_mul]
      _ = X * Y - Y * X:=by rw [hX.2,hY.2]
  let Lgen : Submodule ℂ (Matrix (Fin 7) (Fin 7) ℂ) :=
    sInf { L | L ≤ g2LieSubmodule ∧ (∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L) ∧
      (∀ w, P6_mat.mulVec w = w → g2FromCoord w ∈ L) }
  have hLgen_le_fix : Lgen ≤ Lfix:=sInf_le ⟨fun _ h=>h.1, hLfix_br, hLfix_V6⟩
  have hLgen_eq : Lgen = g2LieSubmodule:=by
    refine (phiIrr_isLiePrimitive Lgen ?_ ?_ ?_).resolve_left ?_
    · exact sInf_le ⟨le_rfl, g2LieSubmodule_br, fun _ _=>g2FromCoord_mem _⟩
    · intro X hX Y hY
      exact Submodule.mem_sInf.mpr fun L hL=>hL.2.1 X (Submodule.mem_sInf.mp hX L hL) Y (Submodule.mem_sInf.mp hY L hL)
    · rintro _ ⟨gy, rfl⟩ X hX
      refine Submodule.mem_sInf.mpr fun L hL => ?_
      let L' : Submodule ℂ (Matrix (Fin 7) (Fin 7) ℂ) :=
        { carrier:={ Z | (phiIrr gy).1 * Z * (phiIrr gy).1⁻¹ ∈ L }
          zero_mem':=by simp [L.zero_mem]
          add_mem':=fun {a b} ha hb=>by simp [Matrix.mul_add,Matrix.add_mul,L.add_mem ha hb]
          smul_mem':=fun c {a} ha=>by simp [Matrix.mul_smul,Matrix.smul_mul,L.smul_mem c ha] }
      have hL'_ok : L' ∈ { L | L ≤ g2LieSubmodule ∧ (∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L) ∧
          (∀ w, P6_mat.mulVec w = w → g2FromCoord w ∈ L) }:=by
        refine ⟨fun Z hZ => ?_, fun a ha b hb => ?_, fun w hw => ?_⟩
        · have:=conj_mem_g2 (phiIrr_isG2 gy⁻¹) (hL.1 hZ)
          have hmul : (phiIrr gy⁻¹).1 * ((phiIrr gy).1 * Z * (phiIrr gy).1⁻¹) * (phiIrr gy⁻¹).1⁻¹ = Z:=by
            have h1 : (phiIrr gy⁻¹).1 * (phiIrr gy).1 = 1:=by
              change (phiIrr gy⁻¹ * phiIrr gy).1 = 1;rw [← map_mul,inv_mul_cancel,map_one];rfl
            have h2 : (phiIrr gy).1⁻¹ * (phiIrr gy⁻¹).1⁻¹ = 1:=by
              rw [show (phiIrr gy⁻¹).1⁻¹ = (phiIrr gy).1 by simp [← Units.val_inv_eq_inv_val,map_inv]]
              exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (phiIrr_isG2 gy).1)
            calc _ = ((phiIrr gy⁻¹).1 * (phiIrr gy).1) * Z * ((phiIrr gy).1⁻¹ * (phiIrr gy⁻¹).1⁻¹):=by simp only [Matrix.mul_assoc]
              _ = Z:=by rw [h1,h2,Matrix.one_mul,Matrix.mul_one]
          rwa [hmul] at this
        · show (phiIrr gy).1 * (a * b - b * a) * (phiIrr gy).1⁻¹ ∈ L
          have hinv_g : (phiIrr gy).1⁻¹ * (phiIrr gy).1 = 1 :=
            Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (phiIrr_isG2 gy).1)
          have heq : (phiIrr gy).1 * (a * b - b * a) * (phiIrr gy).1⁻¹ =
              ((phiIrr gy).1 * a * (phiIrr gy).1⁻¹) * ((phiIrr gy).1 * b * (phiIrr gy).1⁻¹) -
              ((phiIrr gy).1 * b * (phiIrr gy).1⁻¹) * ((phiIrr gy).1 * a * (phiIrr gy).1⁻¹):=by
            simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
            congr 1<;>rw [← Matrix.mul_assoc (phiIrr gy).1⁻¹ (phiIrr gy).1,hinv_g,Matrix.one_mul]
          rw [heq];exact hL.2.1 _ ha _ hb
        · show (phiIrr gy).1 * g2FromCoord w * (phiIrr gy).1⁻¹ ∈ L
          rw [← g2FromCoord_g2Coord (conj_mem_g2 (phiIrr_isG2 gy) (g2FromCoord_mem w)),
              ← g2AdMatrix_mulVec (phiIrr_isG2 gy) (g2FromCoord_mem w), g2Coord_g2FromCoord]
          apply hL.2.2
          have hcomm_P6 : g2AdMatrix (phiIrr gy).1 * P6_mat = P6_mat * g2AdMatrix (phiIrr gy).1:=by
            let H : Subgroup (Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)) :=
              { carrier:={ z | g2AdMatrix (phiIrr z).1 * P6_mat = P6_mat * g2AdMatrix (phiIrr z).1 }
                one_mem':=by
                  change g2AdMatrix (phiIrr 1).1 * P6_mat = P6_mat * g2AdMatrix (phiIrr 1).1
                  rw [map_one,Units.val_one,g2AdMatrix_one,Matrix.one_mul,Matrix.mul_one]
                mul_mem':=fun {a b} ha hb=>by
                  change g2AdMatrix (phiIrr (a * b)).1 * P6_mat = P6_mat * g2AdMatrix (phiIrr (a * b)).1
                  rw [map_mul, Units.val_mul, g2AdMatrix_mul (phiIrr_isG2 a) (phiIrr_isG2 b),
                      Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
                inv_mem':=fun {a} ha=>by
                  have h1 : g2AdMatrix (phiIrr a).1 * g2AdMatrix (phiIrr a⁻¹).1 = 1:=by
                    rw [← g2AdMatrix_mul (phiIrr_isG2 a) (phiIrr_isG2 a⁻¹), show (phiIrr a).1 * (phiIrr a⁻¹).1 = 1 by change (phiIrr a * phiIrr a⁻¹).1 = 1;rw [← map_mul,mul_inv_cancel,map_one];rfl, g2AdMatrix_one]
                  have h2 : g2AdMatrix (phiIrr a⁻¹).1 * g2AdMatrix (phiIrr a).1 = 1:=by
                    rw [← g2AdMatrix_mul (phiIrr_isG2 a⁻¹) (phiIrr_isG2 a), show (phiIrr a⁻¹).1 * (phiIrr a).1 = 1 by change (phiIrr a⁻¹ * phiIrr a).1 = 1;rw [← map_mul,inv_mul_cancel,map_one];rfl, g2AdMatrix_one]
                  calc g2AdMatrix (phiIrr a⁻¹).1 * P6_mat
                      = g2AdMatrix (phiIrr a⁻¹).1 * P6_mat * (g2AdMatrix (phiIrr a).1 * g2AdMatrix (phiIrr a⁻¹).1):=by rw [h1,Matrix.mul_one]
                    _ = g2AdMatrix (phiIrr a⁻¹).1 * (P6_mat * g2AdMatrix (phiIrr a).1) * g2AdMatrix (phiIrr a⁻¹).1:=by simp only [Matrix.mul_assoc]
                    _ = (g2AdMatrix (phiIrr a⁻¹).1 * g2AdMatrix (phiIrr a).1) * P6_mat * g2AdMatrix (phiIrr a⁻¹).1:=by rw [← ha];simp only [Matrix.mul_assoc]
                    _ = P6_mat * g2AdMatrix (phiIrr a⁻¹).1:=by rw [h2,Matrix.one_mul] }
            have hle : Subgroup.closure ({sl27S, sl27T} : Set SL27) ≤ H.comap sl27ToGL32:=by
              rw [Subgroup.closure_le];intro x hx;rcases hx with rfl | rfl
              · change g2AdMatrix (phiIrr (sl27ToGL32 sl27S)).1 * P6_mat = _;rw [phiIrr_apply_sl27,g2AdMatrix_S,P6_comm_S]
              · change g2AdMatrix (phiIrr (sl27ToGL32 sl27T)).1 * P6_mat = _;rw [phiIrr_apply_sl27,g2AdMatrix_T,P6_comm_T]
            rw [sl27_gen] at hle;obtain ⟨x, rfl⟩:=sl27ToGL32_surjective gy;exact hle (Subgroup.mem_top x)
          rw [Matrix.mulVec_mulVec,← hcomm_P6,← Matrix.mulVec_mulVec,hw]
      exact Submodule.mem_sInf.mp hX L' hL'_ok
    · intro hbot
      have hb0 : g2FromCoord (bV6 0) ∈ Lgen:=Submodule.mem_sInf.mpr fun L hL=>hL.2.2 _ (P6_bV6 0)
      rw [hbot,Submodule.mem_bot] at hb0
      have:=congr_fun (g2Coord_g2FromCoord (bV6 0)) 5
      rw [hb0] at this;simp [g2Coord,bV6,b_v6_7_int] at this;norm_num at this
  have hcomm_g2 : ∀ k : Fin 14, (phiIrr g).1 * g2B k = g2B k * (phiIrr g).1:=by
    intro k
    have hk : g2B k ∈ Lfix:=hLgen_le_fix (hLgen_eq ▸ g2B_mem k)
    have hinv_g : (phiIrr g).1⁻¹ * (phiIrr g).1 = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (phiIrr_isG2 g).1)
    calc (phiIrr g).1 * g2B k = ((phiIrr g).1 * g2B k * (phiIrr g).1⁻¹) * (phiIrr g).1:=by
          simp only [Matrix.mul_assoc,hinv_g,Matrix.mul_one]
      _ = g2B k * (phiIrr g).1:=by rw [hk.2]
  have hscalar : ∃ c : ℂ, (phiIrr g).1 = c • 1:=by
    set M:=(phiIrr g).1
    have he : ∀ (k : Fin 14) (i j : Fin 7), (M * g2B k) i j = (g2B k * M) i j :=
      fun k i j=>congr_fun (congr_fun (hcomm_g2 k) i) j
    have h_0_4 : M 0 4 = 0:=by
      have h:=he 0 0 1;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (1 : ℂ)⁻¹ * h | linear_combination -(1 : ℂ)⁻¹ * h
    have h_0_3 : M 0 3 = 0:=by
      have h:=he 0 0 2;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (-1 : ℂ)⁻¹ * h | linear_combination -(-1 : ℂ)⁻¹ * h
    have h_0_2 : M 0 2 = 0:=by
      have h:=he 0 0 3;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (1 : ℂ)⁻¹ * h | linear_combination -(1 : ℂ)⁻¹ * h
    have h_0_1 : M 0 1 = 0:=by
      have h:=he 0 0 4;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (-1 : ℂ)⁻¹ * h | linear_combination -(-1 : ℂ)⁻¹ * h
    have h_4_0 : M 4 0 = 0:=by
      have h:=he 0 1 0;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (1 : ℂ)⁻¹ * h | linear_combination -(1 : ℂ)⁻¹ * h
    have h_4_5 : M 4 5 = 0:=by
      have h:=he 0 1 5;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (1 : ℂ)⁻¹ * h | linear_combination -(1 : ℂ)⁻¹ * h
    have h_4_6 : M 4 6 = 0:=by
      have h:=he 0 1 6;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (1 : ℂ)⁻¹ * h | linear_combination -(1 : ℂ)⁻¹ * h
    have h_3_0 : M 3 0 = 0:=by
      have h:=he 0 2 0;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (-1 : ℂ)⁻¹ * h | linear_combination -(-1 : ℂ)⁻¹ * h
    have h_3_5 : M 3 5 = 0:=by
      have h:=he 0 2 5;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (-1 : ℂ)⁻¹ * h | linear_combination -(-1 : ℂ)⁻¹ * h
    have h_3_6 : M 3 6 = 0:=by
      have h:=he 0 2 6;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (-1 : ℂ)⁻¹ * h | linear_combination -(-1 : ℂ)⁻¹ * h
    have h_2_0 : M 2 0 = 0:=by
      have h:=he 0 3 0;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (1 : ℂ)⁻¹ * h | linear_combination -(1 : ℂ)⁻¹ * h
    have h_2_5 : M 2 5 = 0:=by
      have h:=he 0 3 5;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (1 : ℂ)⁻¹ * h | linear_combination -(1 : ℂ)⁻¹ * h
    have h_2_6 : M 2 6 = 0:=by
      have h:=he 0 3 6;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (1 : ℂ)⁻¹ * h | linear_combination -(1 : ℂ)⁻¹ * h
    have h_1_0 : M 1 0 = 0:=by
      have h:=he 0 4 0;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (-1 : ℂ)⁻¹ * h | linear_combination -(-1 : ℂ)⁻¹ * h
    have h_1_5 : M 1 5 = 0:=by
      have h:=he 0 4 5;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (-1 : ℂ)⁻¹ * h | linear_combination -(-1 : ℂ)⁻¹ * h
    have h_1_6 : M 1 6 = 0:=by
      have h:=he 0 4 6;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (-1 : ℂ)⁻¹ * h | linear_combination -(-1 : ℂ)⁻¹ * h
    have h_5_4 : M 5 4 = 0:=by
      have h:=he 0 5 1;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (1 : ℂ)⁻¹ * h | linear_combination -(1 : ℂ)⁻¹ * h
    have h_5_3 : M 5 3 = 0:=by
      have h:=he 0 5 2;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (-1 : ℂ)⁻¹ * h | linear_combination -(-1 : ℂ)⁻¹ * h
    have h_5_2 : M 5 2 = 0:=by
      have h:=he 0 5 3;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (1 : ℂ)⁻¹ * h | linear_combination -(1 : ℂ)⁻¹ * h
    have h_5_1 : M 5 1 = 0:=by
      have h:=he 0 5 4;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (-1 : ℂ)⁻¹ * h | linear_combination -(-1 : ℂ)⁻¹ * h
    have h_6_4 : M 6 4 = 0:=by
      have h:=he 0 6 1;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (1 : ℂ)⁻¹ * h | linear_combination -(1 : ℂ)⁻¹ * h
    have h_6_3 : M 6 3 = 0:=by
      have h:=he 0 6 2;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (-1 : ℂ)⁻¹ * h | linear_combination -(-1 : ℂ)⁻¹ * h
    have h_6_2 : M 6 2 = 0:=by
      have h:=he 0 6 3;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (1 : ℂ)⁻¹ * h | linear_combination -(1 : ℂ)⁻¹ * h
    have h_6_1 : M 6 1 = 0:=by
      have h:=he 0 6 4;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (-1 : ℂ)⁻¹ * h | linear_combination -(-1 : ℂ)⁻¹ * h
    have h_0_6 : M 0 6 = 0:=by
      have h:=he 2 0 1;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (-1 : ℂ)⁻¹ * h | linear_combination -(-1 : ℂ)⁻¹ * h
    have h_0_5 : M 0 5 = 0:=by
      have h:=he 2 0 2;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (-1 : ℂ)⁻¹ * h | linear_combination -(-1 : ℂ)⁻¹ * h
    have h_6_0 : M 6 0 = 0:=by
      have h:=he 2 1 0;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (-1 : ℂ)⁻¹ * h | linear_combination -(-1 : ℂ)⁻¹ * h
    have h_5_0 : M 5 0 = 0:=by
      have h:=he 2 2 0;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (-1 : ℂ)⁻¹ * h | linear_combination -(-1 : ℂ)⁻¹ * h
    have h_3_2 : M 3 2 = 0:=by
      have h:=he 2 3 5;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (1 : ℂ)⁻¹ * h | linear_combination -(1 : ℂ)⁻¹ * h
    have h_3_1 : M 3 1 = 0:=by
      have h:=he 2 3 6;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (1 : ℂ)⁻¹ * h | linear_combination -(1 : ℂ)⁻¹ * h
    have h_4_2 : M 4 2 = 0:=by
      have h:=he 2 4 5;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (1 : ℂ)⁻¹ * h | linear_combination -(1 : ℂ)⁻¹ * h
    have h_4_1 : M 4 1 = 0:=by
      have h:=he 2 4 6;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (1 : ℂ)⁻¹ * h | linear_combination -(1 : ℂ)⁻¹ * h
    have h_2_3 : M 2 3 = 0:=by
      have h:=he 2 5 3;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (1 : ℂ)⁻¹ * h | linear_combination -(1 : ℂ)⁻¹ * h
    have h_2_4 : M 2 4 = 0:=by
      have h:=he 2 5 4;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (1 : ℂ)⁻¹ * h | linear_combination -(1 : ℂ)⁻¹ * h
    have h_1_3 : M 1 3 = 0:=by
      have h:=he 2 6 3;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (1 : ℂ)⁻¹ * h | linear_combination -(1 : ℂ)⁻¹ * h
    have h_1_4 : M 1 4 = 0:=by
      have h:=he 2 6 4;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (1 : ℂ)⁻¹ * h | linear_combination -(1 : ℂ)⁻¹ * h
    have hd_1 : M 1 1 = M 0 0:=by
      have h:=he 8 0 1;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (-1 : ℂ)⁻¹ * h | linear_combination -(-1 : ℂ)⁻¹ * h
    have h_1_2 : M 1 2 = 0:=by
      have h:=he 8 0 2;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (-1 : ℂ)⁻¹ * h | linear_combination -(-1 : ℂ)⁻¹ * h
    have h_2_1 : M 2 1 = 0:=by
      have h:=he 8 2 0;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (-1 : ℂ)⁻¹ * h | linear_combination -(-1 : ℂ)⁻¹ * h
    have h_6_5 : M 6 5 = 0:=by
      have h:=he 8 3 5;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (1 : ℂ)⁻¹ * h | linear_combination -(1 : ℂ)⁻¹ * h
    have h_4_3 : M 4 3 = 0:=by
      have h:=he 8 4 6;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (-1 : ℂ)⁻¹ * h | linear_combination -(-1 : ℂ)⁻¹ * h
    have h_5_6 : M 5 6 = 0:=by
      have h:=he 8 5 3;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (1 : ℂ)⁻¹ * h | linear_combination -(1 : ℂ)⁻¹ * h
    have h_3_4 : M 3 4 = 0:=by
      have h:=he 8 6 4;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (-1 : ℂ)⁻¹ * h | linear_combination -(-1 : ℂ)⁻¹ * h
    have hd_2 : M 2 2 = M 0 0:=by
      have h:=he 9 0 2;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (-1 : ℂ)⁻¹ * h | linear_combination -(-1 : ℂ)⁻¹ * h
    have hd_3 : M 3 3 = M 0 0:=by
      have h:=he 10 0 3;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (-1 : ℂ)⁻¹ * h | linear_combination -(-1 : ℂ)⁻¹ * h
    have hd_6 : M 6 6 = M 0 0:=by
      have h:=he 10 1 6;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;rw [hd_1] at h;first | exact h | exact h.symm | linear_combination (-1 : ℂ)⁻¹ * h | linear_combination -(-1 : ℂ)⁻¹ * h
    have hd_4 : M 4 4 = M 0 0:=by
      have h:=he 11 0 4;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;first | exact h | exact h.symm | linear_combination (-1 : ℂ)⁻¹ * h | linear_combination -(-1 : ℂ)⁻¹ * h
    have hd_5 : M 5 5 = M 0 0:=by
      have h:=he 11 1 5;simp [Matrix.mul_apply,g2B,g2B_int,Fin.sum_univ_seven] at h;rw [hd_1] at h;first | exact h | exact h.symm | linear_combination (1 : ℂ)⁻¹ * h | linear_combination -(1 : ℂ)⁻¹ * h
    refine ⟨M 0 0, ?_⟩
    ext i j;fin_cases i<;>fin_cases j <;>
      simp [Matrix.smul_apply,Matrix.one_apply]
    · exact h_0_1
    · exact h_0_2
    · exact h_0_3
    · exact h_0_4
    · exact h_0_5
    · exact h_0_6
    · exact h_1_0
    · exact hd_1
    · exact h_1_2
    · exact h_1_3
    · exact h_1_4
    · exact h_1_5
    · exact h_1_6
    · exact h_2_0
    · exact h_2_1
    · exact hd_2
    · exact h_2_3
    · exact h_2_4
    · exact h_2_5
    · exact h_2_6
    · exact h_3_0
    · exact h_3_1
    · exact h_3_2
    · exact hd_3
    · exact h_3_4
    · exact h_3_5
    · exact h_3_6
    · exact h_4_0
    · exact h_4_1
    · exact h_4_2
    · exact h_4_3
    · exact hd_4
    · exact h_4_5
    · exact h_4_6
    · exact h_5_0
    · exact h_5_1
    · exact h_5_2
    · exact h_5_3
    · exact h_5_4
    · exact hd_5
    · exact h_5_6
    · exact h_6_0
    · exact h_6_1
    · exact h_6_2
    · exact h_6_3
    · exact h_6_4
    · exact h_6_5
    · exact hd_6
  obtain ⟨c, hc⟩:=hscalar
  have hc2 : c * c = c:=by
    have h:=(phiIrr_isG2 g).2 (Pi.single 1 1) (Pi.single 2 1)
    rw [hc] at h
    have h0:=congr_fun h 0
    simp [Matrix.smul_mulVec,octCross,Pi.single_apply] at h0;exact h0
  have hc_ne : c ≠ 0:=by
    intro h0;rw [h0,zero_smul] at hc
    have:=(phiIrr_isG2 g).1;rw [hc] at this;exact absurd this (by simp)
  have hc1 : c = 1:=by
    rcases mul_eq_zero.mp (show c * (c - 1) = 0 by linear_combination hc2) with h | h
    · exact absurd h hc_ne
    · exact sub_eq_zero.mp h
  exact phiIrr_injective (Units.ext (by rw [hc,hc1,one_smul,map_one];rfl))
private noncomputable def phiRed : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2) →* Matrix.GeneralLinearGroup (Fin 7) ℂ :=
  sl3Embed.comp rho3
private lemma checkedAnswer :
    (Module.finrank ℂ g2LieSubmodule = 14 ∧
     Module.finrank ℂ sl3LieSubmodule = 8 ∧
     (∀ X ∈ sl3LieSubmodule, ∀ Y ∈ sl3LieSubmodule, X * Y - Y * X ∈ sl3LieSubmodule) ∧
     (∀ z : F9, z * f9Conj z = 1 → z ^ 3 = 1 → z = 1)) ∧
    (∃ φ : SU33 →* Matrix.GeneralLinearGroup (Fin 7) ℂ,
      Function.Injective φ ∧
      (∀ g, IsG2 (φ g).1) ∧
      IsIrreducibleOn (Set.range fun g=>(φ g).1) ∧
      (∀ L : Submodule ℂ (Matrix (Fin 7) (Fin 7) ℂ),
        L ≤ g2LieSubmodule →
        (∀ g, ∀ X ∈ L, (φ g).1 * X * (φ g).1⁻¹ ∈ L) →
        L = ⊥ ∨ L = g2LieSubmodule) ∧
      IsLiePrimitive (Set.range fun g=>(φ g).1)) ∧
    (∃ (φ_irr φ_red : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2) →* Matrix.GeneralLinearGroup (Fin 7) ℂ),
      Function.Injective φ_irr ∧
      (∀ g, IsG2 (φ_irr g).1) ∧
      IsIrreducibleOn (Set.range fun g=>(φ_irr g).1) ∧
      IsLiePrimitive (Set.range fun g=>(φ_irr g).1) ∧
      Function.Injective φ_red ∧
      (∀ g, IsG2 (φ_red g).1) ∧
      (∀ g, (φ_red g).1.mulVec (Pi.single 0 1) = Pi.single 0 1) ∧
      ¬ IsIrreducibleOn (Set.range fun g=>(φ_red g).1) ∧
      ¬ IsLiePrimitive (Set.range fun g=>(φ_red g).1) ∧
      ¬ (∃ h : Matrix.GeneralLinearGroup (Fin 7) ℂ, ∀ g, ∃ g', h * φ_irr g * h⁻¹ = φ_red g')):=by
  refine ⟨⟨dim_g2, dim_sl3, sl3_bracket, f9_center_triv⟩,
          ⟨phiPSU, phiPSU_injective, phiPSU_isG2, phiPSU_isIrreducibleOn, phiPSU_ad_irr,
           fun L hL _ hLinv=>phiPSU_ad_irr L hL (fun g X hX=>hLinv _ ⟨g, rfl⟩ X hX)⟩,
          ⟨phiIrr, phiRed,
           phiIrr_injective, phiIrr_isG2, phiIrr_isIrreducibleOn, phiIrr_isLiePrimitive,
           sl3Embed_injective.comp rho3_injective,
           fun g=>sl3Embed_isG2 (rho3 g) (rho3_det_one g),
           fun g=>sl3Embed_fix_e0 (rho3 g),
           ?_, ?_, ?_⟩⟩
  · -- ¬ IsIrreducibleOn phiRed: invariant line ℂ ∙ e₀
    intro hirr
    let L0 : Submodule ℂ (Fin 7 → ℂ):=Submodule.span ℂ {Pi.single 0 (1 : ℂ)}
    rcases hirr L0 (by
      rintro _ ⟨g, rfl⟩ v hv
      rw [Submodule.mem_span_singleton] at hv;obtain ⟨c, rfl⟩:=hv
      rw [Matrix.mulVec_smul,show (phiRed g).1.mulVec (Pi.single 0 1) = Pi.single 0 1 from sl3Embed_fix_e0 (rho3 g)]
      exact Submodule.smul_mem _ c (Submodule.subset_span rfl)) with hbot | htop
    · have hmem : Pi.single 0 (1 : ℂ) ∈ L0:=Submodule.subset_span rfl
      rw [hbot,Submodule.mem_bot] at hmem
      have:=congr_fun hmem 0;simp at this
    · have hmem : Pi.single 1 (1 : ℂ) ∈ L0:=by rw [htop];trivial
      rw [Submodule.mem_span_singleton] at hmem;obtain ⟨c, hc⟩:=hmem
      have:=congr_fun hc 1;simp at this
  · -- ¬ IsLiePrimitive phiRed: invariant proper nonzero subalgebra sl3LieSubmodule
    intro hprim
    rcases hprim sl3LieSubmodule (fun _ h=>h.1) sl3_bracket (by
      rintro _ ⟨g, rfl⟩ X hX
      refine ⟨conj_mem_g2 (sl3Embed_isG2 (rho3 g) (rho3_det_one g)) hX.1, ?_⟩
      have hfix : (phiRed g).1.mulVec (Pi.single 0 1) = Pi.single 0 1:=sl3Embed_fix_e0 (rho3 g)
      have hfix_inv : (phiRed g).1⁻¹.mulVec (Pi.single 0 1) = Pi.single 0 1:=by
        have h1:=congr_arg ((phiRed g).1⁻¹.mulVec) hfix
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (phiRed g).isUnit),
            Matrix.one_mulVec] at h1;exact h1.symm
      rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hfix_inv,hX.2,Matrix.mulVec_zero]) with hbot | htop
    · have h0 : Module.finrank ℂ sl3LieSubmodule = 0:=by rw [hbot,finrank_bot]
      have:=dim_sl3;omega
    · have h14 : Module.finrank ℂ sl3LieSubmodule = 14:=by rw [htop,dim_g2]
      have:=dim_sl3;omega
  · -- Non-conjugacy: φ_red fixes e₀, so h * φ_irr * h⁻¹ fixes e₀ ⇒ φ_irr fixes h⁻¹ e₀ ≠ 0, contradicting irreducibility!
    rintro ⟨h, hh⟩
    let v0 : Fin 7 → ℂ:=h⁻¹.1.mulVec (Pi.single 0 1)
    have hv0_nz : v0 ≠ 0:=by
      intro h0
      have:=congr_arg h.1.mulVec h0
      rw [Matrix.mulVec_mulVec, show h.1 * h⁻¹.1 = 1 from congr_arg Units.val (mul_inv_cancel h),
          Matrix.one_mulVec, Matrix.mulVec_zero] at this
      have:=congr_fun this 0;simp at this
    have hv0_fix : ∀ g, (phiIrr g).1.mulVec v0 = v0:=by
      intro g;obtain ⟨g', hg'⟩:=hh g
      have h1 : (h * phiIrr g * h⁻¹).1.mulVec (Pi.single 0 1) = Pi.single 0 1:=by
        rw [hg'];exact sl3Embed_fix_e0 (rho3 g')
      have h2:=congr_arg h⁻¹.1.mulVec h1
      change h⁻¹.1.mulVec ((h.1 * (phiIrr g).1 * h⁻¹.1).mulVec (Pi.single 0 1)) = v0 at h2
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          show h⁻¹.1 * h.1 = 1 from congr_arg Units.val (inv_mul_cancel h),
          Matrix.one_mul, ← Matrix.mulVec_mulVec] at h2
      exact h2
    let L0 : Submodule ℂ (Fin 7 → ℂ):=Submodule.span ℂ {v0}
    rcases phiIrr_isIrreducibleOn L0 (by
      rintro _ ⟨g, rfl⟩ v hv
      rw [Submodule.mem_span_singleton] at hv;obtain ⟨c, rfl⟩:=hv
      rw [Matrix.mulVec_smul,hv0_fix g];exact Submodule.smul_mem _ c (Submodule.subset_span rfl)) with hbot | htop
    · have : v0 ∈ L0:=Submodule.subset_span rfl
      rw [hbot,Submodule.mem_bot] at this;exact hv0_nz this
    · have hdim : Module.finrank ℂ L0 = 7:=by rw [htop,finrank_top,Module.finrank_fin_fun]
      have hle : Module.finrank ℂ L0 ≤ 1:=finrank_span_singleton hv0_nz |>.le
      omega
end OMA.S_mo_485778
theorem OMA.solution : type_of% @OMA.S_mo_485778.main :=
  OMA.S_mo_485778.checkedAnswer
