import OMAStatements.S_mo_227865
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_227865.main := by
  refine ⟨fun a b h => dense_addSubgroupClosure_pair_iff.mpr h, fun n S => ?_⟩
  set D : ℕ := ∏ v ∈ S, ∏ i, (v i).den with hDdef
  have hDpos : 0 < D := Finset.prod_pos fun v _ => Finset.prod_pos fun i _ => (v i).den_pos
  have hD : ∀ v ∈ S, ∀ i, ∃ z : ℤ, (D : ℝ) * ((v i : ℚ) : ℝ) = z := by
    intro v hv i
    have h1 : (v i).den ∣ D :=
      dvd_trans (Finset.dvd_prod_of_mem (fun j => (v j).den) (Finset.mem_univ i))
        (Finset.dvd_prod_of_mem (fun w : Fin n → ℚ => ∏ j, (w j).den) hv)
    obtain ⟨k, hk⟩ := h1
    refine ⟨k * (v i).num, ?_⟩
    rw [hk]
    have e : ((v i : ℚ) : ℝ) * (v i).den = (v i).num := by
      exact_mod_cast Rat.mul_den_eq_num (v i)
    push_cast
    linear_combination (k : ℝ) * e
  -- the lattice (1/D) ℤ^n
  let L : AddSubgroup (Fin n → ℝ) :=
    { carrier := {x | ∀ i, ∃ z : ℤ, (D : ℝ) * x i = z}
      zero_mem' := fun i => ⟨0, by simp⟩
      add_mem' := by
        rintro x y hx hy i
        obtain ⟨z1, h1⟩ := hx i
        obtain ⟨z2, h2⟩ := hy i
        exact ⟨z1 + z2, by simp only [Pi.add_apply]; push_cast; linarith⟩
      neg_mem' := by
        rintro x hx i
        obtain ⟨z, h⟩ := hx i
        exact ⟨-z, by simp only [Pi.neg_apply]; push_cast; linarith⟩ }
  set H := AddSubgroup.closure ((fun v : Fin n → ℚ => fun i => (v i : ℝ)) '' (S : Set (Fin n → ℚ)))
  have hHL : H ≤ L := by
    rw [AddSubgroup.closure_le]
    rintro x ⟨v, hv, rfl⟩ i
    exact hD v hv i
  have hDR : (0 : ℝ) < D := by exact_mod_cast hDpos
  apply discreteTopology_of_isOpen_singleton_zero
  rw [isOpen_induced_iff]
  refine ⟨Metric.ball 0 (1 / D), Metric.isOpen_ball, ?_⟩
  ext ⟨x, hx⟩
  simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff]
  constructor
  · intro hlt
    apply Subtype.ext
    funext i
    obtain ⟨z, hz⟩ := hHL hx i
    have hle : |x i| ≤ ‖x‖ := by
      have := norm_le_pi_norm x i; rwa [Real.norm_eq_abs] at this
    have hz0 : z = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h2 : |(z : ℝ)| = D * |x i| := by rw [← hz, abs_mul, abs_of_pos hDR]
      have h3 : D * |x i| < 1 := by
        calc D * |x i| ≤ D * ‖x‖ := mul_le_mul_of_nonneg_left hle hDR.le
          _ < D * (1 / D) := mul_lt_mul_of_pos_left hlt hDR
          _ = 1 := by field_simp
      linarith
    rw [hz0] at hz
    simp only [Int.cast_zero, mul_eq_zero] at hz
    rcases hz with h | h
    · exact absurd h hDR.ne'
    · simpa using h
  · intro h
    have : x = 0 := congrArg Subtype.val h
    rw [this, norm_zero]
    positivity
