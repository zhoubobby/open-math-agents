import OMAStatements.S_mo_154784
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_154784.main := by
  intro L ι _ ℏ hℏ Λ hΛopen hΛcover S hS m hBS
  have hc : 0 < Real.pi * ℏ / 2 := by positivity
  -- the difference of two local phases is constant in time
  have key : ∀ α β x, x ∈ Λ α → x ∈ Λ β → ∀ t,
      deriv (fun s => S α s x) t = deriv (fun s => S β s x) t := by
    intro α β x hα hβ t
    set c := Real.pi * ℏ / 2 with hcdef
    let D : ℝ → ℝ := fun s => S α s x - S β s x
    have hD : Differentiable ℝ D := (hS α x hα).sub (hS β x hβ)
    have hlat : ∀ s, ∃ j : ℤ, D s = c * j := by
      intro s
      obtain ⟨k, hk⟩ := hBS α β s x hα hβ
      refine ⟨m α β s x + 4 * k, ?_⟩
      show S α s x - S β s x = _
      rw [hk]; push_cast; ring
    have hconst : ∀ s, D s = D 0 := by
      intro s
      by_contra hne
      obtain ⟨j1, h1⟩ := hlat 0
      obtain ⟨j2, h2⟩ := hlat s
      have hj : j1 ≠ j2 := by intro h; apply hne; rw [h1, h2, h]
      have hivt := intermediate_value_uIcc (a := (0 : ℝ)) (b := s) hD.continuous.continuousOn
      rcases lt_or_gt_of_ne hj with hlt | hlt
      · have hmem : c * ((j1 : ℝ) + 1 / 2) ∈ Set.uIcc (D 0) (D s) := by
          rw [h1, h2, Set.mem_uIcc]
          left
          have : (j1 : ℝ) + 1 ≤ j2 := by exact_mod_cast hlt
          constructor <;> nlinarith
        obtain ⟨t0, -, ht0⟩ := hivt hmem
        obtain ⟨j, hj'⟩ := hlat t0
        rw [ht0] at hj'
        have : (j1 : ℝ) + 1 / 2 = j := mul_left_cancel₀ hc.ne' hj'
        have h2' : (2 : ℝ) * j1 + 1 = 2 * j := by linarith
        have : 2 * j1 + 1 = 2 * j := by exact_mod_cast h2'
        omega
      · have hmem : c * ((j1 : ℝ) - 1 / 2) ∈ Set.uIcc (D 0) (D s) := by
          rw [h1, h2, Set.mem_uIcc]
          right
          have : (j2 : ℝ) + 1 ≤ j1 := by exact_mod_cast hlt
          constructor <;> nlinarith
        obtain ⟨t0, -, ht0⟩ := hivt hmem
        obtain ⟨j, hj'⟩ := hlat t0
        rw [ht0] at hj'
        have : (j1 : ℝ) - 1 / 2 = j := mul_left_cancel₀ hc.ne' hj'
        have h2' : (2 : ℝ) * j1 - 1 = 2 * j := by linarith
        have : 2 * j1 - 1 = 2 * j := by exact_mod_cast h2'
        omega
    have hDfun : D = fun _ => D 0 := funext hconst
    have h0 : deriv D t = 0 := by rw [hDfun]; exact deriv_const t _
    have hsub : deriv D t = deriv (fun s => S α s x) t - deriv (fun s => S β s x) t :=
      deriv_sub (hS α x hα t) (hS β x hβ t)
    linarith
  have hcov : ∀ x : L, ∃ α, x ∈ Λ α := by
    intro x
    have : x ∈ ⋃ α, Λ α := hΛcover ▸ Set.mem_univ x
    exact Set.mem_iUnion.mp this
  choose a ha using hcov
  refine ⟨fun t x => deriv (fun s => S (a x) s x) t, ?_, ?_⟩
  · intro α t x hx
    show HasDerivAt (fun s => S α s x) (deriv (fun s => S (a x) s x) t) t
    rw [key (a x) α x (ha x) hx t]
    exact (hS α x hx t).hasDerivAt
  · intro hcont
    rw [continuous_iff_continuousAt]
    rintro ⟨t, x⟩
    have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Λ (a x)) := isOpen_univ.prod (hΛopen (a x))
    have hmem : (t, x) ∈ (Set.univ : Set ℝ) ×ˢ Λ (a x) := ⟨Set.mem_univ _, ha x⟩
    have hca := (hcont (a x)).continuousAt (hopen.mem_nhds hmem)
    refine hca.congr ?_
    filter_upwards [hopen.mem_nhds hmem] with p hp
    exact key (a x) (a p.2) p.2 hp.2 (ha p.2) p.1
