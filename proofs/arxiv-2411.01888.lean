import OMAStatements.S_arxiv_2411_01888
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_01888.main := by
  have hG : ∀ n : ℕ, Real.Gamma ((n : ℝ) + 1 / 2) =
      Real.sqrt Real.pi * ∏ j ∈ Finset.range n, ((j : ℝ) + 1 / 2) := by
    intro n
    induction n with
    | zero => simpa [one_div] using Real.Gamma_one_half_eq
    | succ n ih =>
      rw [Finset.prod_range_succ, show ((n + 1 : ℕ) : ℝ) + 1 / 2 = ((n : ℝ) + 1 / 2) + 1 by
        push_cast; ring, Real.Gamma_add_one (by positivity), ih]
      ring
  have hfloor : ∀ n : ℕ, ⌊(n : ℝ) + 1 / 2⌋₊ = n := by
    intro n
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith
  have hrefl : ∀ n : ℕ, ∏ i ∈ Finset.Icc 1 n, ((n : ℝ) + 1 / 2 - (i : ℝ)) =
      ∏ j ∈ Finset.range n, ((j : ℝ) + 1 / 2) := by
    intro n
    apply Finset.prod_nbij' (fun i => n - i) (fun j => n - j)
    · intro i hi; simp only [Finset.mem_Icc] at hi; simp only [Finset.mem_range]; omega
    · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
    · intro i hi; simp only [Finset.mem_Icc] at hi; omega
    · intro j hj; simp only [Finset.mem_range] at hj; omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      rw [Nat.cast_sub hi.2]
      ring
  have hpi1 : 1 ≤ Real.sqrt Real.pi := by
    rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
  have hpi2 : Real.sqrt Real.pi ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_four]
  have hP0 : ∀ n : ℕ, 0 ≤ ∏ j ∈ Finset.range n, ((j : ℝ) + 1 / 2) :=
    fun n => Finset.prod_nonneg fun j _ => by positivity
  have hPup : ∀ n : ℕ, ∏ j ∈ Finset.range n, ((j : ℝ) + 1 / 2) ≤ (n.factorial : ℝ) := by
    intro n
    rw [← Finset.prod_range_add_one_eq_factorial]
    push_cast
    exact Finset.prod_le_prod (fun j _ => by positivity) (fun j _ => by linarith)
  have hPlow : ∀ n : ℕ, 1 ≤ n →
      (1 / 2 : ℝ) * ((n - 1).factorial : ℝ) ≤ ∏ j ∈ Finset.range n, ((j : ℝ) + 1 / 2) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0; norm_num
      · rw [Finset.prod_range_succ, show n + 1 - 1 = (n - 1) + 1 by omega, Nat.factorial_succ,
          show n - 1 + 1 = n by omega]
        have := ih hpos
        push_cast
        have hn : (1 : ℝ) ≤ n := by exact_mod_cast hpos
        have hf : (0 : ℝ) ≤ ((n - 1).factorial : ℝ) := by positivity
        nlinarith
  refine ⟨?_, ?_⟩
  · intro n _ k hk
    subst hk
    rw [hfloor, hrefl, hG]
  · rintro k (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩)
    · rw [Nat.floor_natCast, Nat.ceil_natCast]
      have hg : Real.Gamma (n : ℝ) = ((n - 1).factorial : ℝ) := by
        have := Real.Gamma_nat_eq_factorial (n - 1)
        rwa [show ((n - 1 : ℕ) : ℝ) + 1 = n by rw [Nat.cast_sub hn]; push_cast; ring] at this
      rw [hg]
      have : (0 : ℝ) ≤ ((n - 1).factorial : ℝ) := by positivity
      constructor <;> linarith
    · rw [hfloor, hG]
      have hceil : ⌈(n : ℝ) + 1 / 2⌉₊ = n + 1 := by
        rw [Nat.ceil_eq_iff (by omega)]
        push_cast
        constructor <;> linarith
      rw [hceil, show n + 1 - 1 = n by omega]
      constructor
      · have := hPlow n hn
        have hf : (0 : ℝ) ≤ ((n - 1).factorial : ℝ) := by positivity
        nlinarith [hP0 n]
      · have := hPup n
        nlinarith [hP0 n]
