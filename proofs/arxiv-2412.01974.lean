import OMAStatements.S_arxiv_2412_01974
import Mathlib

open Filter

/-- A growing substitution has no empty image, so the first letter of `φⁿ(a)` is `Fⁿ(a)` for the first-letter map `F`,
and the last letter is `Gⁿ(a)` for the last-letter map `G`. For any self-map `f` of a set with `N` elements,
`f^[N!]` is idempotent (two of `a, f a, …, f^[N] a` agree, the gap divides `N!`). -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2412_01974.main := by
  intro α _ φ hgrow
  have hne : ∀ a, φ a ≠ [] := by
    intro a h
    have hzero : ∀ n : ℕ, OMA.S_arxiv_2412_01974.substPow φ (n + 1) a = [] := by
      intro n
      unfold OMA.S_arxiv_2412_01974.substPow
      rw [Function.iterate_succ_apply]
      have h1 : OMA.S_arxiv_2412_01974.substWord φ [a] = [] := by
        simp [OMA.S_arxiv_2412_01974.substWord, h]
      rw [h1]
      exact Function.iterate_fixed (by simp [OMA.S_arxiv_2412_01974.substWord]) n
    have hev := (tendsto_atTop.mp (hgrow a)) 1
    obtain ⟨n, hn, hn1⟩ := (hev.and (eventually_ge_atTop 1)).exists
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [hzero k] at hn
    simp at hn
  obtain ⟨F, hF⟩ : ∃ F : α → α, ∀ a, (φ a).head? = some (F a) :=
    ⟨fun a => (φ a).head (hne a), fun a => List.head?_eq_head (hne a)⟩
  obtain ⟨G, hG⟩ : ∃ G : α → α, ∀ a, (φ a).getLast? = some (G a) :=
    ⟨fun a => (φ a).getLast (hne a), fun a => List.getLast?_eq_getLast (hne a)⟩
  have hH : ∀ (n : ℕ) (a : α), (OMA.S_arxiv_2412_01974.substPow φ n a).head? = some (F^[n] a) := by
    intro n a
    induction n with
    | zero => rfl
    | succ k ih =>
      obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp ih
      have e : OMA.S_arxiv_2412_01974.substPow φ (k + 1) a = φ (F^[k] a) ++ t.flatMap φ := by
        unfold OMA.S_arxiv_2412_01974.substPow at ht ⊢
        rw [Function.iterate_succ_apply', ht]
        simp [OMA.S_arxiv_2412_01974.substWord]
      rw [e, List.head?_append_of_ne_nil _ (hne _), Function.iterate_succ_apply']
      exact hF _
  have hL : ∀ (n : ℕ) (a : α), (OMA.S_arxiv_2412_01974.substPow φ n a).getLast? = some (G^[n] a) := by
    intro n a
    induction n with
    | zero => rfl
    | succ k ih =>
      obtain ⟨t, ht⟩ := List.getLast?_eq_some_iff.mp ih
      have e : OMA.S_arxiv_2412_01974.substPow φ (k + 1) a = t.flatMap φ ++ φ (G^[k] a) := by
        unfold OMA.S_arxiv_2412_01974.substPow at ht ⊢
        rw [Function.iterate_succ_apply', ht]
        simp [OMA.S_arxiv_2412_01974.substWord]
      rw [e, List.getLast?_append_of_ne_nil _ (hne _), Function.iterate_succ_apply']
      exact hG _
  have idem : ∀ (f : α → α) (a : α),
      f^[(Fintype.card α).factorial] (f^[(Fintype.card α).factorial] a) = f^[(Fintype.card α).factorial] a := by
    intro f a
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = Fintype.card α := ⟨_, rfl⟩
    rw [← hN]
    have key : ∀ i j : ℕ, i < j → j ≤ N → f^[i] a = f^[j] a →
        f^[N.factorial] (f^[N.factorial] a) = f^[N.factorial] a := by
      intro i j hij hjN hfe
      have hper : ∀ m : ℕ, i ≤ m → f^[m + (j - i)] a = f^[m] a := by
        intro m hm
        have e1 : m + (j - i) = (m - i) + j := by omega
        have e2 : f^[m] a = f^[m - i] (f^[i] a) := by
          rw [← Function.iterate_add_apply]
          congr 2
          omega
        rw [e1, Function.iterate_add_apply, ← hfe, ← e2]
      have hmul : ∀ k m : ℕ, i ≤ m → f^[m + k * (j - i)] a = f^[m] a := by
        intro k
        induction k with
        | zero =>
          intro m _
          simp
        | succ k ih =>
          intro m hm
          have e : m + (k + 1) * (j - i) = (m + k * (j - i)) + (j - i) := by ring
          rw [e, hper _ (by omega), ih m hm]
      obtain ⟨k, hk⟩ := Nat.dvd_factorial (by omega : 0 < j - i) (by omega : j - i ≤ N)
      have hi : i ≤ N.factorial := le_trans (by omega) (Nat.self_le_factorial N)
      have e : N.factorial + N.factorial = N.factorial + k * (j - i) := by
        rw [mul_comm k (j - i), ← hk]
      rw [← Function.iterate_add_apply, e]
      exact hmul k _ hi
    obtain ⟨x, y, hxy, hfxy⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (N + 1) => f^[(i : ℕ)] a)
      (by rw [Fintype.card_fin, hN]; exact Nat.lt_succ_self _)
    have hx := x.isLt
    have hy := y.isLt
    rcases lt_or_gt_of_ne (fun h => hxy (Fin.ext h) : (x : ℕ) ≠ (y : ℕ)) with h | h
    · exact key x y h (by omega) hfxy
    · exact key y x h (by omega) hfxy.symm
  unfold OMA.S_arxiv_2412_01974.IsAmbiIdempotent
  intro a
  constructor
  · intro b hb
    rw [hH] at hb ⊢
    have hb' := Option.some.inj hb
    rw [← hb', idem F a]
  · intro c hc
    rw [hL] at hc ⊢
    have hc' := Option.some.inj hc
    rw [← hc', idem G a]
