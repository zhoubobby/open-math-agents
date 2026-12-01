import OMAStatements.S_mo_444294
import Mathlib

open OMA.S_mo_444294

theorem OMA.solution : type_of% @OMA.S_mo_444294.main := by
  intro G _
  have hrefl : ∀ x : NPair G, rel x x := fun x =>
    ⟨le_rfl, fun h hh => ⟨1, x.N.one_mem, h, hh, by simp⟩⟩
  have htrans : ∀ x y z : NPair G, rel x y → rel y z → rel x z := by
    rintro x y z ⟨hN1, hH1⟩ ⟨hN2, hH2⟩
    refine ⟨le_trans hN2 hN1, fun h hh => ?_⟩
    obtain ⟨n, hn, h', hh', rfl⟩ := hH1 h hh
    obtain ⟨n', hn', h'', hh'', rfl⟩ := hH2 h' hh'
    exact ⟨n * n', x.N.mul_mem hn (hN1 hn'), h'', hh'', by group⟩
  have hanti : ∀ x y : NPair G, rel x y → rel y x → x = y := by
    rintro ⟨H, N, hle, hn⟩ ⟨H', N', hle', hn'⟩ ⟨hN1, hH1⟩ ⟨hN2, hH2⟩
    simp only at hN1 hN2 hH1 hH2
    have hNN : N = N' := le_antisymm hN2 hN1
    subst hNN
    have hHH : H = H' := by
      apply le_antisymm
      · intro h hh
        obtain ⟨n, hn, h', hh', rfl⟩ := hH1 h hh
        exact H'.mul_mem (hle' hn) hh'
      · intro h hh
        obtain ⟨n, hn, h', hh', rfl⟩ := hH2 h hh
        exact H.mul_mem (hle hn) hh'
    subst hHH
    rfl
  exact { refl := hrefl, trans := htrans, antisymm := hanti }
