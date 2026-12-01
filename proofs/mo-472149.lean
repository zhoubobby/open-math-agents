import OMAStatements.S_mo_472149
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_472149.main := by
  intro n M hM π u p hp
  have h1 := p.adj_snd hp.not_nil
  have h2 := (p.adj_penultimate hp.not_nil).symm
  rw [SimpleGraph.map_adj] at h1 h2
  obtain ⟨a, b, hab, ha, hb⟩ := h1
  obtain ⟨c, d, hcd, hc, hd⟩ := h2
  have hac : a = c := π.injective (by simpa using ha.trans hc.symm)
  subst hac
  obtain ⟨w, -, hw⟩ := hM a
  have hbd : b = d := (hw b hab).trans (hw d hcd).symm
  subst hbd
  apply hp.snd_ne_penultimate
  rw [← hb, ← hd]
