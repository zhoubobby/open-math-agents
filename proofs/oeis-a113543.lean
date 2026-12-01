import OMAStatements.S_oeis_a113543

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a113543.main) := by
  (intro h; have hk := h 1; revert hk; decide +kernel)
