import OMAStatements.S_mo_163891

theorem OMA.solution : type_of% @OMA.S_mo_163891.main := by
  intro _ _ a _ _ _ _ _
  ext
  simp only [Ideal.mem_span_pair]
  exact ⟨fun ⟨u, v, h⟩ => ⟨u, v + u * a, by grind⟩,
    fun ⟨u, v, h⟩ => ⟨u, v - u * a, by grind⟩⟩
