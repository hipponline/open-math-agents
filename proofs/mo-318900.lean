import OMAStatements.S_mo_318900

-- Credit: @hipponline

theorem OMA.solution : type_of% @OMA.S_mo_318900.main := by
  refine ⟨?_, ⟨0, 4, 0, 0, 2, -24, -1, by decide⟩, ?_, ?_⟩ <;> intros <;> omega
