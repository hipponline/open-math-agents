import OMAStatements.S_mo_40797

theorem OMA.solution : type_of% @OMA.S_mo_40797.main := by
  intro k
  refine (fun p q => ⟨p, q p⟩)
    (fun _ _ => by have : (k : ℚ) + 2 ≠ 0 := (by positivity); field_simp; ring) fun key => ⟨?_, ?_⟩
  · intro h
    obtain ⟨m, hm⟩ := h 0 (by omega) .zero
    rw [key 0 (by omega)] at hm
    have : (k : ℤ) = 4 * m := by exact_mod_cast (by push_cast at hm; linarith : (k : ℚ) = 4 * m)
    omega
  · rintro ⟨n, rfl⟩ j hj ⟨r, rfl⟩
    exact ⟨n - r, by rw [key _ hj]; push_cast; ring⟩
