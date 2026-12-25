import OMAStatements.S_mo_295924

-- Credit: @hipponline

theorem OMA.solution : type_of% @OMA.S_mo_295924.main := by
  intro a d hd
  refine ⟨⟨fun h => ⟨by simp [h], fun n p l => by simp [h, Nat.not_dvd_of_pos_of_lt p l],
    fun n => by simp [h]⟩, ?_⟩,
    fun h => ⟨⟨hd, by simp [h]⟩, fun n ⟨p, q⟩ => Nat.le_of_dvd p (by by_contra g; simp [h, g] at q)⟩⟩
  rintro ⟨h0, h1, h2⟩ n
  induction n using Nat.strongRecOn with | _ n ih =>
  rcases lt_or_ge n d with l | l
  · rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | p
    · simp [h0]
    · simp [h1 n p l, Nat.not_dvd_of_pos_of_lt p l]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' l
    simpa [h2] using ih k (by omega)
