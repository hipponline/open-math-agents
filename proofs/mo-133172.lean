import OMAStatements.S_mo_133172

-- Credit: @hipponline

theorem OMA.solution : type_of% @OMA.S_mo_133172.main := by
  intro d v p r
  by_contra! h
  have k n : v (n + 1) / v n ≤ v 1 / v 0 + n * (d - 2) := by
    induction n with
    | zero => simp
    | succ n i =>
      have : v (n + 2) / v (n + 1) ≤ v (n + 1) / v n + d - 2 := by
        field_simp [(p n).ne']
        rw [div_le_div_iff₀ (p _) (p _)]
        nlinarith [congrArg (· * v n) (r n), sq_nonneg (v (n + 1) - v n)]
      push_cast; linarith
  obtain ⟨n, m⟩ := exists_nat_gt (v 1 / v 0 / (2 - d))
  linarith [k n, div_pos (p (n + 1)) (p n), (div_lt_iff₀ (by nlinarith : 0 < 2 - d)).1 m]
