import OMAStatements.S_mo_227968

theorem OMA.solution : type_of% @OMA.S_mo_227968.main := by
  intro p n hp hn
  trans IsSquare (p ^ (n - 1))
  · simpa [IsSquare, sq, @eq_comm ℚ] using Rat.isSquare_natCast_iff (n := p ^ (n - 1))
  refine ⟨fun ⟨k, hk⟩ => ?_, fun ⟨m, hm⟩ => ⟨p ^ m, by rw [← sq, ← pow_mul]; congr 1; omega⟩⟩
  have hk0 : k ≠ 0 := by rintro rfl; simp [hp.ne_zero] at hk
  have hf := congrArg (·.factorization p) hk
  simp [Nat.factorization_mul hk0 hk0, hp.factorization] at hf
  exact ⟨k.factorization p, by omega⟩
