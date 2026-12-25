import OMAReductions.R_oeis_a324296_R1_H2_R1
import Mathlib

-- Credit: @pankajarm. Iterating a base-100 branching bound through arbitrarily many digits.
-- Credit: @hipponline

theorem OMA.solution : OMA.R_oeis_a324296_R1_H2_R1.H3 := by
  intro F hF j
  let S (k : ℕ) := (Finset.range (100 ^ (k + 1))).filter (fun n => ¬ 5 ∣ n ∧
    ∀ i ∈ Finset.range k, n / 100 ^ (i + 1) % 100 ∈ F i (n % 100 ^ (i + 1)))
  change (S j).card ≤ 80 * 77 ^ j
  induction j with
  | zero =>
    refine (Finset.card_le_card fun n hn => ?_).trans
      (by decide : ((Finset.range 100).filter (¬ 5 ∣ ·)).card ≤ _)
    simpa [S] using (Finset.mem_filter.mp hn).imp_right And.left
  | succ j ih =>
    let b := 100 ^ (j + 1)
    have hsub : S (j + 1) ⊆ (S j).biUnion (fun r => (F j r).image (r + b * ·)) := by
      intro n hn
      obtain ⟨hr, h5, hall⟩ := Finset.mem_filter.mp hn
      have hlt : n < b * 100 := by simpa [b, pow_succ] using Finset.mem_range.mp hr
      refine Finset.mem_biUnion.mpr ⟨n % b, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_, ?_⟩,
        Finset.mem_image.mpr ⟨n / b, ?_, Nat.mod_add_div n b⟩⟩
      · rwa [Nat.dvd_mod_iff (dvd_pow (by decide : 5 ∣ 100) (by omega))]
      · intro i hi
        have dv : 100 ^ (i + 1) * 100 ∣ b := by
          rw [← pow_succ]; exact Nat.pow_dvd_pow _ (by have := Finset.mem_range.mp hi; omega)
        rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ dv, Nat.mod_mul_right_div_self,
          Nat.mod_mod_of_dvd _ ((dvd_mul_right _ _).trans dv)]
        exact hall i (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
      · simpa [b, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hlt)] using
          hall j (Finset.mem_range.mpr (Nat.lt_succ_self j))
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine ((Finset.sum_le_sum fun r _ => Finset.card_image_le.trans (hF j r)).trans ?_)
    simpa [pow_succ, mul_assoc] using Nat.mul_le_mul_right 77 ih
