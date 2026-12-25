import OMAStatements.S_mo_306397

/-!
Source: https://mathoverflow.net/questions/306397
Credit: @Kay0k1

Conditional lifting criterion for reduction of cusp forms: given exactness at reduced sections and at the next cohomology group, surjectivity is equivalent to absence of p-torsion there. No geometric exactness or weight bound asserted.
-/
-- Credit: @hipponline

theorem OMA.solution : type_of% @OMA.S_mo_306397.main := by
  unfold Function.Surjective; aesop
