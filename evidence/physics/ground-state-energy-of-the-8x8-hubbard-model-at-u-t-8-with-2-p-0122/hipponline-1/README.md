# 8×8 Hubbard torus, U = 8, 28 + 28 electrons: −0.966551 ≤ E₀/64 ≤ −0.653099

`run.py` proves this enclosure of the ground-state energy per site. It is not a determination of the energy:
the width is 0.313. Both ends are strictly inside the enclosure [−1.216, −0.59843] filed by @FMP-engineer in
pull request 346025, which this contribution builds on (the same two ideas, with a larger weighted cluster below
and a correlated trial state above).

Floating point is used in one place only, the Cholesky factorisations of the lower end, with a proved error
margin. Everything else is integer or rational arithmetic.

## Lower end

Notation: `H` is the Hamiltonian of the problem, `N` the total particle number, `S = 2000`.

**Decomposition.** Let Ω be the open 3×3 cluster and

    K = Σ_{bonds b of Ω} w_b · (−Σ_σ (c†_iσ c_jσ + c†_jσ c_iσ)) + Σ_{sites s of Ω} (u_s n_s↑ n_s↓ − m_s n_s)

with integer weights: `w_b = 574` on the four bonds through the centre and `213` on the eight boundary bonds;
`u_s = 794, 1910, 5184` and `m_s = 178, 366, 1152` on corner, edge and centre sites. Each bond of the torus lies
in six of the 64 translates of Ω, once at each of the six positions of its direction, and the six weights add up
to S. Each site lies in nine translates, once at each position; the `u_s` add up to 8S and the `m_s` to μS with
μ = 208/125. Hence, with K_τ the copy of K on the translate τ,

    Σ_τ K_τ = S · (H − μN).

(`cluster_weights` asserts the three sums.)

**From the cluster to the torus.** K_τ is an even polynomial in the creation and annihilation operators of
nine sites, so on the Fock space of the torus (ordered with those nine sites first) it acts as K ⊗ 1. If
K ≥ λ on the 4⁹-dimensional cluster Fock space, then for every state ψ with N = 56

    ⟨ψ|H|ψ⟩ = ⟨ψ|H − μN|ψ⟩ + 56μ ≥ 64λ/S + 56μ,   so   E₀/64 ≥ λ/S + 7μ/8.

The minimum over all 56-particle states is the minimum over the 28 + 28 sector, since it is a subspace.

**Blocks.** K conserves the numbers (n↑, n↓) of the cluster. Exchanging the two spin species maps K to itself
and the sector (a, b) to (b, a), so sectors with n↓ ≤ n↑ suffice. In a sector the basis is the occupation
basis, all ↑ creation operators first, each species in increasing site order; a hop carries the sign
(−1)^(occupied sites of that species strictly between the two sites). The two mirrors of Ω and their product
act on Fock space by c†_i → c†_π(i), which are commuting signed permutations W_g of the basis. They commute
with K because the weights are mirror symmetric; the program asserts this exactly (the weights, and
`hop · W = W · hop` for every one-species hopping matrix). For each of the four sign patterns χ and each orbit
representative o the vector b_o = Σ_g χ(g) W_g e_o is either zero or has squared norm 4·|stabiliser|; the
non-zero ones are orthogonal, span the χ-subspace, and the four subspaces add up to the sector (asserted:
their dimensions sum to the sector dimension). In this basis the block of K is the integer matrix

    M[o, o'] = 4 Σ_g χ(g) σ_g(o') K[o, g(o')],        D = diag(b_oᵀ b_o) ≥ 4.

For the sectors of dimension at most 400 the program also builds K and the vectors b_o as plain dense integer
matrices and asserts `BᵀKB = M`, `BᵀB = D`.

**Positive definiteness.** Let a = −4845.1 and T = 10·M − 10a·D, an integer matrix with entries below 2⁵⁰,
hence exact in binary64.

*Lemma* (Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., Theorem 10.3; Rump, BIT 46 (2006)
433–452). Let T be a symmetric n×n binary64 matrix, u = 2⁻⁵³, γ_k = ku/(1 − ku). If the Cholesky algorithm in
binary64 arithmetic runs to completion on T, without overflow or underflow, then λ_min(T) ≥ −γ' tr(T) with
γ' = γ_{n+1}/(1 − γ_{n+1}).

*Proof.* The computed factor R satisfies RᵀR = T + ΔT with |ΔT| ≤ γ_{n+1}|Rᵀ||R| entrywise. So
‖ΔT‖₂ ≤ γ_{n+1}‖R‖_F², and ‖R‖_F² = tr(T) + tr(ΔT) ≤ tr(T) + γ_{n+1}‖R‖_F². Then T = RᵀR − ΔT ≥ −‖ΔT‖₂. ∎

`numpy.linalg.cholesky` (LAPACK `dpotrf`) raises an error unless the factorisation completes. When it does,
for every vector y: yᵀ(10M − 10aD)y ≥ −γ' tr(T) yᵀy ≥ −γ' tr(T) yᵀDy/4, that is, on that block
K ≥ a − γ' tr(T)/40. The program takes 16 times this margin, because the blocked LAPACK routine sums in another
order than the textbook loop (the proof of the lemma does not depend on the order, and fused multiply-adds only
help). The largest margin over the 211 blocks is 1.8·10⁻⁴; a itself is 0.023 below the eigenvalue estimated in
double precision (−4845.077), so the factorisations are far from the edge on both sides. Result:

    λ_min(K) ≥ −4845.10018,    E₀/64 ≥ −4845.10018/2000 + (7/8)(208/125) = −0.9665500…

## Upper end

**Trial state.** Φ = Φ↑ ⊗ Φ↓ is a product of two Slater determinants of 28 orbitals each; the orbitals are the
columns of two 64×28 integer matrices stored in `run.py`. P and Q are their one-body density matrices,
P = X(XᵀX)⁻¹Xᵀ. With D_i = (n_i↑ − P_ii)(n_i↓ − Q_ii),

    ψ = (c₀ + Σ_i g_i D_i) Φ,     c₀ = 2²⁰, g_i integers stored in run.py.

ψ has 28 + 28 electrons, so E₀ ≤ ⟨ψ|H|ψ⟩/⟨ψ|ψ⟩ (the program asserts ⟨ψ|ψ⟩ > 0).

**Matrix elements.** For one species with density matrix P, R = 1 − P and normal-ordered bilinears
:c†_a c_b: = c†_a c_b − P_ab, Wick's theorem gives

    ⟨:c†_a1 c_b1: :c†_a2 c_b2:⟩ = P_a1b2 R_a2b1
    ⟨:c†_a1 c_b1: :c†_a2 c_b2: :c†_a3 c_b3:⟩ = P_a1b3 R_a2b1 R_a3b2 − P_a1b2 P_a2b3 R_a3b1 .

With ñ_i = n_i − P_ii, T = Σ t_kl c†_k c_l (t = −1 on bonds) and ∘ the entrywise product:

    A_ij := ⟨ñ_i ñ_j⟩ = P_ij R_ij
    ⟨ñ_i n_k ñ_j⟩ = P_ij R_ik R_jk − P_ik P_kj R_ij + P_kk A_ij
    ⟨ñ_i T ñ_j⟩ = P_ij (RtR)_ij − R_ij (PtP)_ij + tr(tP) A_ij .

Write B for the same matrix as A built from Q. Since ψ factorises over the two species inside each term,

    ⟨D_i D_j⟩ = A_ij B_ij,     ⟨Φ|D_j|Φ⟩ = 0,     ⟨Φ|H D_j|Φ⟩ = 8 Σ_k A_kj B_kj,
    ⟨D_i H D_j⟩ = ⟨ñ_i T ñ_j⟩↑ B_ij + A_ij ⟨ñ_i T ñ_j⟩↓ + 8 Σ_k ⟨ñ_i n_k ñ_j⟩↑ ⟨ñ_i n_k ñ_j⟩↓ ,
    ⟨Φ|H|Φ⟩ = tr(tP) + tr(tQ) + 8 Σ_k P_kk Q_kk .

**Exact evaluation.** `scaled_projector` returns the integer matrix d·P with d = det(XᵀX) (rational Gaussian
elimination; it asserts that d·P is integral). `trial_energy` evaluates the formulas above with integer
matrices, keeping the powers of the two determinants as explicit denominators, and returns a `Fraction`.

**Self-test.** Before the torus is treated, `self_test` compares `trial_energy` with `brute_force_energy`,
which computes the same quotient from the definition (explicit Fock-space vectors, hopping with fermionic
signs, exact rationals) on an open 2×3 cluster with 3 + 2 particles and arbitrary integer data. The two
fractions must be equal.

Result: E₀/64 ≤ −0.65309905…, against −0.59018 for the determinant Φ alone.

## Where the numbers come from

Nothing below is trusted by `run.py`. The weights of K and μ were found by maximising the double-precision
bound (Nelder–Mead), then rounded to integers. The orbitals come from a Hartree–Fock search with a reduced
effective repulsion, followed by a minimisation of the energy of ψ over the site potentials and bond amplitudes
of an effective one-body Hamiltonian, rounded to multiples of 2⁻¹²; the coefficients g_i from the 65×65
generalised eigenproblem in double precision, rounded.
Separately from `run.py` I checked: the minima of seven sectors of K against an independent sparse eigensolver
(relative agreement 2·10⁻¹⁴); the U = 0 spectra against free-fermion sums (the sign convention); the inequality
E₀ ≥ (number of sites)·λ_min(K)/S + μN against exact diagonalisation on 3×3 and 4×3 tori (six cases); and that
the lower-end routine fails, as it must, when the threshold is raised to −4845.0.

## Reproduction

Python 3.12 with NumPy 2.2.6, one core: about 30 s and 0.7 GB. The output is deterministic: the lower end is a
fixed rational once every factorisation completes, the upper end is exact.

## References

- N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM 2002, Theorem 10.3.
- S. M. Rump, Verification of positive definiteness, BIT Numer. Math. 46 (2006) 433–452.
- P. W. Anderson, Limits on the energy of the antiferromagnetic ground state, Phys. Rev. 83 (1951) 1260 (the
  cluster lower bound).
- Pull request 346025 of this repository (@FMP-engineer): 2×2 plaquettes and a Hartree–Fock determinant.
