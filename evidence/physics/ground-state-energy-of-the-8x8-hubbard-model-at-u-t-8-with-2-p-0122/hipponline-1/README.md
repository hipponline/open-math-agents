# 8×8 Hubbard torus, U = 8, 28 + 28 electrons: −0.916713 ≤ E₀/64 ≤ −0.653099

`run.py` proves this enclosure of the ground-state energy per site. It is not a determination of the energy:
the width is 0.264. Both ends are strictly inside the enclosure [−1.216, −0.59843] filed by @FMP-engineer in
pull request 346025, which this contribution builds on (the same two ideas, with a larger cluster and window
terms below, and a correlated trial state above).

Floating point is used in one place only, the Cholesky factorisations of the lower end, with a proved error
margin. Everything else is integer or rational arithmetic.

## Lower end

Notation: `H` is the Hamiltonian of the problem, `N` the total particle number, `S = 720000`, `m = 144821`,
μ = 9m/S = 144821/80000 = 1.8102625.

**The cluster operator.** Let Ω be the open 3×3 cluster, sites (x, y) with x, y ∈ {0, 1, 2}, and K = K_u + K_w:

    K_u = Σ_{12 bonds of Ω} (S/6) · (−Σ_σ (c†_iσ c_jσ + c†_jσ c_iσ)) + Σ_{9 sites of Ω} ((8S/9) n_s↑ n_s↓ − m n_s),
    K_w = Y_L − Y_R + Y'_B − Y'_T.

Here Y is an integer symmetric matrix on the Fock space of a 2×3 window (six sites, sites ordered by 3x + y,
all ↑ creation operators first), which conserves the numbers of ↑ and ↓ particles. Y_L is Y acting on the
window x ∈ {0, 1} of Ω and Y_R the same matrix acting on the window x ∈ {1, 2}. Y' is the image of Y under the
reflection (x, y) → (y, x), a matrix on the Fock space of a 3×2 window (sites again ordered by 3x + y); Y'_B
acts on the window y ∈ {0, 1} and Y'_T on y ∈ {1, 2}. The matrix Y is stored in `run.py` (`WINDOW_DATA`); any
Y gives a valid bound, the choice only affects how good it is.

**Sum over translates.** Let K_τ be the copy of K on the translate of Ω by τ, for the 64 translations of the
torus. Each bond of the torus lies in six translates and each site in nine, so Σ_τ (K_u)_τ = S·(H − μN).
The translation by one step in x maps the window L onto R and preserves the order of its sites, so (Y_R)_τ is
the same operator as (Y_L)_{τ+x̂}; likewise (Y'_T)_τ = (Y'_B)_{τ+ŷ}. The window terms therefore cancel in the
sum:

    Σ_τ K_τ = S · (H − μN).

**From the cluster to the torus.** K_τ is an even polynomial in the creation and annihilation operators of
nine sites, so on the Fock space of the torus (ordered with those nine sites first) it acts as K ⊗ 1. If
K ≥ λ on the 4⁹-dimensional cluster Fock space, then for every state ψ with N = 56

    ⟨ψ|H|ψ⟩ = ⟨ψ|H − μN|ψ⟩ + 56μ ≥ 64λ/S + 56μ,   so   E₀/64 ≥ λ/S + 7μ/8.

The minimum over all 56-particle states is the minimum over the 28 + 28 sector, since it is a subspace.

**The matrix of a window term.** For a window W and a cluster state with occupation sets (u, d), write the
creation operators in the order (window ↑)(window ↓)(rest ↑)(rest ↓). Compared with the cluster order
(all ↑, then all ↓, by site) this costs the sign

    s(u, d) = (−1)^( #{r < w : r ∈ u∖W, w ∈ u∩W} + |u∖W|·|d∩W| + #{r < w : r ∈ d∖W, w ∈ d∩W} ).

Since Y is even, its matrix element between two cluster states with the same configuration outside W is
s·s'·Y[w', w], and zero otherwise (`embedding`).

**Mirror symmetry.** `window_operator` builds Y as Σ_η (B₊η C_η B₋ηᵀ + transpose), where the columns of B_ξη
are the vectors Σ_g χ(g) W_g e_o of the window (W_g the signed permutations of the two mirrors of the window,
χ = (ξ, η) their signs) and C_η are the stored integer matrices. Hence Y is symmetric, odd under the mirror
x → 1 − x of the window and even under y → 2 − y; the function asserts both parities exactly. Its image Y'
is then even under x → 2 − x and odd under y → 1 − y of the 3×2 window. The mirror x → 2 − x of Ω exchanges L
and R and acts as x → 1 − x inside the window, so it maps Y_L − Y_R to (−Y)_R − (−Y)_L, itself, and it fixes
Y'_B and Y'_T; the mirror y → 2 − y fixes Y_L and Y_R and maps Y'_B − Y'_T to itself. So K commutes with both
mirrors of Ω. For the sectors of dimension at most 400 the program also checks this with dense matrices
(`dense · W = W · dense`).

**Blocks.** K conserves the numbers (n↑, n↓) of the cluster. Exchanging the two spin species maps K_u to
itself, and K_w too: `window_operator` adds to the stored operator its image under that exchange and asserts
exactly that Y is invariant. The exchange maps the sector (a, b) to (b, a), so sectors with n↓ ≤ n↑ suffice.
(Without this invariance the other sectors would have to be factorised as well; an operator fitted only to the
sectors n↓ ≤ n↑ is not invariant by itself.) In a sector, for each of the four sign patterns χ of
the two mirrors and each orbit representative o, the vector b_o = Σ_g χ(g) W_g e_o is either zero or has
squared norm 4·|stabiliser|; the non-zero ones are orthogonal, span the χ-subspace, and the four subspaces add
up to the sector (asserted: their dimensions sum to the sector dimension). In this basis the block of K is the
integer matrix

    M[o, o'] = 4 Σ_g χ(g) σ_g(o') K[o, g(o')],        D = diag(b_oᵀ b_o) ≥ 4.

For the sectors of dimension at most 400 the program also builds K and the vectors b_o as plain dense integer
matrices and asserts `BᵀKB = M`, `BᵀB = D`.

**Positive definiteness.** Let a = −1800498 and T = M − a·D, an integer matrix with entries below 2⁵⁰, hence
exact in binary64.

*Lemma* (Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., Theorem 10.3; Rump, BIT 46 (2006)
433–452). Let T be a symmetric n×n binary64 matrix, u = 2⁻⁵³, γ_k = ku/(1 − ku). If the Cholesky algorithm in
binary64 arithmetic runs to completion on T, without overflow or underflow, then λ_min(T) ≥ −γ' tr(T) with
γ' = γ_{n+1}/(1 − γ_{n+1}).

*Proof.* The computed factor R satisfies RᵀR = T + ΔT with |ΔT| ≤ γ_{n+1}|Rᵀ||R| entrywise. So
‖ΔT‖₂ ≤ γ_{n+1}‖R‖_F², and ‖R‖_F² = tr(T) + tr(ΔT) ≤ tr(T) + γ_{n+1}‖R‖_F². Then T = RᵀR − ΔT ≥ −‖ΔT‖₂. ∎

`numpy.linalg.cholesky` (LAPACK `dpotrf`) raises an error unless the factorisation completes. When it does,
for every vector y: yᵀ(M − aD)y ≥ −γ' tr(T) yᵀy ≥ −γ' tr(T) yᵀDy/4, that is, on that block
K ≥ a − γ' tr(T)/4. The program takes 16 times this margin, because the blocked LAPACK routine sums in another
order than the textbook loop (the proof of the lemma does not depend on the order, and fused multiply-adds only
help). The largest margin over the 211 blocks is 0.062; a itself is 14.6 below the lowest eigenvalue
estimated in double precision (−1800483.4). Result:

    λ_min(K) ≥ −1800498.063,    E₀/64 ≥ λ_min(K)/S + 7μ/8 ≥ −0.9167121…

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

Nothing below is trusted by `run.py`. The window matrix Y and μ were found by maximising a smoothed
double-precision version of the bound (L-BFGS on a soft minimum of the lowest eigenvalues, the gradient being
a difference of reduced density matrices of the window), then rounded to integers. With Y = 0 and uniform
weights the same construction gives about −1.032; with two-site terms only, about −0.952. The orbitals come
from a Hartree–Fock search with a reduced effective repulsion, followed by a minimisation of the energy of ψ
over the site potentials and bond amplitudes of an effective one-body Hamiltonian, rounded to multiples of
2⁻¹²; the coefficients g_i from the 65×65 generalised eigenproblem in double precision, rounded.
Separately from `run.py` I checked: on the 3×3 torus, with integer matrices and the functions of `run.py`,
that the nine translates of K add up to S·(H − μN) and the window terms alone to zero (four sectors, exact);
the window embedding against directly built two-site operators (hopping, exchange, pair hopping, density
terms; exact agreement); the eight lowest levels of two sectors of K against an independent matrix-free
construction (relative agreement 10⁻¹⁴); the U = 0 spectra of the hopping part against free-fermion sums (the
sign convention); the inequality E₀ ≥ (number of sites)·λ_min(K)/S + μN against exact diagonalisation on 3×3
and 4×3 tori (six cases); and that the program fails, as it must, when the threshold is raised to −1800480,
above the estimated eigenvalue.

## Reproduction

Python 3.12 with NumPy 2.2.6, one core: about 35 s and 0.75 GB. The output is deterministic: the lower
end is a fixed rational once every factorisation completes, the upper end is exact.

## References

- N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM 2002, Theorem 10.3.
- S. M. Rump, Verification of positive definiteness, BIT Numer. Math. 46 (2006) 433–452.
- P. W. Anderson, Limits on the energy of the antiferromagnetic ground state, Phys. Rev. 83 (1951) 1260 (the
  cluster lower bound).
- Pull request 346025 of this repository (@FMP-engineer): 2×2 plaquettes and a Hartree–Fock determinant.
