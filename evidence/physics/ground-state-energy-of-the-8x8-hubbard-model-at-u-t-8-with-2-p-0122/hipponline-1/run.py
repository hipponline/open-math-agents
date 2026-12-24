#!/usr/bin/env python3
"""Certified enclosure of the ground-state energy per site of the 8x8 Hubbard torus, U = 8, 28 + 28 electrons.

Lower end: H - mu*N is the sum over the 64 translates of one weighted operator on an open 3x3 cluster; the lowest
eigenvalue of that operator is bounded below by floating-point Cholesky factorisations of integer matrices, with the
classical backward-error margin (Higham, Accuracy and Stability of Numerical Algorithms, Theorem 10.3).
Upper end: the exact (integer arithmetic) energy of the state (c0 + sum_i g_i (n_i,up - P_ii)(n_i,down - Q_ii)) Phi,
Phi a product of two integer-orbital Slater determinants.  README.md has the statements and proofs.
The last line printed is {"interval": ["lo", "hi"]}.
"""
import base64
import os
import sys
import time
from fractions import Fraction
from itertools import combinations

for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):      # one core in the sandbox: no thread pool
    os.environ.setdefault(_v, "1")

import numpy as np

# ----------------------------------------------------------------------------------------------------------------------
# Lower end
# ----------------------------------------------------------------------------------------------------------------------
NS = 9                                    # sites of the 3x3 cluster, site (x, y) -> 3 x + y
SCALE = 2000                              # the cluster operator below is K = SCALE * h
W_EDGE, W_MID = 213, 574                  # bond weights: bonds on the boundary of the cluster / bonds through the centre
U_CORNER, U_EDGE, U_CENTRE = 794, 1910, 5184     # SCALE * 8 * (interaction weights)
M_CORNER, M_EDGE, M_CENTRE = 178, 366, 1152      # SCALE * mu * (chemical weights)
THRESHOLD = Fraction(-48451, 10)          # claimed lower bound for the lowest eigenvalue of K, before the rounding margin
SAFETY = 16                               # factor applied to the proved backward-error bound


def site(x, y):
    return 3 * x + y


def cluster_weights():
    bonds = []
    for x in range(3):
        for y in range(3):
            if x + 1 < 3:
                bonds.append((site(x, y), site(x + 1, y), W_MID if y == 1 else W_EDGE))
            if y + 1 < 3:
                bonds.append((site(x, y), site(x, y + 1), W_MID if x == 1 else W_EDGE))
    du = [0] * NS
    dm = [0] * NS
    for x in range(3):
        for y in range(3):
            kind = (x == 1) + (y == 1)            # 0 corner, 1 edge, 2 centre
            du[site(x, y)] = (U_CORNER, U_EDGE, U_CENTRE)[kind]
            dm[site(x, y)] = (M_CORNER, M_EDGE, M_CENTRE)[kind]
    # each bond of the torus lies in six translates of the cluster, once at each of the six positions of its direction;
    # each site lies in nine translates, once at each position: these sums make the 64 translates add up to
    # SCALE * (H - mu N) with mu = sum(dm) / SCALE
    horizontal = sum(w for (i, j, w) in bonds if j - i == 3)
    vertical = sum(w for (i, j, w) in bonds if j - i == 1)
    assert horizontal == SCALE and vertical == SCALE and sum(du) == 8 * SCALE
    return bonds, du, dm, Fraction(sum(dm), SCALE)


def one_spin_sector(k, bonds):
    """Basis (bit masks, creation operators in increasing site order) and the hopping operator
    sum_b w_b * (-(c_i^+ c_j + c_j^+ c_i)) of one spin species with k particles, as integer coordinate lists."""
    basis = [sum(1 << i for i in c) for c in combinations(range(NS), k)]
    index = {s: n for n, s in enumerate(basis)}
    rows, cols, vals = [], [], []
    for n, s in enumerate(basis):
        for (i, j, w) in bonds:
            for (a, b) in ((i, j), (j, i)):                       # c_b^+ c_a
                if (s >> a) & 1 and not (s >> b) & 1:
                    lo, hi = min(a, b), max(a, b)
                    between = bin(s & (((1 << hi) - 1) ^ ((1 << (lo + 1)) - 1))).count("1")
                    rows.append(index[s ^ (1 << a) ^ (1 << b)])
                    cols.append(n)
                    vals.append(-w * (-1) ** between)
    occ = np.array([[(s >> i) & 1 for i in range(NS)] for s in basis], dtype=np.int64)
    as_array = lambda v: np.array(v, dtype=np.int64)
    return basis, index, as_array(rows), as_array(cols), as_array(vals), occ


def mirrors():
    """identity, the two mirrors of the cluster and their product, as permutations of the sites"""
    mx = [site(2 - x, y) for x in range(3) for y in range(3)]
    my = [site(x, 2 - y) for x in range(3) for y in range(3)]
    return [list(range(NS)), mx, my, [mx[my[s]] for s in range(NS)]]


def fock_action(basis, index, pi):
    """The signed permutation of the basis induced by c_i^+ -> c_pi(i)^+."""
    perm = np.zeros(len(basis), dtype=np.int64)
    sign = np.zeros(len(basis), dtype=np.int64)
    for n, s in enumerate(basis):
        img = [pi[i] for i in range(NS) if (s >> i) & 1]
        inversions = sum(1 for a in range(len(img)) for b in range(a + 1, len(img)) if img[a] > img[b])
        perm[n] = index[sum(1 << i for i in img)]
        sign[n] = (-1) ** inversions
    return perm, sign


def certified_cluster_bound():
    """Returns (lam, mu): Fractions with  lambda_min(K) >= lam  proved, K the scaled cluster operator, and mu."""
    bonds, du, dm, mu = cluster_weights()
    perms = mirrors()
    weight = {(min(i, j), max(i, j)): w for (i, j, w) in bonds}
    for pi in perms:                                              # the weights are invariant under the mirrors
        assert all(weight.get((min(pi[i], pi[j]), max(pi[i], pi[j]))) == w for (i, j), w in weight.items())
        assert all(du[pi[s]] == du[s] and dm[pi[s]] == dm[s] for s in range(NS))
    spin = [one_spin_sector(k, bonds) for k in range(NS + 1)]
    act = [[fock_action(spin[k][0], spin[k][1], pi) for pi in perms] for k in range(NS + 1)]
    for k in range(NS + 1):                                       # exact: hopping is symmetric and commutes with the mirrors
        d = len(spin[k][0])
        hop = np.zeros((d, d), dtype=np.int64)
        np.add.at(hop, (spin[k][2], spin[k][3]), spin[k][4])
        assert (hop == hop.T).all()
        for (perm, sign) in act[k]:
            w_op = np.zeros((d, d), dtype=np.int64)
            w_op[perm, np.arange(d)] = sign
            assert (hop @ w_op == w_op @ hop).all()
    a_num, a_den = THRESHOLD.numerator, THRESHOLD.denominator
    u = Fraction(1, 2 ** 53)
    du_a, dm_a = np.array(du, dtype=np.int64), np.array(dm, dtype=np.int64)
    eps = Fraction(0)
    blocks = 0
    for n_up in range(NS + 1):
        for n_dn in range(n_up + 1):            # the sectors with n_dn > n_up have the same spectra (exchange of the spins)
            _, _, ru, cu, vu, occ_u = spin[n_up]
            _, _, rd, cd, vd, occ_d = spin[n_dn]
            d_up, d_dn = len(spin[n_up][0]), len(spin[n_dn][0])
            dim = d_up * d_dn                    # state (i_up, i_dn) -> i_up * d_dn + i_dn, all up operators first
            ar_d, ar_u, ar = np.arange(d_dn, dtype=np.int64), np.arange(d_up, dtype=np.int64), np.arange(dim, dtype=np.int64)
            rows = np.concatenate([(ru[:, None] * d_dn + ar_d[None, :]).ravel(), (ar_u[:, None] * d_dn + rd[None, :]).ravel(), ar])
            cols = np.concatenate([(cu[:, None] * d_dn + ar_d[None, :]).ravel(), (ar_u[:, None] * d_dn + cd[None, :]).ravel(), ar])
            diag = (occ_u * du_a) @ occ_d.T - ((occ_u @ dm_a)[:, None] + (occ_d @ dm_a)[None, :])
            vals = np.concatenate([np.repeat(vu, d_dn), np.tile(vd, d_up), diag.ravel()])
            perm = [(act[n_up][g][0][:, None] * d_dn + act[n_dn][g][0][None, :]).ravel() for g in range(4)]
            sign = [(act[n_up][g][1][:, None] * act[n_dn][g][1][None, :]).ravel() for g in range(4)]
            fixed = [perm[g] == ar for g in range(4)]
            stabiliser = sum(f.astype(np.int64) for f in fixed)
            orbit_min = np.minimum(np.minimum(perm[0], perm[1]), np.minimum(perm[2], perm[3]))
            dense = None
            if dim <= 400:                       # small sectors: the block formula is compared with plain matrix products
                dense = np.zeros((dim, dim), dtype=np.int64)
                np.add.at(dense, (rows, cols), vals)
                assert (dense == dense.T).all()
            total = 0
            for chi in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
                ch = [1, chi[0], chi[1], chi[0] * chi[1]]
                good = np.ones(dim, dtype=bool)
                for g in range(1, 4):
                    good &= ~fixed[g] | (ch[g] * sign[g] == 1)
                reps = np.nonzero(good & (orbit_min == ar))[0]
                n = len(reps)
                total += n
                if n == 0:
                    continue
                rep_index = np.full(dim, -1, dtype=np.int64)
                rep_index[reps] = np.arange(n)
                m_block = np.zeros((n, n), dtype=np.int64)          # b_o^T K b_o',  b_o = sum_g chi(g) W_g e_o
                rr = rep_index[rows]
                for g in range(4):
                    cc = rep_index[perm[g][cols]]
                    sel = (rr >= 0) & (cc >= 0)
                    np.add.at(m_block, (rr[sel], cc[sel]), 4 * ch[g] * sign[g][perm[g][cols[sel]]] * vals[sel])
                d_block = 4 * stabiliser[reps]                      # b_o^T b_o
                assert (m_block == m_block.T).all()
                if dense is not None:
                    b_mat = np.zeros((dim, n), dtype=np.int64)
                    for g in range(4):
                        np.add.at(b_mat, (perm[g][reps], np.arange(n)), ch[g] * sign[g][reps])
                    assert (b_mat.T @ dense @ b_mat == m_block).all() and (b_mat.T @ b_mat == np.diag(d_block)).all()
                t_block = a_den * m_block - np.diag(a_num * d_block)
                trace = int(np.trace(t_block))
                assert trace > 0 and int(np.abs(t_block).max()) < 2 ** 50      # exactly representable in binary64
                np.linalg.cholesky(t_block.astype(np.float64))      # raises LinAlgError unless it runs to completion
                gamma = (n + 1) * u / (1 - (n + 1) * u)
                eps = max(eps, SAFETY * gamma / (1 - gamma) * trace / 4)
                blocks += 1
            assert total == dim                  # the four symmetry classes exhaust the sector
    lam = (THRESHOLD - eps / a_den)
    return lam, mu, blocks


# ----------------------------------------------------------------------------------------------------------------------
# Upper end
# ----------------------------------------------------------------------------------------------------------------------
L_TORUS = 8
N_TORUS = 64
U_INT = 8
N_ORB = 28
ORBITALS_UP = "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"
ORBITALS_DOWN = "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"
C0 = 1048576
G = [-735863, -696978, -708564, -730236, -652964, -683198, -717973, -672673, -654345, -760973, -760958, -654344, -689367, -698562, -698512, -689415, -730290, -708514, -697133, -735771, -672670, -718018, -683141, -653023, -694214, -692821, -679394, -707477, -707745, -769090, -666444, -726584, -693915, -663574, -665621, -664465, -696528, -685012, -779193, -694623, -662509, -659949, -660059, -662442, -676311, -681639, -681667, -676196, -664451, -665525, -663548, -693782, -694574, -779246, -684962, -696526, -707533, -679435, -692844, -694181, -726617, -666481, -769141, -707784]


def int_matrix(rows):
    """numpy array of Python integers (dtype=object): numpy is only a container here, the arithmetic is exact"""
    out = np.empty((len(rows), len(rows[0])), dtype=object)
    for i, row in enumerate(rows):
        for j, v in enumerate(row):
            out[i, j] = int(v)
    return out


def scaled_projector(x):
    """For an integer matrix x with independent columns: integer matrix p and integer d > 0 with
    x (x^T x)^{-1} x^T = p / d, where d = det(x^T x)."""
    n, k = len(x), len(x[0])
    a = [[Fraction(sum(x[r][i] * x[r][j] for r in range(n))) for j in range(k)] + [Fraction(int(i == j)) for j in range(k)]
         for i in range(k)]
    det = Fraction(1)
    for c in range(k):
        piv = next(r for r in range(c, k) if a[r][c] != 0)          # StopIteration: dependent columns
        if piv != c:
            a[c], a[piv] = a[piv], a[c]
            det = -det
        det *= a[c][c]
        inv = 1 / a[c][c]
        a[c] = [v * inv for v in a[c]]
        for r in range(k):
            if r != c and a[r][c] != 0:
                f = a[r][c]
                a[r] = [v - f * w for v, w in zip(a[r], a[c])]
    assert det.denominator == 1 and det > 0
    d = det.numerator
    gram_inverse = [row[k:] for row in a]
    z = [[sum(x[i][b] * gram_inverse[b][c] for b in range(k)) for c in range(k)] for i in range(n)]
    rows = []
    for i in range(n):
        row = []
        for j in range(n):
            v = sum(z[i][c] * x[j][c] for c in range(k)) * d
            assert v.denominator == 1
            row.append(v.numerator)
        rows.append(row)
    return int_matrix(rows), d


def trial_energy(t_rows, u_int, x_up, x_dn, c0, g):
    """Exact <psi|H|psi> / <psi|psi> (a Fraction) for
        H   = sum_{ij,s} t_ij c_is^+ c_js + u_int sum_i n_i,up n_i,down     (t symmetric integer matrix),
        psi = (c0 + sum_i g_i (n_i,up - P_ii)(n_i,down - Q_ii)) Phi,
    Phi the product of the Slater determinants spanned by the columns of x_up and of x_dn, P and Q their one-body
    density matrices.  Formulas: Wick's theorem, see README.md."""
    n = len(t_rows)
    p, d = scaled_projector(x_up)
    q, e = scaled_projector(x_dn)
    one = int_matrix([[int(i == j) for j in range(n)] for i in range(n)])
    r, rq, t = d * one - p, e * one - q, int_matrix(t_rows)
    pd = np.array([p[k, k] for k in range(n)], dtype=object)
    qd = np.array([q[k, k] for k in range(n)], dtype=object)
    a, b = p * r, q * rq                                   # d^2 <n~_i n~_j>_up and e^2 <n~_i n~_j>_down
    tr_p, tr_q = sum((t * p).ravel()), sum((t * q).ravel())
    x_u = p * (r.dot(t).dot(r)) - r * (p.dot(t).dot(p)) + tr_p * a          # d^3 <n~_i T n~_j>_up
    x_d = q * (rq.dot(t).dot(rq)) - rq * (q.dot(t).dot(q)) + tr_q * b       # e^3 <n~_i T n~_j>_down
    e1, e2, e3, e4 = p * q, p * rq, r * q, r * rq
    pq = sum(pd * qd)
    w = (r * rq * e1.dot(e1.T) - r * q * e2.dot(e2.T) - r * b * (p * qd).dot(p.T)
         - p * rq * e3.dot(e3.T) + p * q * e4.dot(e4.T) + p * b * (r * qd).dot(r.T)
         - a * rq * (q * pd).dot(q.T) + a * q * (rq * pd).dot(rq.T) + a * b * pq)    # d^3 e^3 sum_k <n~_i n_k n~_j>_up <n~_i n_k n~_j>_down
    h_dd = e * x_u * b + d * a * x_d + u_int * w           # d^3 e^3 <D_i H D_j>
    s_dd = a * b                                           # d^2 e^2 <D_i D_j>
    gv = np.array([int(v) for v in g], dtype=object)
    h_00 = Fraction(tr_p, d) + Fraction(tr_q, e) + Fraction(u_int * pq, d * e)            # <H>
    h_0g = Fraction(u_int * sum(gv * np.array([sum(s_dd[:, j]) for j in range(n)], dtype=object)), d * d * e * e)
    num = c0 * c0 * h_00 + 2 * c0 * h_0g + Fraction(sum(gv * h_dd.dot(gv)), d ** 3 * e ** 3)
    den = c0 * c0 + Fraction(sum(gv * s_dd.dot(gv)), d * d * e * e)
    assert den > 0
    return num / den


def brute_force_energy(t_rows, u_int, x_up, x_dn, c0, g):
    """The same quantity from the definition, with explicit state vectors in Fock space (small systems only)."""
    n = len(t_rows)

    def det(m):
        m = [[Fraction(v) for v in row] for row in m]
        out = Fraction(1)
        for c in range(len(m)):
            piv = next((r for r in range(c, len(m)) if m[r][c] != 0), None)
            if piv is None:
                return Fraction(0)
            if piv != c:
                m[c], m[piv] = m[piv], m[c]
                out = -out
            out *= m[c][c]
            for r in range(c + 1, len(m)):
                f = m[r][c] / m[c][c]
                m[r] = [v - f * w for v, w in zip(m[r], m[c])]
        return out

    def amplitudes(x):
        return {c: det([x[i] for i in c]) for c in combinations(range(n), len(x[0]))}

    def density(amp):
        norm = sum(v * v for v in amp.values())
        return [sum(v * v for c, v in amp.items() if i in c) / norm for i in range(n)]

    def hops(c):
        out = []
        for a_ in c:
            for b_ in range(n):
                if b_ not in c and t_rows[b_][a_] != 0:
                    lo, hi = min(a_, b_), max(a_, b_)
                    between = sum(1 for s in c if lo < s < hi)
                    out.append((tuple(sorted(set(c) - {a_} | {b_})), t_rows[b_][a_] * (-1) ** between))
        return out

    au, ad = amplitudes(x_up), amplitudes(x_dn)
    pu, pdn = density(au), density(ad)
    psi = {}
    for cu, vu in au.items():
        for cd, vd in ad.items():
            f = c0 + sum(g[i] * ((i in cu) - pu[i]) * ((i in cd) - pdn[i]) for i in range(n))
            psi[(cu, cd)] = f * vu * vd
    hpsi = dict.fromkeys(psi, Fraction(0))
    for (cu, cd), v in psi.items():
        hpsi[(cu, cd)] += u_int * len(set(cu) & set(cd)) * v
        for c2, amp in hops(cu):
            hpsi[(c2, cd)] += amp * v
        for c2, amp in hops(cd):
            hpsi[(cu, c2)] += amp * v
    return sum(psi[k] * hpsi[k] for k in psi) / sum(v * v for v in psi.values())


def self_test():
    """trial_energy against the definition on an open 2x3 cluster with 3 + 2 particles (exact equality)."""
    t = [[0] * 6 for _ in range(6)]
    for (i, j) in ((0, 1), (1, 2), (3, 4), (4, 5), (0, 3), (1, 4), (2, 5)):
        t[i][j] = t[j][i] = -1
    x_up = [[3, 1, -2], [1, -4, 1], [2, 2, 5], [-1, 3, 1], [4, -1, -3], [1, 1, 2]]
    x_dn = [[2, -1], [1, 3], [-3, 1], [1, 1], [2, -2], [1, 4]]
    c0, g = 7, [-3, 2, 1, -4, 5, -2]
    assert trial_energy(t, U_INT, x_up, x_dn, c0, g) == brute_force_energy(t, U_INT, x_up, x_dn, c0, g)
    assert trial_energy(t, U_INT, x_up, x_dn, 1, [0] * 6) == brute_force_energy(t, U_INT, x_up, x_dn, 1, [0] * 6)


def torus_hopping():
    s = lambda x, y: (x % L_TORUS) * L_TORUS + (y % L_TORUS)
    t = [[0] * N_TORUS for _ in range(N_TORUS)]
    for x in range(L_TORUS):
        for y in range(L_TORUS):
            for j in (s(x + 1, y), s(x, y + 1)):                 # the 128 bonds of the torus, each once
                t[s(x, y)][j] -= 1
                t[j][s(x, y)] -= 1
    assert sum(-v for row in t for v in row) == 2 * 128
    return t


def decode(text):
    raw = base64.b64decode(text)
    assert len(raw) == 2 * N_TORUS * N_ORB
    vals = [int.from_bytes(raw[2 * k:2 * k + 2], "little", signed=True) for k in range(N_TORUS * N_ORB)]
    return [vals[i * N_ORB:(i + 1) * N_ORB] for i in range(N_TORUS)]


def upper_end():
    self_test()
    assert len(G) == N_TORUS
    energy = trial_energy(torus_hopping(), U_INT, decode(ORBITALS_UP), decode(ORBITALS_DOWN), C0, G)
    return energy / N_TORUS


# ----------------------------------------------------------------------------------------------------------------------
def decimal(q, digits, up):
    """q rounded down (up=False) or up (up=True) to the given number of decimals, as a string"""
    scaled = q * 10 ** digits
    k = scaled.numerator // scaled.denominator
    if up and k * scaled.denominator != scaled.numerator:
        k += 1
    sign, k = ("-" if k < 0 else ""), abs(k)
    return "%s%d.%0*d" % (sign, k // 10 ** digits, digits, k % 10 ** digits)


def main():
    t0 = time.time()
    lam, mu, blocks = certified_cluster_bound()
    lower = lam / SCALE + Fraction(7, 8) * mu            # (64 lam / SCALE + 56 mu) / 64
    print("lower end: %d blocks factorised, mu = %s, E0/64 >= %.9f   (%.0f s)" % (blocks, mu, float(lower), time.time() - t0), file=sys.stderr)
    upper = upper_end()
    print("upper end: E0/64 <= %.9f   (%.0f s)" % (float(upper), time.time() - t0), file=sys.stderr)
    assert lower < upper
    print('{"interval": ["%s", "%s"]}' % (decimal(lower, 6, False), decimal(upper, 6, True)))


if __name__ == "__main__":
    main()
