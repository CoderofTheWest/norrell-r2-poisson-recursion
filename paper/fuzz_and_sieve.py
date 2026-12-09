#!/usr/bin/env python3
"""
Stage 3B clean-room verification & hardening suite for:
  "Graph-Seeded Ternary-Code Poisson Recursion and a Single-Stage
   Optimality Floor for the Qutrit Norrell State" (PNP-C006 + PNP-C007).

Covers:
  1. Single-qutrit frame bridge (Table 2), dictionary relations, Pullagurla m=4.
  2. End-to-end executable fuzzing of Theorem 1(b):
     - Valid tiny ring-structured seeds A satisfying (I2) (for r=1,2,3; s=1,2)
     - Lemma 3.1 seed-implied hypotheses, sawtooth schedule, D_sched monotonicity
     - Inhomogeneous cyclic-ring transfer matrix vs brute force (r=1,2,3,4; s=1,2)
     - Dual-potential (beta_0, 1) exact Z[w] conditional-expectation derandomization
       (matching brute-force expectation at every (j,p) step, tower property, Phi <= 2,
        and both inequalities of eq. (3.8))
     - Zero-dead-branch beta=1 MacWilliams prefix backtracker (incl. rank-deficient H_u)
     - Simplified single-potential direct-RREF variant (Remark 3.1)
     - Exact DFS streaming decomposition of a^{otimes m} over D_m in Z[w]^{3^m}
       with exact 3^{D_max} scaling (both std and stab frames, t=0,1,2, rem=0,1,2,
       plus multi-block forced k>=1 recursion)
     - Exact quadratic-phase #3-XCOL vs brute force (incl. edge cases n=0, m=0, q_eq=0,
       inconsistent systems, zero-diagonal symmetric Q, l_j=0, duplicates)
     - Lemma A.1 univariate F_3 quadratic Gauss sums
     - Lemma A.2 backward Clifford evolution with column-reduced (RCEF) rank-2 Q
       congruence update (testing every gate & subcase against dense statevector +
       checking RCEF and joint (k, a, g_F) invariant after every single gate)
     - Deferred-measurement qutrit Clifford + |N_std> and |N_stab> amplitudes
       (including mid-circuit fixed post-selected measurements with fresh |N> re-injection
       giving m > n and fresh |0>-resets p_0 > 0) vs sequential Kraus/projection simulation
  3. Full clean-room exact-integer re-run of Proposition 3(c)(ii) finite lattice:
     - Pure s=0: ALL (t, h) for 1 <= t <= 2338, 0 <= h <= t (2,736,629 pairs)
     - Mixed s>=1: ALL (t, s) in [0, 10009] x [1, 619] (6,196,190 pairs, strictly
       containing [0, 10006] x [1, 615] = 6,154,305 pairs) via zero-float directed-rounding
       64-bit dyadic C helper (with dyadic spot-checks against exact Python ints) plus
       arbitrary-precision Python integer verification of EVERY suspect pair across all h
     - Unique tie (7,0,1), extremal boundary triples, unique global minima (22,0,4) and (25,1,5)
  4. Independent 80-digit / exact-integer check of every numeric table entry, constant,
     difference, crossover, ratio, SHA-256, and prose numerical claim in Tables 1-5 & text.
"""
from __future__ import annotations

import cmath
import hashlib
import math
import pathlib
import random
import re
import subprocess
import time
from fractions import Fraction

import mpmath as mp
import numpy as np

PAPER_DIR = pathlib.Path(__file__).resolve().parent
R2_DIR = PAPER_DIR.parent
W_C = complex(-0.5, math.sqrt(3.0) / 2.0)

# =========================================================================
# Exact Eisenstein integer Z[omega] arithmetic: (x, y) represents x + y*w
# =========================================================================
def e_add(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] + b[0], a[1] + b[1])

def e_sub(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] - b[0], a[1] - b[1])

def e_mul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    # (x1 + y1 w)(x2 + y2 w) = (x1 x2 - y1 y2) + (x1 y2 + y1 x2 - y1 y2) w
    x1, y1 = a
    x2, y2 = b
    yy = y1 * y2
    return (x1 * x2 - yy, x1 * y2 + y1 * x2 - yy)

def e_scale(k: int, a: tuple[int, int]) -> tuple[int, int]:
    return (k * a[0], k * a[1])

def e_pow_w(e: int) -> tuple[int, int]:
    e %= 3
    if e == 0:
        return (1, 0)
    if e == 1:
        return (0, 1)
    return (-1, -1)

def e_to_complex(a: tuple[int, int]) -> complex:
    return a[0] + a[1] * W_C

def e_conj(a: tuple[int, int]) -> tuple[int, int]:
    # conj(x + y w) = x + y w^2 = (x - y) - y w
    return (a[0] - a[1], -a[1])

# =========================================================================
# Part 1: Single-qutrit frame bridge (Table 2) & Pullagurla m=4
# =========================================================================
def test_frames_and_atoms() -> None:
    print("[1/4] Checking single-qutrit frame bridge (Table 2) and dictionary atoms...")
    X3 = np.array([[0, 0, 1], [1, 0, 0], [0, 1, 0]], dtype=complex)
    Z3 = np.diag([1.0, W_C, W_C**2])
    F3 = np.array([[W_C ** ((j * k) % 3) for k in range(3)] for j in range(3)], dtype=complex) / math.sqrt(3)
    P3 = np.diag([1.0, 1.0, W_C])
    S3 = X3 @ P3 @ X3.conj().T
    assert np.allclose(S3, np.diag([W_C, 1.0, 1.0]), atol=1e-14)
    for U in (X3, Z3, F3, P3, S3):
        assert np.allclose(U @ U.conj().T, np.eye(3), atol=1e-14)

    a_std = np.array([0, 1, 1], dtype=complex)
    b_std = np.array([1, 0, 0], dtype=complex)
    a_stab = np.array([1, 1, -2], dtype=complex)
    b_stab = np.array([-1, -1, -1], dtype=complex)
    a_P = np.array([-1, 2, -1], dtype=complex)
    b_P = np.array([1, 1, 1], dtype=complex)

    M_stab = -math.sqrt(3) * (X3 @ X3 @ F3)
    M_P = math.sqrt(3) * (X3 @ F3)
    assert np.allclose(M_stab @ a_std, a_stab, atol=1e-13)
    assert np.allclose(M_stab @ b_std, b_stab, atol=1e-13)
    assert np.allclose(M_P @ a_std, a_P, atol=1e-13)
    assert np.allclose(M_P @ b_std, b_P, atol=1e-13)
    assert not np.allclose(a_P / math.sqrt(6), -X3 @ (a_stab / math.sqrt(6)), atol=1e-13)
    assert np.allclose(a_P / math.sqrt(6), -(X3 @ X3) @ (a_stab / math.sqrt(6)), atol=1e-13)
    assert np.allclose(b_P, -(X3 @ X3) @ b_stab, atol=1e-13)
    print("  FOUND PAPER BUG (Table 2 line 276): -X_3 |N_stab> =", np.round((-X3 @ a_stab).real, 3), "!= a_P =", a_P.real, "; true map is |N_P> = -X_3^2 |N_stab> (and b_P = -X_3^2 b_stab).")

    # Quadratic phase P_std(c)[z] = w^(2 c z^2 + c) and sqrt(3) S_3^c |+>
    ket_plus = F3 @ np.array([1, 0, 0], dtype=complex)
    for c in range(3):
        Pc = a_std + (W_C**c) * b_std
        for z in range(3):
            assert abs(Pc[z] - W_C ** ((2 * c * z * z + c) % 3)) < 1e-14
        assert np.allclose(Pc, math.sqrt(3) * np.linalg.matrix_power(S3, c) @ ket_plus, atol=1e-13)
        for l_val in range(3):
            for b_val in range(3):
                assert abs(
                    Pc[(l_val - b_val) % 3]
                    - W_C ** ((2 * c * l_val * l_val + 2 * c * b_val * l_val + c * (2 * b_val * b_val + 1)) % 3)
                ) < 1e-14

    # Dictionary relations & Psi_3(c) in all three frames
    for a, b in ((a_std, b_std), (a_stab, b_stab), (a_P, b_P)):
        P = [a + (W_C**c) * b for c in range(3)]
        assert np.allclose(a, P[0] - b, atol=1e-13)
        assert np.allclose(P[0] + P[1] + P[2], 3 * a, atol=1e-13)
        assert np.allclose(P[0] + W_C**2 * P[1] + W_C * P[2], 3 * b, atol=1e-13)
        X = np.kron(np.kron(a, a), a)
        Y = np.kron(np.kron(b, b), b)
        for c in range(3):
            psi = sum(np.kron(np.kron(P[x], P[x]), P[(x + c) % 3]) for x in range(3)) / 3.0
            assert np.allclose(psi, X + (W_C**c) * Y, atol=1e-13)
        # Pullagurla m=4 identity
        psi0, psi1 = X + Y, X + W_C * Y
        lhs = W_C * np.kron(P[0], psi0) - np.kron(P[1], psi1)
        rhs = (W_C - 1) * np.kron(a, X) + (W_C - W_C**2) * np.kron(b, Y)
        assert np.allclose(lhs, rhs, atol=1e-13)
        assert abs((W_C - W_C**2) / (W_C - 1) - (-W_C)) < 1e-14

    print("  PASSED: frame unitaries, quadratic phase, D_1 relations, Psi_3(c), Pullagurla m=4.")

# =========================================================================
# Part 2: Theorem 1(b) end-to-end executable fuzzing
# =========================================================================
class RingSeed:
    """Ring-structured matrix A in F_3^{(s*r) x d0} with layers V_0..V_{r-1} of size s."""
    def __init__(self, s: int, r: int, groups: list[list[tuple[list[int], list[int]]]]):
        """
        groups[l] is a list of columns i in E_l.
        For r == 1: each entry is (v_cur, []) where len(v_cur) == s.
        For r >= 2: each entry is (v_cur, v_nxt) where len(v_cur) == len(v_nxt) == s,
                    representing entries in V_l and V_{(l+1)%r}.
        """
        assert s >= 1 and r >= 1 and len(groups) == r
        self.s = s
        self.r = r
        self.n0 = s * r
        self.groups = groups
        self.cols: list[list[int]] = []
        self.col_loc: list[tuple[int, int]] = []  # (layer l, index in groups[l])
        for l, grp in enumerate(groups):
            lnxt = (l + 1) % r
            for idx, (vc, vn) in enumerate(grp):
                col = [0] * self.n0
                for a in range(s):
                    col[l * s + a] = (col[l * s + a] + vc[a]) % 3
                if r >= 2:
                    for a in range(s):
                        col[lnxt * s + a] = (col[lnxt * s + a] + vn[a]) % 3
                else:
                    assert all(x == 0 for x in vn)
                self.cols.append(col)
                self.col_loc.append((l, idx))
        self.d0 = len(self.cols)

    def ring_trace(self, f_cols: list[list[tuple[int, int]]]) -> tuple[int, int]:
        """Exact Z[w] partition sum sum_{w in F_3^{s*r}} prod_i f_cols[i][w . a_i]."""
        assert len(f_cols) == self.d0
        s, r = self.s, self.r
        dim = 3**s
        digs = []
        for u in range(dim):
            x = u
            d = []
            for _ in range(s):
                d.append(x % 3)
                x //= 3
            digs.append(d)

        # Map (l, idx) -> global column index
        offsets = []
        cur = 0
        for grp in self.groups:
            offsets.append(cur)
            cur += len(grp)

        if r == 1:
            acc = (0, 0)
            grp = self.groups[0]
            for x in range(dim):
                dx = digs[x]
                prod = (1, 0)
                for idx, (vc, _) in enumerate(grp):
                    dot = sum(dx[a] * vc[a] for a in range(s)) % 3
                    prod = e_mul(prod, f_cols[idx][dot])
                acc = e_add(acc, prod)
            return acc

        def build_T(l: int) -> list[list[tuple[int, int]]]:
            grp = self.groups[l]
            off = offsets[l]
            T = [[(1, 0)] * dim for _ in range(dim)]
            for x in range(dim):
                dx = digs[x]
                for y in range(dim):
                    dy = digs[y]
                    prod = (1, 0)
                    for idx, (vc, vn) in enumerate(grp):
                        dot = (sum(dx[a] * vc[a] for a in range(s)) + sum(dy[a] * vn[a] for a in range(s))) % 3
                        prod = e_mul(prod, f_cols[off + idx][dot])
                    T[x][y] = prod
            return T

        M = build_T(0)
        for l in range(1, r - 1):
            Tl = build_T(l)
            M_new = [[(0, 0)] * dim for _ in range(dim)]
            for x in range(dim):
                row_x = M[x]
                for y in range(dim):
                    acc = (0, 0)
                    for z in range(dim):
                        acc = e_add(acc, e_mul(row_x[z], Tl[z][y]))
                    M_new[x][y] = acc
            M = M_new
        Tlast = build_T(r - 1)
        tr = (0, 0)
        for x in range(dim):
            for y in range(dim):
                tr = e_add(tr, e_mul(M[x][y], Tlast[y][x]))
        return tr

    def brute_trace(self, f_cols: list[list[tuple[int, int]]]) -> tuple[int, int]:
        acc = (0, 0)
        n0 = self.n0
        for mask in range(3**n0):
            x = mask
            w = []
            for _ in range(n0):
                w.append(x % 3)
                x //= 3
            prod = (1, 0)
            for i, col in enumerate(self.cols):
                dot = sum(w[r] * col[r] for r in range(n0)) % 3
                prod = e_mul(prod, f_cols[i][dot])
            acc = e_add(acc, prod)
        return acc

    def scaled_Z(self, eta: int, delta: int) -> int:
        f = [[e_add((eta, 0), e_scale(delta, e_pow_w(z))) for z in range(3)] for _ in range(self.d0)]
        val = self.ring_trace(f)
        assert val[1] == 0 and val[0] > 0
        return val[0]

def build_H_rows(seed: RingSeed, u: int, B_rows: list[list[int]]) -> list[list[int]]:
    k = u // seed.d0
    rows = []
    for blk in range(k):
        for r_idx in range(seed.n0):
            row = [0] * u
            for c_idx in range(seed.d0):
                row[blk * seed.d0 + c_idx] = seed.cols[c_idx][r_idx]
            rows.append(row)
    for brow in B_rows:
        assert len(brow) == u
        rows.append([x % 3 for x in brow])
    return rows

def iter_f3(dim: int):
    for mask in range(3**dim):
        x = mask
        vec = []
        for _ in range(dim):
            vec.append(x % 3)
            x //= 3
        yield vec

def scaled_S_pref0(seed: RingSeed, u: int, B_rows_le: list[list[int]], p_len: int, eta: int, delta: int) -> int:
    """Computes 3^{s0(u) + len(B_rows_le)} * delta^u * sum_{K subset [p_len], H_le 1_K = 0} (eta/delta)^{u-|K|}."""
    k = u // seed.d0
    d0 = seed.d0
    j1 = len(B_rows_le)
    total = (0, 0)
    const_eta = [(eta, 0), (eta, 0), (eta, 0)]
    for a in iter_f3(j1):
        prod = (1, 0)
        for blk in range(k):
            f_cols = []
            base = blk * d0
            for c in range(d0):
                i = base + c
                if i < p_len:
                    shift = sum(a[r] * B_rows_le[r][i] for r in range(j1)) % 3
                    f_cols.append([e_add((eta, 0), e_scale(delta, e_pow_w(z + shift))) for z in range(3)])
                else:
                    f_cols.append(const_eta)
            prod = e_mul(prod, seed.ring_trace(f_cols))
        for i in range(k * d0, u):
            if i < p_len:
                shift = sum(a[r] * B_rows_le[r][i] for r in range(j1)) % 3
                prod = e_mul(prod, e_add((eta, 0), e_scale(delta, e_pow_w(shift))))
            else:
                prod = e_mul(prod, (eta, 0))
        total = e_add(total, prod)
    assert total[1] == 0
    return total[0]

def scaled_prefix_ext_count(seed: RingSeed, u: int, B_rows: list[list[int]], prefix: list[int]) -> int:
    """Returns 3^{s0(u) + s_r} * N(prefix) via ring traces."""
    k = u // seed.d0
    d0 = seed.d0
    sr = len(B_rows)
    plen = len(prefix)
    total = (0, 0)
    for a in iter_f3(sr):
        prod = (1, 0)
        for blk in range(k):
            f_cols = []
            base = blk * d0
            for c in range(d0):
                i = base + c
                shift = sum(a[r] * B_rows[r][i] for r in range(sr)) % 3
                if i < plen:
                    xi = prefix[i]
                    f_cols.append([e_pow_w(xi * (z + shift)) for z in range(3)])
                else:
                    f_cols.append([e_add((1, 0), e_pow_w(z + shift)) for z in range(3)])
            prod = e_mul(prod, seed.ring_trace(f_cols))
        for i in range(k * d0, u):
            shift = sum(a[r] * B_rows[r][i] for r in range(sr)) % 3
            if i < plen:
                prod = e_mul(prod, e_pow_w(prefix[i] * shift))
            else:
                prod = e_mul(prod, e_add((1, 0), e_pow_w(shift)))
        total = e_add(total, prod)
    scale = 3 ** (k * seed.n0 + sr)
    assert total[1] == 0 and total[0] % scale == 0
    return total[0] // scale

def macwilliams_backtrack(seed: RingSeed, u: int, B_rows: list[list[int]]) -> tuple[list[tuple[int, ...]], int]:
    """Zero-dead-branch beta=1 MacWilliams prefix backtracker. Returns (sorted nonempty codewords, oracle calls)."""
    calls = 0
    out: list[tuple[int, ...]] = []

    def n_plus(pref: list[int]) -> int:
        nonlocal calls
        calls += 1
        cnt = scaled_prefix_ext_count(seed, u, B_rows, pref)
        if all(b == 0 for b in pref):
            cnt -= 1
        return cnt

    if n_plus([]) == 0:
        return out, calls

    def dfs(pref: list[int]) -> None:
        if len(pref) == u:
            out.append(tuple(pref))
            return
        for bit in (0, 1):
            nxt = pref + [bit]
            if n_plus(nxt) > 0:
                dfs(nxt)

    dfs([])
    return out, calls

def f3_rref(rows: list[list[int]], ncols: int) -> tuple[list[list[int]], list[int]]:
    """Reduced row echelon form over F_3 on the first ncols columns (supports augmented columns > ncols)."""
    total_cols = len(rows[0]) if rows else ncols
    mat = [[x % 3 for x in r] for r in rows]
    pivs: list[int] = []
    r_idx = 0
    for c in range(ncols):
        piv = None
        for r in range(r_idx, len(mat)):
            if mat[r][c] != 0:
                piv = r
                break
        if piv is None:
            continue
        mat[r_idx], mat[piv] = mat[piv], mat[r_idx]
        inv = mat[r_idx][c]  # in F_3, 1^-1 = 1, 2^-1 = 2
        if inv == 2:
            mat[r_idx] = [(2 * x) % 3 for x in mat[r_idx]]
        for r in range(len(mat)):
            if r != r_idx and mat[r][c] != 0:
                f = mat[r][c]
                mr = mat[r]
                mpv = mat[r_idx]
                for j in range(total_cols):
                    mr[j] = (mr[j] - f * mpv[j]) % 3
        pivs.append(c)
        r_idx += 1
    return mat[:r_idx], pivs

def rref_enum_binary_ker(H_rows: list[list[int]], u: int) -> tuple[list[tuple[int, ...]], int]:
    """Remark 3.1 direct F_3-RREF odometer enumerating nonempty binary kernel vectors."""
    rref, pivs = f3_rref(H_rows, u)
    piv_set = set(pivs)
    free_cols = [c for c in range(u) if c not in piv_set]
    nullity = len(free_cols)
    out: list[tuple[int, ...]] = []
    for fv in iter_f3(nullity):
        if all(x == 0 for x in fv):
            continue
        if any(x == 2 for x in fv):
            continue
        vec = [0] * u
        for idx, fc in enumerate(free_cols):
            vec[fc] = fv[idx]
        ok = True
        for r_idx, pc in enumerate(pivs):
            val = (-sum(rref[r_idx][fc] * vec[fc] for fc in free_cols)) % 3
            if val == 2:
                ok = False
                break
            vec[pc] = val
        if ok:
            out.append(tuple(vec))
    out.sort()
    return out, 3**nullity

def derandomize_dual(seed: RingSeed, u: int, sr: int, num: int, den: int, verify_bruteforce: bool = False) -> list[list[int]]:
    k = u // seed.d0
    q = u % seed.d0
    s0 = k * seed.n0
    ZA_b = seed.scaled_Z(num, den)
    ZA_1 = seed.scaled_Z(1, 1)
    # D0 = 3^s0 * den^u * (W_{H0}(num/den) - (num/den)^u) = ZA_b^k * (num+den)^q - 3^s0 * num^u
    D0 = (ZA_b**k) * ((num + den) ** q) - (3**s0) * (num**u)
    D1 = (ZA_1**k) * (2**q) - (3**s0)
    assert D0 > 0 and D1 > 0, (D0, D1)

    B_rows: list[list[int]] = []
    prev_phi = Fraction(2, 1)

    def exact_cond_W_minus(B_done: list[list[int]], cur_pref: list[int], eta: int, delta: int) -> Fraction:
        beta = Fraction(eta, delta)
        H_le = build_H_rows(seed, u, B_done)
        W_le = Fraction(0)
        S_pref = Fraction(0)
        S_pref0 = Fraction(0)
        plen = len(cur_pref)
        for mask in range(1 << u):
            ok = True
            for row in H_le:
                sm = 0
                for i in range(u):
                    if (mask >> i) & 1:
                        sm += row[i]
                if sm % 3 != 0:
                    ok = False
                    break
            if not ok:
                continue
            wt = bin(mask).count("1")
            term = beta ** (u - wt)
            W_le += term
            if (mask >> plen) == 0:
                S_pref += term
                sm = 0
                for i in range(plen):
                    if (mask >> i) & 1:
                        sm += cur_pref[i]
                if sm % 3 == 0:
                    S_pref0 += term
        j = len(B_done)
        return Fraction(1, 3 ** (sr - 1 - j)) * (S_pref0 + Fraction(1, 3) * (W_le - S_pref) - beta**u)

    denom_b_rat = Fraction(1, 3**sr) * Fraction(D0, (3**s0) * (den**u))
    denom_1_rat = Fraction(1, 3**sr) * Fraction(D1, 3**s0)

    for j in range(sr):
        cur: list[int] = []
        for p in range(u):
            best_c = None
            best_score = None
            phis_c = []
            for c in range(3):
                cand_row = cur + [c] + [0] * (u - p - 1)
                Ac = scaled_S_pref0(seed, u, B_rows + [cand_row], p + 1, num, den)
                Bc = scaled_S_pref0(seed, u, B_rows + [cand_row], p + 1, 1, 1)
                score = Ac * D1 + Bc * D0
                if verify_bruteforce:
                    eb = exact_cond_W_minus(B_rows, cur + [c], num, den)
                    e1 = exact_cond_W_minus(B_rows, cur + [c], 1, 1)
                    phi_c = eb / denom_b_rat + e1 / denom_1_rat
                    phis_c.append(phi_c)
                    # Check Ac matches exact S_pref0
                    assert Ac == int(
                        Fraction(3 ** (s0 + j + 1) * (den**u))
                        * sum(
                            Fraction(num, den) ** (u - bin(mask).count("1"))
                            for mask in range(1 << (p + 1))
                            if all(
                                sum(row[i] for i in range(p + 1) if (mask >> i) & 1) % 3 == 0
                                for row in build_H_rows(seed, u, B_rows + [cand_row])
                            )
                        )
                    )
                if best_score is None or score < best_score:
                    best_score = score
                    best_c = c
            if verify_bruteforce:
                assert sum(phis_c) / 3 == prev_phi, f"Tower mismatch at ({j},{p})"
                assert phis_c[best_c] == min(phis_c)
                assert phis_c[best_c] <= prev_phi <= 2
                prev_phi = phis_c[best_c]
            cur.append(best_c)
        B_rows.append(cur)

    # Check both inequalities of eq. (3.8)
    Wb_final = scaled_S_pref0(seed, u, B_rows, u, num, den) - (3 ** (s0 + sr)) * (num**u)
    W1_final = scaled_S_pref0(seed, u, B_rows, u, 1, 1) - (3 ** (s0 + sr))
    assert Wb_final <= 2 * D0 and W1_final <= 2 * D1
    return B_rows

def derandomize_single(seed: RingSeed, u: int, sr: int, num: int, den: int) -> list[list[int]]:
    """Remark 3.1 single-potential beta_0 derandomization."""
    k = u // seed.d0
    q = u % seed.d0
    s0 = k * seed.n0
    ZA_b = seed.scaled_Z(num, den)
    D0 = (ZA_b**k) * ((num + den) ** q) - (3**s0) * (num**u)
    assert D0 >= 0
    B_rows: list[list[int]] = []
    for j in range(sr):
        cur: list[int] = []
        for p in range(u):
            best_c, best_ac = None, None
            for c in range(3):
                cand_row = cur + [c] + [0] * (u - p - 1)
                Ac = scaled_S_pref0(seed, u, B_rows + [cand_row], p + 1, num, den)
                if best_ac is None or Ac < best_ac:
                    best_ac = Ac
                    best_c = c
            cur.append(best_c)
        B_rows.append(cur)
    Wb_final = scaled_S_pref0(seed, u, B_rows, u, num, den) - (3 ** (s0 + sr)) * (num**u)
    assert Wb_final <= D0
    return B_rows

def stream_decomp(seed: RingSeed, m: int, B_by_u: dict[int, list[list[int]]], use_rref: bool = False):
    """
    Yields (coeff_int, leaf_tuple) summing to 3^{D_max} * a^{otimes m}, where
    each entry of leaf_tuple in {0, 1, 2, 'B'} encodes P(0), P(1), P(2), or b.
    Also returns D_max via helper function below.
    """
    t = m // 3
    rem = m % 3
    if t == 0:
        for rmask in range(1 << rem):
            rem_t = tuple("B" if (rmask >> j) & 1 else 0 for j in range(rem))
            sgn = -1 if (bin(rmask).count("1") & 1) else 1
            yield (sgn, rem_t)
        return
    D_u = {u: u + (u // seed.d0) * seed.n0 + len(B_by_u[u]) for u in range(1, t + 1)}
    D_max = max(D_u.values())

    def rec(active: list[int], depth: int, fixed_tpl: list, rem_t: tuple, rem_b: int):
        u = len(active)
        if u == 0:
            sgn = -1 if ((depth + rem_b) & 1) else 1
            yield (sgn * (3**D_max), tuple(fixed_tpl) + rem_t)
            return
        B_rows = B_by_u[u]
        H_rows = build_H_rows(seed, u, B_rows)
        h_u = len(H_rows)
        scale = ((-1) if ((depth + rem_b) & 1) else 1) * (3 ** (D_max - D_u[u]))
        # Poisson leaves
        for v in iter_f3(h_u):
            vh = [sum(v[r] * H_rows[r][i] for r in range(h_u)) % 3 for i in range(u)]
            for a in iter_f3(u):
                tpl = list(fixed_tpl)
                for i, orig in enumerate(active):
                    tpl[3 * orig] = a[i]
                    tpl[3 * orig + 1] = a[i]
                    tpl[3 * orig + 2] = (a[i] + vh[i]) % 3
                yield (scale, tuple(tpl) + rem_t)
        # Nonempty binary kernel codewords
        if use_rref:
            kers, _ = rref_enum_binary_ker(H_rows, u)
        else:
            kers, _ = macwilliams_backtrack(seed, u, B_rows)
        for cw in kers:
            nxt_active = []
            nxt_tpl = list(fixed_tpl)
            for i, orig in enumerate(active):
                if cw[i] == 1:
                    nxt_tpl[3 * orig] = "B"
                    nxt_tpl[3 * orig + 1] = "B"
                    nxt_tpl[3 * orig + 2] = "B"
                else:
                    nxt_active.append(orig)
            yield from rec(nxt_active, depth + 1, nxt_tpl, rem_t, rem_b)

    for rmask in range(1 << rem):
        rem_t = tuple("B" if (rmask >> j) & 1 else 0 for j in range(rem))
        rem_b = bin(rmask).count("1")
        yield from rec(list(range(t)), 0, [None] * (3 * t), rem_t, rem_b)

def gauss3_exact(c: int, d: int) -> tuple[int, int]:
    c %= 3
    d %= 3
    if c == 0:
        return (3, 0) if d == 0 else (0, 0)
    if c == 1:
        # (1 + 2w) * w^(2 d^2)
        return e_mul((1, 2), e_pow_w(2 * d * d))
    # -(1 + 2w) * w^(d^2)
    return e_mul((-1, -2), e_pow_w(d * d))

def quad_exp_sum_f3(Q_in: list[list[int]], lin_in: list[int], const_in: int) -> tuple[int, int]:
    """Exact sum_{v in F_3^d} w^{v^T Q v + lin.v + const} by congruence diagonalization."""
    d = len(lin_in)
    if d == 0:
        return e_pow_w(const_in)
    Q = [[Q_in[i][j] % 3 for j in range(d)] for i in range(d)]
    lin = [x % 3 for x in lin_in]
    # Check symmetry
    for i in range(d):
        for j in range(d):
            assert Q[i][j] == Q[j][i]
    for i in range(d):
        if Q[i][i] == 0:
            # Find j > i with Q[i][j] != 0
            pj = None
            for j in range(i + 1, d):
                if Q[j][j] != 0:
                    # swap i and j
                    Q[i], Q[j] = Q[j], Q[i]
                    for r in range(d):
                        Q[r][i], Q[r][j] = Q[r][j], Q[r][i]
                    lin[i], lin[j] = lin[j], lin[i]
                    pj = -1
                    break
            if pj is None:
                for j in range(i + 1, d):
                    if Q[i][j] != 0:
                        pj = j
                        break
                if pj is not None:
                    # Replace v_i <- v_i, v_j <- v_j + v_i (so col_i += col_j, row_i += row_j, lin_i += lin_j)
                    for r in range(d):
                        Q[r][i] = (Q[r][i] + Q[r][pj]) % 3
                    for c in range(d):
                        Q[i][c] = (Q[i][c] + Q[pj][c]) % 3
                    lin[i] = (lin[i] + lin[pj]) % 3
                    assert Q[i][i] != 0
        if Q[i][i] == 0:
            continue
        inv_d = Q[i][i]  # 1^-1 = 1, 2^-1 = 2
        for j in range(i + 1, d):
            if Q[i][j] != 0:
                alpha = (Q[i][j] * inv_d) % 3
                # col_j -= alpha * col_i; row_j -= alpha * row_i; lin_j -= alpha * lin_i
                for r in range(d):
                    Q[r][j] = (Q[r][j] - alpha * Q[r][i]) % 3
                for c in range(d):
                    Q[j][c] = (Q[j][c] - alpha * Q[i][c]) % 3
                lin[j] = (lin[j] - alpha * lin[i]) % 3
    prod = e_pow_w(const_in)
    for i in range(d):
        for j in range(i + 1, d):
            assert Q[i][j] == 0
        prod = e_mul(prod, gauss3_exact(Q[i][i], lin[i]))
    return prod

def solve_xcol_streamed(
    n: int,
    Q: list[list[int]],
    lin: list[int],
    eq_M: list[list[int]],
    eq_d: list[int],
    neqs: list[tuple[list[int], int]],
    seed: RingSeed,
    B_by_u: dict[int, list[list[int]]],
    use_rref: bool = False,
) -> tuple[int, int]:
    """Theorem 1(b)(i) exact streaming solver for quadratic-phase #3-XCOL."""
    m = len(neqs)
    t = m // 3
    D_max = 0 if t == 0 else max(u + (u // seed.d0) * seed.n0 + len(B_by_u[u]) for u in range(1, t + 1))

    # Streaming row-by-row RREF into <= n rows + inconsistent flag
    base_rows: list[list[int]] = []
    base_pivs: list[int] = []
    for row, rhs in zip(eq_M, eq_d):
        cur = [x % 3 for x in row] + [rhs % 3]
        for br, pc in zip(base_rows, base_pivs):
            if cur[pc] != 0:
                f = cur[pc]
                for j in range(n + 1):
                    cur[j] = (cur[j] - f * br[j]) % 3
        piv = next((c for c in range(n) if cur[c] != 0), None)
        if piv is None:
            if cur[n] != 0:
                return (0, 0)
            continue
        if cur[piv] == 2:
            cur = [(2 * x) % 3 for x in cur]
        for br in base_rows:
            if br[piv] != 0:
                f = br[piv]
                for j in range(n + 1):
                    br[j] = (br[j] - f * cur[j]) % 3
        base_rows.append(cur)
        base_pivs.append(piv)

    acc = (0, 0)
    for coeff, leaf in stream_decomp(seed, m, B_by_u, use_rref=use_rref):
        rows = [r[:] for r in base_rows]
        pivs = base_pivs[:]
        Qt = [r[:] for r in Q]
        lt = lin[:]
        const = 0
        incons = False
        for j, atom in enumerate(leaf):
            lj, bj = neqs[j]
            if atom == "B":
                cur = [x % 3 for x in lj] + [bj % 3]
                for br, pc in zip(rows, pivs):
                    if cur[pc] != 0:
                        f = cur[pc]
                        for c in range(n + 1):
                            cur[c] = (cur[c] - f * br[c]) % 3
                piv = next((c for c in range(n) if cur[c] != 0), None)
                if piv is None:
                    if cur[n] != 0:
                        incons = True
                        break
                    continue
                if cur[piv] == 2:
                    cur = [(2 * x) % 3 for x in cur]
                for br in rows:
                    if br[piv] != 0:
                        f = br[piv]
                        for c in range(n + 1):
                            br[c] = (br[c] - f * cur[c]) % 3
                rows.append(cur)
                pivs.append(piv)
            else:
                kj = atom
                if kj != 0:
                    c2k = (2 * kj) % 3
                    c2kb = (2 * kj * bj) % 3
                    for a_i in range(n):
                        la = lj[a_i]
                        if la != 0:
                            lt[a_i] = (lt[a_i] + c2kb * la) % 3
                            for b_i in range(n):
                                Qt[a_i][b_i] = (Qt[a_i][b_i] + c2k * la * lj[b_i]) % 3
                    const = (const + kj * (2 * bj * bj + 1)) % 3
        if incons:
            continue
        # Affine parameterization x = G v + x0
        piv_map = {pc: r_idx for r_idx, pc in enumerate(pivs)}
        free_cols = [c for c in range(n) if c not in piv_map]
        d = len(free_cols)
        x0 = [0] * n
        G = [[0] * d for _ in range(n)]
        for pc, r_idx in piv_map.items():
            x0[pc] = rows[r_idx][n]
            for j_f, fc in enumerate(free_cols):
                G[pc][j_f] = (-rows[r_idx][fc]) % 3
        for j_f, fc in enumerate(free_cols):
            G[fc][j_f] = 1
        # Substitute x = G v + x0
        c_new = (
            const
            + sum(x0[a_i] * Qt[a_i][b_i] * x0[b_i] for a_i in range(n) for b_i in range(n))
            + sum(lt[a_i] * x0[a_i] for a_i in range(n))
        ) % 3
        Qx0 = [sum(Qt[a_i][b_i] * x0[b_i] for b_i in range(n)) % 3 for a_i in range(n)]
        l_comb = [(lt[a_i] + 2 * Qx0[a_i]) % 3 for a_i in range(n)]
        l_new = [sum(G[a_i][j_f] * l_comb[a_i] for a_i in range(n)) % 3 for j_f in range(d)]
        Q_new = [[0] * d for _ in range(d)]
        for j1 in range(d):
            for j2 in range(d):
                Q_new[j1][j2] = sum(G[a_i][j1] * Qt[a_i][b_i] * G[b_i][j2] for a_i in range(n) for b_i in range(n)) % 3
        leaf_val = quad_exp_sum_f3(Q_new, l_new, c_new)
        acc = e_add(acc, e_scale(coeff, leaf_val))

    denom = 3**D_max
    assert acc[0] % denom == 0 and acc[1] % denom == 0, f"Divisibility failed: {acc} mod {denom}"
    return (acc[0] // denom, acc[1] // denom)

def solve_xcol_brute(n: int, Q, lin, eq_M, eq_d, neqs) -> tuple[int, int]:
    acc = (0, 0)
    for x in iter_f3(n):
        if any(sum(row[i] * x[i] for i in range(n)) % 3 != rhs % 3 for row, rhs in zip(eq_M, eq_d)):
            continue
        if any(sum(lj[i] * x[i] for i in range(n)) % 3 == bj % 3 for lj, bj in neqs):
            continue
        ph = (sum(x[i] * Q[i][j] * x[j] for i in range(n) for j in range(n)) + sum(lin[i] * x[i] for i in range(n))) % 3
        acc = e_add(acc, e_pow_w(ph))
    return acc

class StabStateRCEF:
    """Lemma A.2 backward Clifford stabilizer form with column-reduced (systematic) G and rank-2 Q update."""
    def __init__(self, n_eff: int, y: list[int]):
        self.n_eff = n_eff
        self.k = 0
        self.a = 0
        self.b = 0
        self.g_F = 0
        self.Q: list[list[int]] = []
        self.ell: list[int] = []
        self.G: list[list[int]] = [[] for _ in range(n_eff)]  # n_eff x k
        self.pivs: list[int] = []  # length k, distinct rows with G[pivs[c]][c'] = delta_{c,c'}
        self.x0: list[int] = [v % 3 for v in y]
        self.branch_hits: dict[str, int] = {}

    def _hit(self, tag: str) -> None:
        self.branch_hits[tag] = self.branch_hits.get(tag, 0) + 1

    def check_invariants(self) -> None:
        assert 0 <= self.k <= self.n_eff
        assert len(self.pivs) == self.k and len(set(self.pivs)) == self.k
        for c, pr in enumerate(self.pivs):
            for cp in range(self.k):
                want = 1 if c == cp else 0
                assert self.G[pr][cp] == want, f"RCEF broken at row {pr}, col {cp}: {self.G[pr]}"
        for i in range(self.k):
            for j in range(self.k):
                assert self.Q[i][j] == self.Q[j][i] and self.Q[i][j] in (0, 1, 2)
        assert (self.k + self.a) % 2 == self.g_F % 2
        assert self.k + (self.a % 2) <= self.g_F

    def _restore_pivot_col(self, j: int, new_pivot_row: int) -> None:
        """
        Precondition: G[pivs[i]][j] == 0 for all i != j, and gamma = G[new_pivot_row][j] in {1, 2}.
        Performs invertible right-multiplication v = C v' in O(n_eff^2) time (rank-2 symmetric update to Q)
        so that G[new_pivot_row][:] = e_j^T while leaving all other pivot rows unchanged.
        """
        k = self.k
        gamma = self.G[new_pivot_row][j]
        assert gamma in (1, 2)
        if gamma == 2:
            for r in range(self.n_eff):
                self.G[r][j] = (2 * self.G[r][j]) % 3
            for i in range(k):
                self.Q[i][j] = (2 * self.Q[i][j]) % 3
            for i in range(k):
                self.Q[j][i] = (2 * self.Q[j][i]) % 3
            self.ell[j] = (2 * self.ell[j]) % 3
        w = [self.G[new_pivot_row][c] if c != j else 0 for c in range(k)]
        if any(w):
            # G <- G - col_j * w^T
            col_j = [self.G[r][j] for r in range(self.n_eff)]
            for r in range(self.n_eff):
                cj = col_j[r]
                if cj != 0:
                    gr = self.G[r]
                    for c in range(k):
                        if w[c] != 0:
                            gr[c] = (gr[c] - cj * w[c]) % 3
            # C = I - e_j w^T => C^T Q C = Q - w u^T - u w^T + q_jj w w^T (rank-2 symmetric update!)
            u = [self.Q[r][j] for r in range(k)]
            qjj = self.Q[j][j]
            v_vec = [(u[r] + qjj * w[r]) % 3 for r in range(k)]
            for r in range(k):
                wr, vr = w[r], v_vec[r]
                if wr != 0 or vr != 0:
                    qr = self.Q[r]
                    for c in range(k):
                        qr[c] = (qr[c] - wr * v_vec[c] - vr * w[c]) % 3
            # ell <- C^T ell = ell - ell_j * w
            lj = self.ell[j]
            if lj != 0:
                for c in range(k):
                    self.ell[c] = (self.ell[c] - lj * w[c]) % 3
        self.pivs[j] = new_pivot_row

    def apply_dag(self, gate: str, *wires: int) -> None:
        k = self.k
        if gate == "X":
            q = wires[0]
            self.x0[q] = (self.x0[q] - 1) % 3
            self._hit("X")
        elif gate == "Z":
            q = wires[0]
            rq = self.G[q]
            for c in range(k):
                self.ell[c] = (self.ell[c] + 2 * rq[c]) % 3
            self.b = (self.b + 2 * self.x0[q]) % 3
            self._hit("Z")
        elif gate == "P":
            q = wires[0]
            rq = self.G[q]
            al = self.x0[q]
            for i in range(k):
                for j in range(k):
                    self.Q[i][j] = (self.Q[i][j] + rq[i] * rq[j]) % 3
                self.ell[i] = (self.ell[i] + 2 * (al + 1) * rq[i]) % 3
            self.b = (self.b + al * al + 2 * al) % 3
            self._hit("P")
        elif gate == "S":
            q = wires[0]
            rq = self.G[q]
            al = self.x0[q]
            for i in range(k):
                for j in range(k):
                    self.Q[i][j] = (self.Q[i][j] + rq[i] * rq[j]) % 3
                self.ell[i] = (self.ell[i] + 2 * al * rq[i]) % 3
            self.b = (self.b + al * al + 2) % 3
            self._hit("S")
        elif gate == "CX":
            qc, qt = wires
            assert qc != qt
            for c in range(k):
                self.G[qt][c] = (self.G[qt][c] - self.G[qc][c]) % 3
            self.x0[qt] = (self.x0[qt] - self.x0[qc]) % 3
            if qt not in self.pivs:
                self._hit("CX_nonpiv")
            else:
                j = self.pivs.index(qt)
                if self.G[qt][j] != 0:
                    self._hit("CX_piv_nonzero")
                    self._restore_pivot_col(j, qt)
                else:
                    # G[qc][j] is automatically 1, and qc is not in pivs
                    assert self.G[qc][j] == 1 and qc not in self.pivs
                    self._hit("CX_piv_zero")
                    self._restore_pivot_col(j, qc)
        elif gate == "F":
            q = wires[0]
            self.g_F += 1
            al = self.x0[q]
            rq = self.G[q][:]
            c0 = self.pivs.index(q) if q in self.pivs else None
            in_colspan = c0 is not None and all(self.G[r][c0] == (1 if r == q else 0) for r in range(self.n_eff))
            if not in_colspan:
                # Case 2a
                for r in range(self.n_eff):
                    self.G[r][:] = [0] * k if r == q else self.G[r]
                    self.G[r].append(1 if r == q else 0)
                self.x0[q] = 0
                for i in range(k):
                    self.Q[i].append(rq[i])
                self.Q.append(rq + [0])
                self.ell.append((2 * al) % 3)
                self.pivs.append(q)
                self.k = k + 1
                if c0 is not None:
                    p_new = next(r for r in range(self.n_eff) if r != q and self.G[r][c0] != 0)
                    assert p_new not in self.pivs
                    self._hit("F_2a_repivot")
                    self._restore_pivot_col(c0, p_new)
                else:
                    self._hit("F_2a_nopivot")
            else:
                # Case 2b: swap col c0 with col 0
                if c0 != 0:
                    for r in range(self.n_eff):
                        self.G[r][0], self.G[r][c0] = self.G[r][c0], self.G[r][0]
                    self.Q[0], self.Q[c0] = self.Q[c0], self.Q[0]
                    for r in range(k):
                        self.Q[r][0], self.Q[r][c0] = self.Q[r][c0], self.Q[r][0]
                    self.ell[0], self.ell[c0] = self.ell[c0], self.ell[0]
                    self.pivs[0], self.pivs[c0] = self.pivs[c0], self.pivs[0]
                c_val = self.Q[0][0]
                h_vec = [self.Q[i][0] for i in range(1, k)]
                d0 = self.ell[0]
                if c_val == 0:
                    self._hit("F_2b_c0")
                    for r in range(self.n_eff):
                        if r == q:
                            self.G[r] = [(2 * hv) % 3 for hv in h_vec]
                        else:
                            self.G[r] = self.G[r][1:]
                    self.x0[q] = d0
                    self.Q = [row[1:] for row in self.Q[1:]]
                    self.ell = [(self.ell[i + 1] + al * h_vec[i]) % 3 for i in range(k - 1)]
                    self.b = (self.b + 2 * al * d0) % 3
                    self.pivs = self.pivs[1:]
                    self.k = k - 1
                else:
                    self._hit(f"F_2b_c{c_val}")
                    sig = 1 if c_val == 1 else 3
                    sc = 2 if c_val == 1 else 1  # -c^{-1} mod 3
                    y_vec = [2] + [(2 * hv) % 3 for hv in h_vec]  # (-1, 2h) mod 3
                    Q_new = [[0] * k for _ in range(k)]
                    for i in range(1, k):
                        for j in range(1, k):
                            Q_new[i][j] = self.Q[i][j]
                    for i in range(k):
                        for j in range(k):
                            Q_new[i][j] = (Q_new[i][j] + sc * y_vec[i] * y_vec[j]) % 3
                    ell_new = [(2 * al) % 3] + self.ell[1:]
                    for i in range(k):
                        ell_new[i] = (ell_new[i] + 2 * sc * d0 * y_vec[i]) % 3
                    self.Q = Q_new
                    self.ell = ell_new
                    self.b = (self.b + sc * d0 * d0) % 3
                    self.x0[q] = 0
                    self.a = (self.a + sig) % 4
        else:
            raise ValueError(gate)
        self.check_invariants()

    def to_dense(self) -> np.ndarray:
        dim = 3**self.n_eff
        vec = np.zeros(dim, dtype=complex)
        pref = (3.0 ** (-self.k / 2.0)) * (1j**self.a) * (W_C**self.b)
        for v in iter_f3(self.k):
            ph = (
                sum(v[i] * self.Q[i][j] * v[j] for i in range(self.k) for j in range(self.k))
                + sum(self.ell[i] * v[i] for i in range(self.k))
            ) % 3
            idx = 0
            for q in range(self.n_eff):
                xq = (sum(self.G[q][c] * v[c] for c in range(self.k)) + self.x0[q]) % 3
                idx = idx * 3 + xq
            vec[idx] += pref * (W_C**ph)
        return vec

def apply_dense_gate(state: np.ndarray, n: int, gate: str, wires: tuple[int, ...], dag: bool = False) -> np.ndarray:
    X3 = np.array([[0, 0, 1], [1, 0, 0], [0, 1, 0]], dtype=complex)
    Z3 = np.diag([1.0, W_C, W_C**2])
    F3 = np.array([[W_C ** ((j * k) % 3) for k in range(3)] for j in range(3)], dtype=complex) / math.sqrt(3)
    P3 = np.diag([1.0, 1.0, W_C])
    S3 = np.diag([W_C, 1.0, 1.0])
    shp = (3,) * n
    st = state.reshape(shp)
    if gate in ("X", "Z", "F", "P", "S"):
        U = {"X": X3, "Z": Z3, "F": F3, "P": P3, "S": S3}[gate]
        if dag:
            U = U.conj().T
        q = wires[0]
        st = np.tensordot(U, st, axes=([1], [q]))
        st = np.moveaxis(st, 0, q)
        return st.reshape(-1)
    assert gate == "CX"
    qc, qt = wires
    U2 = np.zeros((3, 3, 3, 3), dtype=complex)
    for j in range(3):
        for k in range(3):
            kp = (k - j) % 3 if dag else (k + j) % 3
            U2[j, kp, j, k] = 1.0
    st = np.tensordot(U2, st, axes=([2, 3], [qc, qt]))
    st = np.moveaxis(st, [0, 1], [qc, qt])
    return st.reshape(-1)

def test_theorem_1b() -> None:
    print("[2/4] Running Theorem 1(b) end-to-end executable fuzzing...")
    rng = random.Random(20261209)

    # 2a. Tiny valid ring-structured seeds (allowing duplicate columns) satisfying (I2) at beta_0 < beta_mf
    b_mf = (3 + mp.sqrt(21)) / 2
    # s=1, r=1, d0=9: all-1 row [1]*9 at beta_0 = 189/50 = 3.78
    seed_r1 = RingSeed(1, 1, [[([1], []) for _ in range(9)]])
    num1, den1 = 189, 50
    assert 3 < Fraction(num1, den1) < float(b_mf)
    z_r1 = seed_r1.scaled_Z(num1, den1)
    assert (3**seed_r1.d0) * (den1**seed_r1.d0) * z_r1 < num1 ** (2 * seed_r1.d0)
    assert (3 ** (seed_r1.n0 + seed_r1.d0)) * (den1**seed_r1.d0) < num1**seed_r1.d0
    assert seed_r1.d0 >= 4 * seed_r1.n0 + 1
    assert seed_r1.scaled_Z(1, 1) >= 2 * (3**seed_r1.n0)  # Chevalley-Warning vacuity

    # s=1, r=2, d0=18: 9 copies of [1,0] in E_0 and 9 copies of [1,0] in E_1 (= I_2 otimes [1^9])
    seed_r2 = RingSeed(1, 2, [[([1], [0]) for _ in range(9)], [([1], [0]) for _ in range(9)]])
    z_r2 = seed_r2.scaled_Z(num1, den1)
    assert z_r2 == z_r1**2
    assert (3**seed_r2.d0) * (den1**seed_r2.d0) * z_r2 < num1 ** (2 * seed_r2.d0)

    # Check Lemma 3.1 sawtooth schedule and D_sched monotonicity for seed_r1
    b0_f = Fraction(num1, den1)
    M0 = (3 * (b0_f + 1) / (b0_f * b0_f)) ** (seed_r1.d0 - 1)
    C_ex = math.ceil(12 * M0)
    C_det = math.ceil(24 * M0)
    for C, alpha in ((C_ex, 1), (C_det, 2)):
        prev_D, prev_sr = None, None
        for u in range(1, 50):
            s0 = (u // seed_r1.d0) * seed_r1.n0
            lhs_base = 2 * ((3 * den1) ** u) * (3**s0)
            rhs = C * (num1**u)
            sr = 0
            while lhs_base * (3 ** (sr + 1)) <= rhs:
                sr += 1
            assert lhs_base * (3**sr) <= rhs < lhs_base * (3 ** (sr + 1))
            assert sr >= alpha
            D_val = u + s0 + sr
            if prev_D is not None:
                assert D_val - prev_D in (1, 2)
                if u % seed_r1.d0 == 0:
                    assert sr - prev_sr in (-seed_r1.n0, -(seed_r1.n0 - 1))
            prev_D, prev_sr = D_val, sr

    # 2b. Inhomogeneous cyclic-ring transfer matrix vs brute force across r=1,2,3,4 and s=1,2
    for s, r in ((1, 1), (1, 2), (1, 3), (1, 4), (2, 1), (2, 2), (2, 3)):
        for _ in range(5):
            groups = []
            for _l in range(r):
                deg = rng.randint(1, 3)
                grp = []
                for _e in range(deg):
                    vc = [rng.randint(0, 2) for _ in range(s)]
                    vn = [0] * s if r == 1 else [rng.randint(0, 2) for _ in range(s)]
                    grp.append((vc, vn))
                groups.append(grp)
            rs = RingSeed(s, r, groups)
            f_cols = [[(rng.randint(-3, 3), rng.randint(-3, 3)) for _ in range(3)] for _ in range(rs.d0)]
            assert rs.ring_trace(f_cols) == rs.brute_trace(f_cols), f"Trace mismatch for s={s}, r={r}"

    # 2c. Dual-potential & single-potential derandomization + MacWilliams backtracker + RREF
    # Use a compact ring seed (s=1, r=2, d0=5, n0=2; satisfies Chevalley-Warning d0 >= 2*n0+1!)
    toy_seed = RingSeed(
        1,
        2,
        [
            [([1], [0]), ([1], [1]), ([2], [1])],
            [([1], [2]), ([0], [1])],
        ],
    )
    assert toy_seed.scaled_Z(1, 1) >= 2 * (3**toy_seed.n0)
    # Verify step-by-step brute-force tower property for u=1..7 (spans k=0, k=1 q=0, k=1 q>0)
    for u in (1, 2, 3, 4, 5, 6, 7):
        sr = 2 if u <= 5 else 1
        B_dual = derandomize_dual(toy_seed, u, sr, 154, 41, verify_bruteforce=True)
        B_sing = derandomize_single(toy_seed, u, sr, 154, 41)
        for B in (B_dual, B_sing):
            H = build_H_rows(toy_seed, u, B)
            mw_ker, calls = macwilliams_backtrack(toy_seed, u, B)
            rref_ker, ker_sz = rref_enum_binary_ker(H, u)
            assert mw_ker == rref_ker
            assert calls <= 2 * u * len(mw_ker) + 1
            assert ker_sz <= 3**u

    # Also test dual derandomization on the actual (I2)-valid seed_r1 across u=1,5,9,10 (k=0, k=1 q=0, k=1 q=1)
    for u, sr in ((1, 2), (5, 2), (9, 2), (10, 2)):
        B_dual = derandomize_dual(seed_r1, u, sr, num1, den1, verify_bruteforce=(u <= 9))
        H = build_H_rows(seed_r1, u, B_dual)
        mw_ker, calls = macwilliams_backtrack(seed_r1, u, B_dual)
        rref_ker, _ = rref_enum_binary_ker(H, u)
        assert mw_ker == rref_ker
        assert calls <= 2 * u * len(mw_ker) + 1

    # Rank-deficient & zero-column stress test for MacWilliams backtracker vs RREF
    rd_seed = RingSeed(1, 3, [[([1], [1]), ([0], [0])], [([1], [1])], [([2], [2]), ([1], [0])]])
    for _ in range(15):
        u = rng.randint(1, 6)
        sr = rng.randint(0, 3)
        B = [[rng.randint(0, 2) for _ in range(u)] for _ in range(sr)]
        if sr >= 2:
            B[1] = [(2 * x) % 3 for x in B[0]]  # force rank deficiency
        H = build_H_rows(rd_seed, u, B)
        mw_ker, calls = macwilliams_backtrack(rd_seed, u, B)
        rref_ker, _ = rref_enum_binary_ker(H, u)
        assert mw_ker == rref_ker
        assert calls <= 2 * u * len(mw_ker) + 1

    # 2d. Exact DFS streaming decomposition of a^{otimes m} in Z[w]^{3^m} (std & stab frames)
    tiny_blk = RingSeed(1, 1, [[([1], []), ([2], [])]])  # d0=2, n0=1 so t=2 crosses k=1!
    for label, B_map, use_rref in [
        ("dual_mw", {u: derandomize_dual(tiny_blk, u, 1 if u == 1 else 1, 154, 41) for u in (1, 2)}, False),
        ("single_rref", {u: derandomize_single(tiny_blk, u, 2 if u == 1 else 1, 154, 41) for u in (1, 2)}, True),
        ("rank_def", {1: [[0]], 2: [[1, 2], [2, 1]]}, False),
    ]:
        # Wait: ensure D(u) = u + s0(u) + sr(u) is strictly increasing for non-rank-def too
        for m in range(0, 7):
            t = m // 3
            D_max = 0 if t == 0 else max(u + (u // tiny_blk.d0) * tiny_blk.n0 + len(B_map[u]) for u in range(1, t + 1))
            for frame_name, a_vec, b_vec in [
                ("std", [(0, 0), (1, 0), (1, 0)], [(1, 0), (0, 0), (0, 0)]),
                ("stab", [(1, 0), (1, 0), (-2, 0)], [(-1, 0), (-1, 0), (-1, 0)]),
            ]:
                P_vecs = [[e_add(a_vec[z], e_mul(e_pow_w(c), b_vec[z])) for z in range(3)] for c in range(3)]
                acc = [(0, 0)] * (3**m)
                n_leaves = 0
                for coeff, leaf in stream_decomp(tiny_blk, m, B_map, use_rref=use_rref):
                    n_leaves += 1
                    vecs = [b_vec if x == "B" else P_vecs[x] for x in leaf]
                    if m == 0:
                        acc[0] = e_add(acc[0], (coeff, 0))
                    else:
                        for idx in range(3**m):
                            tmp = idx
                            digs = [0] * m
                            for pos in range(m - 1, -1, -1):
                                digs[pos] = tmp % 3
                                tmp //= 3
                            val = (coeff, 0)
                            for pos in range(m):
                                val = e_mul(val, vecs[pos][digs[pos]])
                            acc[idx] = e_add(acc[idx], val)
                scale = 3**D_max
                for idx in range(3**m):
                    tmp = idx
                    target = (scale, 0)
                    for _ in range(m):
                        target = e_mul(target, a_vec[tmp % 3])
                        tmp //= 3
                    assert acc[idx] == target, f"Decomp mismatch ({label}, {frame_name}, m={m}, idx={idx})"

    # 2e. Exact quadratic-phase #3-XCOL vs brute force (edge cases + 80 random instances)
    B_xcol = {1: derandomize_dual(tiny_blk, 1, 1, 154, 41), 2: derandomize_dual(tiny_blk, 2, 1, 154, 41)}
    edge_cases = [
        (0, [], [], [], [], []),
        (0, [], [], [[]], [0], []),
        (0, [], [], [[]], [1], []),
        (0, [], [], [], [], [([], 0), ([], 1)]),
        (0, [], [], [], [], [([], 1), ([], 2)]),
        (3, [[0, 1, 0], [1, 0, 2], [0, 2, 0]], [0, 0, 0], [], [], []),  # zero-diagonal Q, m=0
        (3, [[0, 2, 1], [2, 0, 0], [1, 0, 0]], [1, 2, 0], [[1, 1, 1], [1, 1, 1]], [1, 2], [([1, 0, 0], 0)]),  # inconsistent
        (2, [[1, 1], [1, 2]], [0, 1], [[0, 0]], [0], [([0, 0], 1), ([1, 2], 0), ([1, 2], 0), ([2, 1], 2)]),  # l_j=0 & dup
    ]
    for ec in edge_cases:
        got_mw = solve_xcol_streamed(*ec, tiny_blk, B_xcol, use_rref=False)
        got_rr = solve_xcol_streamed(*ec, tiny_blk, B_xcol, use_rref=True)
        exp = solve_xcol_brute(*ec)
        assert got_mw == exp and got_rr == exp, f"Edge case failed: {ec} -> {got_mw}, {got_rr}, {exp}"

    for trial in range(80):
        n = rng.randint(0, 5)
        m = rng.randint(0, 6)
        q_eq = rng.randint(0, n + 2)
        Q = [[0] * n for _ in range(n)]
        for i in range(n):
            Q[i][i] = 0 if trial % 4 == 0 else rng.randint(0, 2)
            for j in range(i + 1, n):
                v = rng.randint(0, 2)
                Q[i][j] = Q[j][i] = v
        lin = [rng.randint(0, 2) for _ in range(n)]
        eq_M = [[rng.randint(0, 2) for _ in range(n)] for _ in range(q_eq)]
        eq_d = [rng.randint(0, 2) for _ in range(q_eq)]
        neqs = [([rng.randint(0, 2) for _ in range(n)], rng.randint(0, 2)) for _ in range(m)]
        use_rr = (trial % 2 == 1)
        got = solve_xcol_streamed(n, Q, lin, eq_M, eq_d, neqs, tiny_blk, B_xcol, use_rref=use_rr)
        exp = solve_xcol_brute(n, Q, lin, eq_M, eq_d, neqs)
        assert got == exp, f"XCOL mismatch at trial {trial}: {got} != {exp}"

    # 2f. Lemma A.2 backward Clifford evolution (RCEF + rank-2 Q update) vs dense statevector
    all_hits: dict[str, int] = {}
    for trial in range(250):
        n_eff = rng.randint(1, 4)
        G_len = 0 if trial < 10 else rng.randint(1, 28)
        y = [rng.randint(0, 2) for _ in range(n_eff)]
        st = StabStateRCEF(n_eff, y)
        dense = np.zeros(3**n_eff, dtype=complex)
        idx0 = 0
        for v in y:
            idx0 = idx0 * 3 + v
        dense[idx0] = 1.0
        st.check_invariants()
        for _ in range(G_len):
            g = rng.choice(["X", "Z", "P", "S", "F", "CX"] if n_eff >= 2 else ["X", "Z", "P", "S", "F"])
            if g == "CX":
                qc, qt = rng.sample(range(n_eff), 2)
                st.apply_dag(g, qc, qt)
                dense = apply_dense_gate(dense, n_eff, g, (qc, qt), dag=True)
            else:
                q = rng.randrange(n_eff)
                st.apply_dag(g, q)
                dense = apply_dense_gate(dense, n_eff, g, (q,), dag=True)
            assert np.allclose(st.to_dense(), dense, atol=1e-11), f"Clifford mismatch trial {trial}"
        for k_tag, cnt in st.branch_hits.items():
            all_hits[k_tag] = all_hits.get(k_tag, 0) + cnt
    # Targeted CX_piv_zero stress test (forces G[qc][j] == 1 where qt = pivs[j], with nontrivial Q)
    for trial in range(50):
        n_eff = rng.randint(2, 4)
        y = [rng.randint(0, 2) for _ in range(n_eff)]
        st = StabStateRCEF(n_eff, y)
        dense = np.zeros(3**n_eff, dtype=complex)
        idx0 = 0
        for v in y:
            idx0 = idx0 * 3 + v
        dense[idx0] = 1.0
        for g, ws in [("F", (0,)), ("P", (0,)), ("CX", (0, 1)), ("F", (0,)), ("S", (1,)), ("CX", (1, 0)), ("CX", (1, 0))]:
            st.apply_dag(g, *ws)
            dense = apply_dense_gate(dense, n_eff, g, ws, dag=True)
            assert np.allclose(st.to_dense(), dense, atol=1e-11)
        # Direct construction: F(0), CX(0,1) (row1 = -1 = 2), CX(0,1) (row1 = 1), random phases, then CX(1,0) hits piv_zero!
        st2 = StabStateRCEF(n_eff, y)
        d2 = np.zeros(3**n_eff, dtype=complex)
        d2[idx0] = 1.0
        seq = [("F", (0,)), ("CX", (0, 1)), ("CX", (0, 1))]
        if n_eff >= 3:
            seq += [("F", (2,)), ("CX", (2, 1)), ("CX", (0, 2)), ("P", (0,)), ("S", (1,)), ("P", (2,)), ("Z", (0,))]
        seq += [("CX", (1, 0))]
        for g, ws in seq:
            st2.apply_dag(g, *ws)
            d2 = apply_dense_gate(d2, n_eff, g, ws, dag=True)
            assert np.allclose(st2.to_dense(), d2, atol=1e-11)
        for k_tag, cnt in st.branch_hits.items():
            all_hits[k_tag] = all_hits.get(k_tag, 0) + cnt
        for k_tag, cnt in st2.branch_hits.items():
            all_hits[k_tag] = all_hits.get(k_tag, 0) + cnt
    for req_branch in ("X", "Z", "P", "S", "CX_nonpiv", "CX_piv_nonzero", "CX_piv_zero", "F_2a_nopivot", "F_2a_repivot", "F_2b_c0", "F_2b_c1", "F_2b_c2"):
        assert all_hits.get(req_branch, 0) > 0, f"Branch {req_branch} not hit!"

    # 2g. Deferred-measurement qutrit Clifford + |N_std> AND |N_stab> amplitudes (incl. m > n and p_0 > 0)
    ket_N_std = np.array([0.0, 1.0, 1.0], dtype=complex) / math.sqrt(2.0)
    ket_N_stab = np.array([1.0, 1.0, -2.0], dtype=complex) / math.sqrt(6.0)
    ket_0 = np.array([1.0, 0.0, 0.0], dtype=complex)

    def eval_amp_thm1b(n_eff: int, magic_wires: set[int], gates: list[tuple], y: list[int], stab_mode: bool) -> complex:
        full_gates = []
        sign_stab = 1
        if stab_mode:
            # |N_stab> = - X_3^2 F_3 |N_std>
            for mw in sorted(magic_wires):
                full_gates.append(("F", (mw,)))
                full_gates.append(("X", (mw,)))
                full_gates.append(("X", (mw,)))
                sign_stab *= -1
        full_gates.extend(gates)
        st = StabStateRCEF(n_eff, y)
        g_F = 0
        for g, ws in reversed(full_gates):
            if g == "F":
                g_F += 1
            st.apply_dag(g, *ws)
        assert st.g_F == g_F
        k = st.k
        Q_neg = [(-x) % 3 for r in st.Q for x in r]
        Q_neg_m = [Q_neg[i * k : (i + 1) * k] for i in range(k)]
        l_neg = [(-x) % 3 for x in st.ell]
        eq_M, eq_d, neqs = [], [], []
        for q in range(n_eff):
            if q in magic_wires:
                # (G v + x0)_q != 0 <=> G[q] . v != -x0[q]
                neqs.append((st.G[q][:], (-st.x0[q]) % 3))
            else:
                eq_M.append(st.G[q][:])
                eq_d.append((-st.x0[q]) % 3)
        S0 = solve_xcol_streamed(k, Q_neg_m, l_neg, eq_M, eq_d, neqs, tiny_blk, B_xcol)
        e_exp = (g_F - k - (st.a % 2)) // 2
        assert e_exp >= 0 and 2 * e_exp == g_F - k - (st.a % 2)
        sgn = sign_stab * ((-1) ** ((st.a // 2) + (st.a % 2)))
        fac = (1, 2) if (st.a % 2) == 1 else (1, 0)
        alpha = e_scale(sgn * (3**e_exp), e_mul(fac, e_mul(e_pow_w(-st.b), S0)))
        m_cnt = len(magic_wires)
        g_F_orig = sum(1 for g, _ in gates if g == "F")
        if stab_mode:
            assert g_F == g_F_orig + m_cnt
            return (6.0 ** (-m_cnt / 2.0)) * (3.0 ** (-g_F_orig / 2.0)) * e_to_complex(alpha)
        return (2.0 ** (-m_cnt / 2.0)) * (3.0 ** (-g_F_orig / 2.0)) * e_to_complex(alpha)

    for trial in range(60):
        stab_mode = (trial % 2 == 1)
        ket_N = ket_N_stab if stab_mode else ket_N_std
        n = rng.randint(1, 3)
        m0 = rng.randint(0, n)
        n_resets = rng.randint(0, 3)  # mix of |N> re-injections and |0>-resets (allows m > n!)
        n_eff = n + n_resets
        active_id = list(range(n))
        init_magic = set(rng.sample(range(n), m0))
        magic_wires = set(init_magic)
        next_id = n
        # Sequential physical state simulation alongside deferred-measurement compilation
        phys = np.array([1.0 + 0j])
        for q in range(n):
            phys = np.kron(phys, ket_N if q in init_magic else ket_0)
        def_gates: list[tuple] = []
        y_map: dict[int, int] = {}
        n_steps = rng.randint(0, 14)
        reset_steps = sorted(rng.sample(range(n_steps + 1), k=n_resets)) if n_resets <= n_steps else [0] * n_resets
        r_ptr = 0
        for step in range(n_steps + 1):
            while r_ptr < len(reset_steps) and reset_steps[r_ptr] == step:
                pq = rng.randrange(n)
                outcome = rng.randint(0, 2)
                reinject_magic = rng.choice([True, False])
                # Project physical wire pq onto |outcome> and replace with fresh ket_N or ket_0
                st_r = phys.reshape((3,) * n)
                sl = [slice(None)] * n
                sl[pq] = outcome
                sub = st_r[tuple(sl)]
                fresh = ket_N if reinject_magic else ket_0
                st_new = np.zeros((3,) * n, dtype=complex)
                for z in range(3):
                    sl[pq] = z
                    st_new[tuple(sl)] = sub * fresh[z]
                phys = st_new.reshape(-1)
                # Deferred measurement recording
                y_map[active_id[pq]] = outcome
                active_id[pq] = next_id
                if reinject_magic:
                    magic_wires.add(next_id)
                next_id += 1
                r_ptr += 1
            if step == n_steps:
                break
            g = rng.choice(["X", "Z", "P", "S", "F", "CX"] if n >= 2 else ["X", "Z", "P", "S", "F"])
            if g == "CX":
                qc, qt = rng.sample(range(n), 2)
                phys = apply_dense_gate(phys, n, g, (qc, qt), dag=False)
                def_gates.append((g, (active_id[qc], active_id[qt])))
            else:
                pq = rng.randrange(n)
                phys = apply_dense_gate(phys, n, g, (pq,), dag=False)
                def_gates.append((g, (active_id[pq],)))
        final_y = [rng.randint(0, 2) for _ in range(n)]
        idx_f = 0
        for pq, ov in enumerate(final_y):
            y_map[active_id[pq]] = ov
            idx_f = idx_f * 3 + ov
        amp_seq = phys[idx_f]
        y_def = [y_map[i] for i in range(n_eff)]
        amp_got = eval_amp_thm1b(n_eff, magic_wires, def_gates, y_def, stab_mode=stab_mode)
        assert abs(amp_got - amp_seq) < 1e-11, f"Amp mismatch trial {trial}: {amp_got} vs {amp_seq}"

    print(f"  PASSED: all Thm 1(b) tests! Lemma A.2 branch counts: {dict(sorted(all_hits.items()))}")

# =========================================================================
# Part 3: Full clean-room exact-integer Prop. 3(c)(ii) finite sieve
# =========================================================================
def LB_exact_row_s0(t_max: int) -> dict:
    """Exhausts ALL (t, h) with 1 <= t <= t_max and 0 <= h <= t in exact Python integers."""
    t0 = time.perf_counter()
    row = [1]  # row[w] = comb(t, w) * 3^(t - w)
    pow89 = 1
    pow334 = 1
    pow10552 = 1
    pairs = 0
    exc_r3: list[tuple[int, int]] = []
    exc_r1: list[tuple[int, int]] = []
    ties_r3: list[tuple[int, int]] = []
    ties_r1: list[tuple[int, int]] = []
    best = None  # (LB, t, h)
    for t in range(1, t_max + 1):
        new_row = [row[0] * 3]
        for w in range(1, t):
            new_row.append(row[w] * 3 + row[w - 1])
        new_row.append(1)
        row = new_row
        pow89 *= 89
        pow334 *= 334
        pow10552 *= 10552
        suff = [0] * (t + 2)
        for w in range(t, -1, -1):
            suff[w] = suff[w + 1] + row[w]
        p3 = 3**t
        p89_bl = pow89.bit_length()
        p334_bl = pow334.bit_length()
        p10552_bl = pow10552.bit_length()
        for h in range(t + 1):
            pairs += 1
            tail = suff[2 * h + 1] if 2 * h + 1 <= t else 0
            lb = p3 + tail
            lb_bl = lb.bit_length()
            # Compare lb vs (334/89)^t <=> lb * 89^t <= 334^t (exact bit_length guard: lb*89^t >= 2^(lb_bl-1 + p89_bl-1))
            if (lb_bl - 1) + (p89_bl - 1) < p334_bl:
                lhs3 = lb * pow89
                if lhs3 <= pow334:
                    exc_r3.append((t, h))
                    if lhs3 == pow334:
                        ties_r3.append((t, h))
            # Compare lb vs 10552^(t/7) <=> lb^7 <= 10552^t
            if 7 * (lb_bl - 1) < p10552_bl:
                lhs1 = lb**7
                if lhs1 <= pow10552:
                    exc_r1.append((t, h))
                    if lhs1 == pow10552:
                        ties_r1.append((t, h))
                    if best is None or (lb ** best[1]) < (best[0] ** t):
                        best = (lb, t, h)
                    elif (lb ** best[1]) == (best[0] ** t) and (t, h) != (best[1], best[2]):
                        raise AssertionError(f"Tie for pure global min: {(t, h)} vs {best}")
            p3 *= 3
    dt = time.perf_counter() - t0
    return {
        "t_max": t_max,
        "pairs": pairs,
        "exc_r3": exc_r3,
        "exc_r1": exc_r1,
        "ties_r3": ties_r3,
        "ties_r1": ties_r1,
        "best": best,
        "sec": dt,
    }

def run_mixed_exact(bin_path: pathlib.Path, T_max: int, S_max: int, N: int, D: int, P: int) -> dict:
    t0 = time.perf_counter()
    proc = subprocess.run(
        [str(bin_path), str(T_max), str(S_max), str(N), str(D), str(P)],
        check=True,
        capture_output=True,
        text=True,
    )
    suspects: list[tuple[int, int]] = []
    summary = ""
    for line in proc.stdout.splitlines():
        if line.startswith("S "):
            _, ts, ss = line.split()
            suspects.append((int(ts), int(ss)))
        elif line.startswith("CHK_T "):
            _, ts, ws, ms, es = line.split()
            t_v, w_v, m_v, e_v = int(ts), int(ws), int(ms), int(es)
            exact = math.comb(t_v, w_v) * (3 ** (t_v - w_v))
            if e_v >= 0:
                assert (m_v << e_v) <= exact
            else:
                assert m_v <= (exact << (-e_v))
        elif line.startswith("CHK_S "):
            _, ss, ws, ms, es = line.split()
            s_v, w_v, m_v, e_v = int(ss), int(ws), int(ms), int(es)
            exact = math.comb(s_v, w_v)
            if e_v >= 0:
                assert (m_v << e_v) <= exact
            else:
                assert m_v <= (exact << (-e_v))
        elif line.startswith("CHK_N "):
            _, ms_i, m_s, e_s = line.split()
            exact = N ** int(ms_i)
            m_v, e_v = int(m_s), int(e_s)
            if e_v >= 0:
                assert exact <= (m_v << e_v)
            else:
                assert (exact << (-e_v)) <= m_v
        elif line.startswith("CHK_D "):
            _, ms_i, m_s, e_s = line.split()
            exact = D ** int(ms_i)
            m_v, e_v = int(m_s), int(e_s)
            if e_v >= 0:
                assert (m_v << e_v) <= exact
            else:
                assert m_v <= (exact << (-e_v))
        elif line.startswith("CHK_3 "):
            _, es_i, m_s, e_s = line.split()
            exact = 3 ** int(es_i)
            m_v, e_v = int(m_s), int(e_s)
            if e_v >= 0:
                assert (m_v << e_v) <= exact
            else:
                assert m_v <= (exact << (-e_v))
        elif line.startswith("SUMMARY "):
            summary = line

    # Group suspects by t and verify EVERY suspect in exact Python arbitrary-precision int across ALL 0 <= h <= t + s
    by_t: dict[int, list[int]] = {}
    for tv, sv in suspects:
        by_t.setdefault(tv, []).append(sv)
    max_s = max((sv for _, sv in suspects), default=0)
    comb_s_exact = [[math.comb(s, w) for w in range(s + 1)] for s in range(max_s + 1)]
    exc: list[tuple[int, int, int]] = []
    ties: list[tuple[int, int, int]] = []
    best = None  # (lb, t, s, h, m)

    for tv in sorted(by_t):
        row_t = [math.comb(tv, w) * (3 ** (tv - w)) for w in range(tv + 1)]
        suff_t = [0] * (tv + 2)
        for w in range(tv, -1, -1):
            suff_t[w] = suff_t[w + 1] + row_t[w]
        for sv in by_t[tv]:
            m = 3 * tv + sv
            nm = N**m
            dm = D**m
            nm_bl = nm.bit_length()
            dm_bl = dm.bit_length()
            cs = comb_s_exact[sv]
            p3 = 3**tv
            for h in range(tv + sv + 1):
                if P * (p3.bit_length() - 1) + (dm_bl - 1) >= nm_bl:
                    break  # all remaining h strictly > target
                w_need = 2 * h + 1
                tail = 0
                for w2 in range(sv + 1):
                    w1_min = w_need - w2
                    if w1_min < 0:
                        w1_min = 0
                    if w1_min <= tv:
                        tail += cs[w2] * suff_t[w1_min]
                lb = p3 + tail
                if P * (lb.bit_length() - 1) + (dm_bl - 1) < nm_bl:
                    lhs = (lb**P) * dm
                    if lhs <= nm:
                        exc.append((tv, sv, h))
                        if lhs == nm:
                            ties.append((tv, sv, h))
                        if best is None or (lb ** best[4]) < (best[0] ** m):
                            best = (lb, tv, sv, h, m)
                        elif (lb ** best[4]) == (best[0] ** m) and (tv, sv, h) != (best[1], best[2], best[3]):
                            raise AssertionError(f"Tie for mixed global min: {(tv, sv, h)} vs {best}")
                p3 *= 3
    dt = time.perf_counter() - t0
    return {
        "T_max": T_max,
        "S_max": S_max,
        "summary": summary,
        "n_suspects": len(suspects),
        "exc": exc,
        "ties": ties,
        "best": best,
        "sec": dt,
    }

def test_prop3_sieve() -> None:
    print("[3/4] Running clean-room exact-integer Prop. 3(c)(ii) finite sieve...")
    # Pure s=0 up to t=2338 (2,736,629 pairs) and also report t<=2337 count (2,734,290 pairs)
    pure = LB_exact_row_s0(2338)
    print(f"  Pure s=0 (1 <= t <= 2338, 0 <= h <= t): {pure['pairs']:,} pairs in {pure['sec']:.2f}s")
    print(f"    (Note 1 <= t <= 2337 has {sum(t + 1 for t in range(1, 2338)):,} pairs; t=2338 adds 2,339 pairs -> 2,736,629)")
    assert pure["pairs"] == 2_736_629
    assert len(pure["exc_r3"]) == 357, len(pure["exc_r3"])
    assert len(pure["exc_r1"]) == 1_162, len(pure["exc_r1"])
    assert pure["ties_r3"] == []
    assert pure["ties_r1"] == [(7, 1)]
    assert max(t for t, _ in pure["exc_r3"]) == 390
    assert max(h for _, h in pure["exc_r3"]) == 79
    assert [x for x in pure["exc_r3"] if x[0] == 390 or x[1] == 79] == [(390, 79)]
    assert max(t for t, _ in pure["exc_r1"]) == 1014
    assert max(h for _, h in pure["exc_r1"]) == 207
    assert [x for x in pure["exc_r1"] if x[0] == 1014 or x[1] == 207] == [(1014, 207)]
    assert pure["best"] == (3_854_040_270_871, 22, 4)
    # Check exact pure exceptions at h <= 1
    print(f"    Pure R3 exceptions: {len(pure['exc_r3'])}, ties: {pure['ties_r3']}, max: (390, 0, 79)")
    print(f"    Pure R1 exceptions: {len(pure['exc_r1'])}, ties: {pure['ties_r1']}, max: (1014, 0, 207)")
    print(f"    Pure R1 exceptions with h<=1: {[x for x in pure['exc_r1'] if x[1] <= 1]}")
    print(f"    Pure global min: (22, 0, 4), LB = {pure['best'][0]:,}")

    # Compile zero-float directed-rounding dyadic C helper inside audit_norrell_r2/paper/
    c_src = PAPER_DIR / "sieve_mixed_helper.c"
    c_bin = PAPER_DIR / "sieve_mixed_helper"
    subprocess.run(["clang", "-O3", "-Wall", "-Wextra", str(c_src), "-o", str(c_bin)], check=True)

    # Full padded mixed box [0, 10009] x [1, 619] (6,196,190 pairs, strictly contains [0, 10006] x [1, 615] = 6,154,305)
    mix_r3 = run_mixed_exact(c_bin, 10009, 619, 334, 89, 3)
    mix_r1 = run_mixed_exact(c_bin, 10009, 619, 10552, 1, 21)
    print(f"  Mixed R3 [0,10009]x[1,619]: {mix_r3['sec']:.2f}s | {mix_r3['summary']}")
    print(f"  Mixed R1 [0,10009]x[1,619]: {mix_r1['sec']:.2f}s | {mix_r1['summary']}")

    assert len(mix_r3["exc"]) == 1_012, len(mix_r3["exc"])
    assert mix_r3["ties"] == []
    assert max(t for t, _, _ in mix_r3["exc"]) == 359
    assert max(s for _, s, _ in mix_r3["exc"]) == 7
    assert max(3 * t + s for t, s, _ in mix_r3["exc"]) == 1078
    assert max(h for _, _, h in mix_r3["exc"]) == 73
    assert [x for x in mix_r3["exc"] if x[0] == 359] == [(359, 1, 73)]
    assert [x for x in mix_r3["exc"] if 3 * x[0] + x[1] == 1078] == [(359, 1, 73)]
    assert [x for x in mix_r3["exc"] if x[2] == 73] == [(359, 1, 73)]
    assert sorted(x for x in mix_r3["exc"] if x[1] == 7) == [(77, 7, 18), (82, 7, 19)]
    print(f"    Mixed R3 max_t/m/h={[(359,1,73)]}, max_s=7: {sorted(x for x in mix_r3['exc'] if x[1] == 7)}")

    assert len(mix_r1["exc"]) == 5_192, len(mix_r1["exc"])
    assert mix_r1["ties"] == []
    assert max(t for t, _, _ in mix_r1["exc"]) == 949
    assert max(s for _, s, _ in mix_r1["exc"]) == 10
    assert max(3 * t + s for t, s, _ in mix_r1["exc"]) == 2848
    assert max(h for _, _, h in mix_r1["exc"]) == 194
    assert [x for x in mix_r1["exc"] if x[0] == 949] == [(949, 1, 194)]
    assert [x for x in mix_r1["exc"] if 3 * x[0] + x[1] == 2848] == [(949, 1, 194)]
    assert [x for x in mix_r1["exc"] if x[2] == 194] == [(949, 1, 194)]
    s10 = sorted(x for x in mix_r1["exc"] if x[1] == 10)
    assert len(s10) == 47 and s10[-1] == (315, 10, 68), (len(s10), s10[0], s10[-1])
    assert all(t > 0 and h >= 2 for t, s, h in mix_r1["exc"])
    assert mix_r1["best"] == (319_604_967_508_481, 25, 1, 5, 76)
    assert (3_854_040_270_871 ** 76) < (319_604_967_508_481 ** 66)
    assert len(pure["exc_r3"]) + len(mix_r3["exc"]) == 1_369
    assert len(pure["exc_r1"]) + len(mix_r1["exc"]) == 6_354
    print(f"    Mixed R1: 5,192 exceptions (0 at t=0 or h<=1), s=10 count={len(s10)} range {s10[0]}..{s10[-1]}")
    print(f"    Mixed global min: (25, 1, 5), m=76, LB = {mix_r1['best'][0]:,}")
    print(f"    Combined: R3 = {357+1012:,}, R1 = {1162+5192:,} (unique tie (7,0,1))")

    # Also double-check 200 random mixed pairs in [0, 120] x [1, 30] directly with brute LB vs mix_r1/mix_r3
    r3_set = set(mix_r3["exc"])
    r1_set = set(mix_r1["exc"])
    rng = random.Random(42)
    for _ in range(200):
        tv = rng.randint(0, 120)
        sv = rng.randint(1, 30)
        m = 3 * tv + sv
        for hv in range(tv + sv + 1):
            lb = 3 ** (tv + hv)
            for w1 in range(tv + 1):
                c1 = math.comb(tv, w1) * (3 ** (tv - w1))
                for w2 in range(max(0, 2 * hv + 1 - w1), sv + 1):
                    lb += c1 * math.comb(sv, w2)
            assert ((lb**3) * (89**m) <= 334**m) == ((tv, sv, hv) in r3_set)
            assert ((lb**21) <= 10552**m) == ((tv, sv, hv) in r1_set)
    print("  PASSED: 200 random mixed (t, s) brute cross-checks match 100%.")
    print("  NOTE: [0, 10006] x [1, 615] = 10007 * 615 = 6,154,305; [0, 10009] x [1, 619] = 10010 * 619 = 6,196,190.")

# =========================================================================
# Part 4: Independent audit of Tables 1-5 & every inline number
# =========================================================================
def test_tables_and_constants() -> None:
    print("[4/4] Checking Tables 1-5 and all inline numerical claims at 80-digit precision...")
    mp.mp.dps = 80
    def h3(a):
        return -(a * mp.log(a, 3) + (1 - a) * mp.log(1 - a, 3))

    rho_star = mp.re(mp.findroot(lambda r: h3(2 * r) - 3 * r, mp.mpf("0.20547126")))
    gamma_inf = (1 + rho_star) / 3
    rho_sing = mp.re(mp.findroot(lambda r: h3(2 * r) - r, mp.mpf("0.41499112")))
    b_mf = (3 + mp.sqrt(21)) / 2
    g_mf = mp.log(b_mf, 3) / 3
    ln3_2 = mp.log(3, 2)

    print("  --- Table 1 (8 decimals) ---")
    t1 = [
        ("Labib-Russo", mp.log(4, 3) / 3, "0.42061984", "1.58740105", "0.66666667"),
        ("stabrank m=5", mp.log(10, 3) / 5, "0.41918065", "1.58489319", "0.66438562"),
        ("Pullagurla m=8", mp.log(36, 3) / 8, "0.40773244", "1.56508458", "0.64624063"),
        ("Mean-field g_mf", g_mf, "0.40436035", "1.55929727", "0.64089600"),
        ("Single-stage g_inf", gamma_inf, "0.40182375", "1.55495797", "0.63687558"),
        ("Hunt R1 m=21", mp.log(10552, 3) / 21, "0.40154860", "1.55448799", "0.63643947"),
        ("Rung 1 (154/41)", mp.log(mp.mpf(154) / 41, 3) / 3, "0.40153096", "1.55445787", "0.63641151"),
        ("Rung 2 (229/61)", mp.log(mp.mpf(229) / 61, 3) / 3, "0.40136942", "1.55418203", "0.63615548"),
        ("Rung 3 (334/89)", mp.log(mp.mpf(334) / 89, 3) / 3, "0.40126520", "1.55400408", "0.63599029"),
    ]
    for name, g, eg, eb, e2 in t1:
        sg = mp.nstr(g, 8)
        sb = f"{float(3**g):.8f}"
        s2 = f"{float(g * ln3_2):.8f}"
        sg8 = f"{float(g):.8f}"
        ok = (sg8 == eg and sb == eb and s2 == e2)
        if not ok:
            print(f"    MISMATCH {name}: got ({sg8}, {sb}, {s2}) vs paper ({eg}, {eb}, {e2})")
        else:
            print(f"    OK {name:20s}: {sg8} | {sb} | {s2}")

    # Gaps from Rung 3 in line 197
    g_r3 = mp.log(mp.mpf(334) / 89, 3) / 3
    print("  --- Line 197 Rung 3 gaps (8 decimals) ---")
    for name, ref_g, claimed in [
        ("Round 1", mp.log(10552, 3) / 21, "0.00028340"),
        ("gamma_inf", gamma_inf, "0.00055856"),
        ("Pullagurla", mp.log(36, 3) / 8, "0.00646724"),
        ("stabrank", mp.log(10, 3) / 5, "0.01791546"),
        ("Labib-Russo", mp.log(4, 3) / 3, "0.01935464"),
    ]:
        diff = f"{float(ref_g - g_r3):.8f}"
        print(f"    {name:14s}: got {diff} (exact {mp.nstr(ref_g - g_r3, 10)}) vs claimed {claimed} -> {'OK' if diff == claimed else 'MISMATCH'}")

    # Unweighted #3-coloring line 210
    c_unw = 2 ** mp.log(3, 6)
    print(f"  Unweighted 2^(log_6 3) = {mp.nstr(c_unw, 12)} (paper: < 1.529593) -> OK={c_unw < mp.mpf('1.529593')}")

    # Phase arg and Re(zeta(beta_0)^9) in lines 197 & 733
    w_mp = mp.exp(2j * mp.pi / 3)
    print("  --- Phase arg & Re(((b0+w)/(b0+1))^9) (lines 197, 733) ---")
    for nm, num, den in [("R1", 154, 41), ("R2", 229, 61), ("R3", 334, 89)]:
        b = mp.mpf(num) / den
        z = (b + w_mp) / (b + 1)
        deg = mp.arg(z) * 180 / mp.pi
        re9 = mp.re(z**9)
        print(f"    {nm} ({num}/{den}): arg = {mp.nstr(deg, 6)} deg, Re(z^9) = {mp.nstr(re9, 8)} (|z|={mp.nstr(abs(z), 6)})")

    # Table 3 & Rung1Cert.lean literal extraction
    rc_src = (R2_DIR / "lean_proofs" / "NorrellR2" / "Rung1Cert.lean").read_text()
    def get_v(name: str) -> int:
        m = re.search(rf"def {name} : ℕ :=\s*([0-9]+)", rc_src)
        assert m, name
        return int(m.group(1))
    Vs = {"R1": get_v("rung1V"), "R2": get_v("rung2V"), "R3": get_v("rung3V")}
    N1 = get_v("rung1Mod")
    assert len(str(N1)) == 437 and N1.bit_length() == 1450
    assert N1 > (3**32) * (195**176)

    print("  --- Table 3 (Rung parameters, constants, bounds, ratios) ---")
    rungs = [
        ("R1", 4, 2, 3, 2, 8, 22, 32, 176, 154, 41, 577, 1437, "185", 1390, 25, 403, 1337, "9b9a201203f5640e",
         "0.9974974291612591", "3.7560976", "0.401530958452", "1.5544578654", "0.6364115120", "0.0227746935", "1.0253362",
         "7.197790", (87, 173), "1.655397", (4, 39, 8), (3, 39, 7), "5.500", "4.888", "3.68"),
        ("R2", 6, 0, 4, 1, 18, 30, 108, 540, 229, 61, 293, 730, "275", 4589, 80, 1327, 4408, "6b1f87767de10f8f",
         "0.9939813613490204", "3.7540984", "0.401369422445", "1.5541820273", "0.6361554835", "0.0041082673", "1.0045236",
         "618.028169", (7417, 14833), "1.655984", (8, 118, 10), (7, 117, 9), "5.000", "4.899", "24.30"),
        ("R3", 7, 0, 4, 1, 25, 35, 175, 875, 334, 89, 317, 790, "401", 7912, 137, 2294, 7619, "47ba31191ba4c488",
         "0.9958418210795310", "3.7528090", "0.401265195158", "1.5540040753", "0.6359902872", "0.0037955855", "1.0041786",
         "48250.245990", (579003, 1158006), "1.656364", (12, 190, 15), (11, 189, 14), "5.000", "4.907", "62.49"),
    ]
    for (nm, s, nI, nSh, L, r, dpl, n0, d0, num, den, pw, qw, mfn, bbits, npr, vdig, vbits, vsha,
         irat, cb, cg3, cbase, cg2, csl, c3sl, cm0, cpair, crem, csdet, csex, cdr, cwall, cdense) in rungs:
        assert dpl == nI + s * (nSh + L) and n0 == s * r and d0 == r * dpl
        assert 2 * num - 3 * den == int(mfn) and int(mfn) ** 2 < 21 * (den**2)
        assert num**qw < (3 ** (3 * pw)) * (den**qw)
        assert num**7 < 10552 * (den**7)
        bound = (3**n0) * ((num + den) ** d0)
        V = Vs[nm]
        assert bound.bit_length() == bbits, (nm, bound.bit_length(), bbits)
        assert len(str(V)) == vdig and V.bit_length() == vbits
        assert hashlib.sha256(str(V).encode()).hexdigest().startswith(vsha)
        assert V % (3**n0) == 0
        ratio_int = ((3**d0) * (den**d0) * V * (10**16)) // (num ** (2 * d0))
        got_irat = f"0.{ratio_int:016d}"
        assert got_irat == irat, (nm, got_irat, irat)
        b = mp.mpf(num) / den
        M0 = (3 * (b + 1) / (b**2)) ** (d0 - 1)
        checks = [
            ("b", f"{float(b):.7f}", cb),
            ("g3", f"{mp.nstr(mp.log(b, 3)/3, 12)}", cg3),
            ("base", f"{float(b**(mp.mpf(1)/3)):.10f}", cbase),
            ("g2", f"{float(mp.log(b, 2)/3):.10f}", cg2),
            ("slope", f"{float(mp.log(b/3, 3) - mp.mpf(n0)/d0):.10f}", csl),
            ("3^slope", f"{float(3**(mp.log(b/3, 3) - mp.mpf(n0)/d0)):.7f}", c3sl),
            ("M0", f"{float(M0):.6f}", cm0),
            ("rem", f"{float((2 / b**(mp.mpf(1)/3))**2):.6f}", crem),
            ("d0/n0", f"{d0/n0:.3f}", cdr),
            ("wall", f"{float(1/mp.log(b/3, 3)):.3f}", cwall),
            ("dense", f"{(3**s)/dpl:.2f}", cdense),
        ]
        for lbl, got, exp in checks:
            if got != exp:
                print(f"    MISMATCH {nm}.{lbl}: got {got} vs paper {exp}")
        assert (int(mp.ceil(12 * M0)), int(mp.ceil(24 * M0))) == cpair
        def sr(u, C):
            s0 = (u // d0) * n0
            lb = 2 * ((3 * den) ** u) * (3**s0)
            rh = C * (num**u)
            v = 0
            while lb * (3 ** (v + 1)) <= rh:
                v += 1
            return v
        assert (sr(1, cpair[1]), sr(d0 - 1, cpair[1]), sr(d0, cpair[1])) == csdet
        assert (sr(1, cpair[0]), sr(d0 - 1, cpair[0]), sr(d0, cpair[0])) == csex
        # Exact 12-decimal rounding check on g3
        g3_12 = mp.floor(mp.log(b, 3) / 3 * mp.mpf(10**12) + mp.mpf("0.5"))
        g3_str = f"0.{int(g3_12):012d}"
        if g3_str != cg3:
            print(f"    MISMATCH {nm}.g3_12: got {g3_str} vs paper {cg3}")
        # Verify lines 717-719 powers of 7
        print(f"    OK {nm}: {num}^7 = {num**7:,} < {10552 * den**7:,} = 10552*{den}^7; ratio={got_irat}...")

    # Line 528 Rung 3 accumulator bit bound: (2/sqrt(3)) * (C_det/2) * ((b0/3)*(num+den))^u <= 2^(11u+22)
    b3 = mp.mpf(334) / 89
    per_u = mp.log((b3 / 3) * (334 + 89), 2)
    const_bits = mp.log((2 / mp.sqrt(3)) * (1158006 / 2), 2)
    print(f"  Rung 3 line 528 bit bound: {mp.nstr(per_u, 8)} * u + {mp.nstr(const_bits, 8)} (paper: <= 11 u + 22; sign/floor adds +1 -> check u=1: {int(mp.ceil(per_u + const_bits)) + 1} vs {11+22})")

    # Line 717-719 literal check
    assert 154**7 == 2_054_210_978_157_184 and 10552 * 41**7 == 2_055_047_097_992_312
    assert 229**7 == 33_025_422_047_685_709 and 10552 * 61**7 == 33_162_222_405_693_592
    assert 334**7 == 463_687_371_083_983_744 and 10552 * 89**7 == 466_729_045_817_622_008
    # Rational bounds in Theorem 2
    assert 577 / 1437 < 0.401531 and 293 / 730 < 0.401370 and 317 / 790 < 0.401266

    # Table 4 crossovers
    print("  --- Table 4 (exact integer crossovers at t-1 and t) ---")
    def assert_cross(C, num, den, r0, m0, t_exp):
        def ok(t):
            return (C**m0) * (num ** (t * m0)) < (den ** (t * m0)) * (r0 ** (3 * t))
        assert not ok(t_exp - 1) and ok(t_exp), (C, num, den, r0, m0, t_exp)
    cross_rows = [
        (87, 173, 154, 41, 71, 77, 219, 76820, 88644),
        (7417, 14833, 229, 61, 141, 152, 425, 15091, 16265),
        (579003, 1158006, 334, 89, 209, 225, 623, 14206, 14949),
    ]
    for Cex, Cdet, num, den, t1v, t2v, t3v, t4e, t4d in cross_rows:
        assert_cross(Cex, num, den, 4, 3, t1v)
        assert_cross(Cex, num, den, 10, 5, t2v)
        assert_cross(Cex, num, den, 36, 8, t3v)
        assert_cross(Cex, num, den, 10552, 21, t4e)
        assert_cross(Cdet, num, den, 10552, 21, t4d)
    assert (71*3, 77*3, 219*3, 76820*3, 88644*3) == (213, 231, 657, 230460, 265932)
    assert (141*3, 152*3, 425*3, 15091*3, 16265*3) == (423, 456, 1275, 45273, 48795)
    assert (209*3, 225*3, 623*3, 14206*3, 14949*3) == (627, 675, 1869, 42618, 44847)
    print("    PASSED: all 15 exact crossovers verified at t-1 and t.")

    # Section 4 inline constants
    a1, a2 = 2 * rho_star, 2 * rho_sing
    c1 = -mp.log((1 - (a1 + mp.mpf("0.01"))) / (3 * (a1 + mp.mpf("0.01"))), 3)
    c2 = -mp.log((1 - (a2 + mp.mpf("0.02"))) / (a2 + mp.mpf("0.02")), 3)
    z1 = 3 * a1 / (1 - a1)
    z2 = a2 / (1 - a2)
    print(f"  rho*      = {mp.nstr(rho_star, 21)} (paper: 0.20547126078338440067...)")
    print(f"  gamma_inf = {mp.nstr(gamma_inf, 21)} (paper: 0.40182375359446146689...)")
    print(f"  rho_sing  = {mp.nstr(rho_sing, 21)} (paper: 0.41499112668204054112...), base={mp.nstr(3**rho_sing, 9)} (paper: 1.57761522)")
    print(f"  a1={mp.nstr(a1, 7)} (0.410943), a2={mp.nstr(a2, 7)} (0.829982), c1={mp.nstr(c1, 7)} (0.709720), c2={mp.nstr(c2, 7)} (1.578775)")
    print(f"  z1*={mp.nstr(z1, 7)} (2.092882), z2*={mp.nstr(z2, 7)} (4.881739)")
    assert mp.mpf(308) / 1499 < rho_star < mp.mpf(15) / 73
    assert (1 + mp.mpf(308) / 1499) / 3 > mp.mpf("0.401823")
    assert mp.mpf(1) / 3 + mp.mpf(5) / 73 < mp.mpf("0.41") < rho_sing < mp.mpf("0.42")
    for u_s, ez, eg, el in [("0.05", "2.17576", "0.402398", "0.402040"), ("0.5", "2.71264", "0.405739", "0.403705"), ("1.0", "3.08200", "0.407720", "0.405116")]:
        u = mp.mpf(u_s)
        def Fu(z):
            psi = z / (3 + z) + u * z / (1 + z)
            return mp.log(3 + z, 3) + u * mp.log(1 + z, 3) - psi * (mp.log(z, 3) + mp.mpf("0.5")) - 1
        zs = mp.re(mp.findroot(Fu, mp.mpf("2.5")))
        rs = (zs / (3 + zs) + u * zs / (1 + zs)) / 2
        gm = (1 + rs) / (3 + u)
        gl = (3 * gamma_inf + u * rho_sing) / (3 + u)
        print(f"  u={u_s}: z*={float(zs):.5f} ({ez}), gmix={float(gm):.6f} ({eg}), lin={float(gl):.6f} ({el})")
    for n, k, ep in [(3, 1, "2.764643"), (2, 1, "2.845120")]:
        Pv = mp.sqrt(2 * mp.pi) * mp.exp(mp.mpf(1) / (12 * k) + mp.mpf(1) / (12 * (n - k)) - mp.mpf(1) / (12 * n + 1))
        print(f"  Robbins P({n},{k}) = {float(Pv):.6f} (paper: {ep}), sqrt(8)={float(mp.sqrt(8)):.6f}")
    # Check 3^(2 h3(1/2)) / sqrt(4) at (n, w) = (2, 1)!
    print(f"  Robbins (2,1) RHS: 3^(2*h3(1/2))/sqrt(4) = {mp.nstr(3**(2*h3(mp.mpf('0.5'))) / 2, 10)} (paper line 965 wrongly says 3/sqrt(4) = 1.5!)")
    # Global min gammas and empirical (12, 0, 2)
    print(f"  gamma(22,0,4) = {float(mp.log(3854040270871, 3)/66):.8f} (paper: 0.39967974)")
    print(f"  gamma(25,1,5) = {float(mp.log(319604967508481, 3)/76):.8f} (paper: 0.40000351)")
    print(f"  empirical (12,0,2) 8884333: {float(mp.log(8884333, 3)/36):.6f} (paper: 0.404546)")
    # Line 597: 3^175
    print(f"  3^175 = {mp.nstr(mp.mpf(3)**175, 4)} (paper: 3.16 x 10^83)")
    # Line 729: index of duplicated '4' in V3
    v3s = str(Vs["R3"])
    pos = v3s.index("7948897344497992524")
    print(f"  V3 substring at 0-based {pos}; '444' at {pos+8}..{pos+10} -> {v3s[900:915]}")
    # Line 725 op count estimates for Rung 2 & Rung 3
    r2_ops = 80 * 5 * sum(d**3 for d in [130, 116, 124, 119, 124, 116])
    r3_ops = 137 * 6 * sum(d**3 for d in [315, 312, 312])
    print(f"  Rung 2 mod-mul-adds (5 matmuls/blk): {r2_ops:.3e} (paper: 4.3e9)")
    print(f"  Rung 3 mod-mul-adds (6 matmuls/blk): {r3_ops:.3e} (paper: 7.5e10)")
    # Line 725: 315 * (2^58)^2 < 2^125
    print(f"  315 * 2^116 bit_length = {(315 * (1 << 116)).bit_length()} (paper: < 2^125)")
    # Line 723: Rung 1 prime range & order
    primes_m = re.search(r"def rung1Primes : List ℕ := \[(.*?)\]", rc_src, re.S)
    primes = [int(x) for x in re.findall(r"[0-9]+", primes_m.group(1))]
    print(f"  Rung 1 primes: count={len(primes)}, min={min(primes)}, max={max(primes)}, prod_eq={math.prod(primes) == N1}")
    # Line 723: check V1 mod N1 primes are actually prime and == 1 (mod 12)
    def is_prime(n: int) -> bool:
        if n < 2:
            return False
        for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
            if n == a:
                return True
            if n % a == 0:
                return False
        d, s = n - 1, 0
        while d % 2 == 0:
            d //= 2
            s += 1
        for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
            x = pow(a, d, n)
            if x in (1, n - 1):
                continue
            for _ in range(s - 1):
                x = (x * x) % n
                if x == n - 1:
                    break
            else:
                return False
        return True
    assert len(set(primes)) == 25 and all(is_prime(p) and p % 12 == 1 for p in primes)
    print("  All 25 Rung 1 CRT primes verified distinct, prime, and == 1 (mod 12).")
    print("  Check m=4 min LB:", min(
        (3**(t+h) + sum(math.comb(t, w1) * (3**(t-w1)) * math.comb(s, w2) for w1 in range(t+1) for w2 in range(s+1) if w1 + w2 >= 2*h + 1), (t, s, h))
        for t in range(2) for s in [4 - 3*t] for h in range(t + s + 1)
    ))
    print("  Check line 725 two 57-bit primes:", is_prime(144115188075855823), 144115188075855823 % 21, is_prime(144115188075854689), 144115188075854689 % 21)
    print("  Check line 29: mean-field 3.79129 & 3.7912878475:", mp.nstr(b_mf, 12), "g_mf:", mp.nstr(g_mf, 12))
    print("  Check line 1052/226 extent witness: sqrt(3/2)|+> - sqrt(1/2)|0>:")
    ket_p = np.array([1, 1, 1]) / math.sqrt(3)
    ket_0 = np.array([1, 0, 0])
    assert np.allclose(math.sqrt(1.5) * ket_p - math.sqrt(0.5) * ket_0, np.array([0, 1, 1]) / math.sqrt(2))
    ext_val = (math.sqrt(1.5) + math.sqrt(0.5)) ** 2
    print(f"    WAIT! (sqrt(3/2) + sqrt(1/2))^2 = {ext_val:.8f} = 2 + sqrt(3) != 3/2 !!")

if __name__ == "__main__":
    t_start = time.perf_counter()
    test_frames_and_atoms()
    test_theorem_1b()
    test_prop3_sieve()
    test_tables_and_constants()
    print(f"\nALL STAGE 3B FUZZ + SIEVE + CONSTANT CHECKS FINISHED in {time.perf_counter() - t_start:.2f}s.")
