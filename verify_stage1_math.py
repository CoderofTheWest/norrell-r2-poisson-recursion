#!/usr/bin/env python3
"""Independent Stage 1 arithmetic sanity checks for PNP-C006 (P_EQUA-1) and PNP-C007 (P_EQUA-2)."""
import math, subprocess, sys
from fractions import Fraction
import mpmath as mp

mp.mp.dps = 80

print("=== 1. PNP-C006 ORBIT BLOCK DIMS, CONSTANTS & CROSSOVERS ===")
for name, s, n0, d0, num, den, d_pl in [
    ("Rung 1", 4, 32, 176, 154, 41, 22),
    ("Rung 2", 6, 108, 540, 229, 61, 30),
    ("Rung 3", 7, 175, 875, 334, 89, 35),
]:
    # Orbit decomposition of F_3^s under cyclic shift
    seen = set()
    pers = []
    for u in range(3**s):
        if u in seen:
            continue
        cur, p = u, 0
        while cur not in seen:
            seen.add(cur)
            cur = (cur // 3) + (cur % 3) * (3**(s - 1))
            p += 1
        pers.append(p)
    dims = [sum(1 for p in pers if (m * p) % s == 0) for m in range(s)]
    b0 = Fraction(num, den)
    M0 = (3 * (b0 + 1) / (b0 * b0)) ** (d0 - 1)
    C_ex = math.ceil(12 * M0)
    C_det = math.ceil(24 * M0)
    assert sum(dims) == 3**s
    def cross_t(C, base_num, base_den, base_exp_m):
        # Bracket via 80-digit log, then assert exact integer inequality at t-1 (False) and t (True)
        diff = mp.mpf(3) / base_exp_m * mp.log(mp.mpf(base_num) / base_den) - mp.log(mp.mpf(num) / den)
        t_est = int(mp.floor(mp.log(C) / diff)) + 1
        def holds(tv):
            return (C ** base_exp_m) * (num ** (tv * base_exp_m)) * (base_den ** (3 * tv)) < (den ** (tv * base_exp_m)) * (base_num ** (3 * tv))
        while holds(t_est - 1) and t_est > 1:
            t_est -= 1
        while not holds(t_est):
            t_est += 1
        return t_est
    t_lr = cross_t(C_ex, 4, 1, 3)
    t_sr = cross_t(C_ex, 10, 1, 5)
    t_pu = cross_t(C_ex, 36, 1, 8)
    t_c3_ex = cross_t(C_ex, 10552, 1, 21)
    t_c3_det = cross_t(C_det, 10552, 1, 21)
    def s_rand(u, C):
        k = u // d0
        s0 = k * n0
        lhs_base = 2 * (3 * den)**u * 3**s0
        rhs = C * num**u
        s_val = 0
        while lhs_base * 3**(s_val + 1) <= rhs:
            s_val += 1
        return s_val
    # Exact gamma_3, base, gamma_2
    mb = mp.mpf(num) / mp.mpf(den)
    g3 = mp.log(mb, 3) / 3
    base = mb ** (mp.mpf(1) / 3)
    g2 = mp.log(mb, 2) / 3
    slope = mp.log(mb / 3, 3) - mp.mpf(n0) / d0
    # Dense trace op comparison
    claimed_ops = d_pl * (3 ** (2 * s))
    dense_ops = 3 ** (3 * s)
    print(f"{name} ({num}/{den}): orbit_dims={dims} (sum={sum(dims)})")
    print(f"  gamma_3={mp.nstr(g3, 14)}, base={mp.nstr(base, 14)}, gamma_2={mp.nstr(g2, 14)}, slope={mp.nstr(slope, 10)}")
    print(f"  C_exist={C_ex}, C_det={C_det}")
    print(f"  crossovers (exist t / m): vs LR(4^1/3)={t_lr}/{3*t_lr}, vs SR(10^1/5)={t_sr}/{3*t_sr}, vs Pull(36^1/8)={t_pu}/{3*t_pu}, vs C003={t_c3_ex}/{3*t_c3_ex} (det={t_c3_det}/{3*t_c3_det})")
    print(f"  s_rand_det(1, d0-1, d0)=({s_rand(1, C_det)}, {s_rand(d0-1, C_det)}, {s_rand(d0, C_det)}); s_rand_ex(1, d0-1, d0)=({s_rand(1, C_ex)}, {s_rand(d0-1, C_ex)}, {s_rand(d0, C_ex)})")
    print(f"  per-layer ring trace: claimed d_pl*3^(2s)={claimed_ops:,} vs dense matmul 3^(3s)={dense_ops:,} (ratio={dense_ops/claimed_ops:.2f}x)")

# Check 3^n * (num+den)^d bit count vs CRT prime counts (58-bit)
print("  Check m-remainder factor (2 / (334/89)^(1/3))^2 =", mp.nstr((2 / (mp.mpf(334)/89)**(mp.mpf(1)/3))**2, 10))
# Check R1/R2/R3 Re(((b0+w)/(b0+1))^9)
w_c = mp.exp(2j * mp.pi / 3)
for nm, num, den in [("R1", 154, 41), ("R2", 229, 61), ("R3", 334, 89)]:
    b = mp.mpf(num) / den
    val = mp.re(((b + w_c) / (b + 1)) ** 9)
    wall = 1 / mp.log(b / 3, 3)
    print(f"  {nm}: Re(((b0+w)/(b0+1))^9)={mp.nstr(val, 10)}, density_wall={mp.nstr(wall, 10)}")

# Check 2-potential single-step (beta_mf/3)^4 < 3
assert (360**2) * 21 == 2721600 < 4981824 == (3888 - 1656)**2
print("  (beta_mf/3)^4 < 3 exact check OK")

print("\n=== 2. PNP-C007 PART (a) H_2 AND H_3* 2-CORE SHARPNESS ===")
def gf3_rank(cols, h):
    rows = [[cols[c][r] % 3 for c in range(len(cols))] for r in range(h)]
    rk = 0
    for c in range(len(cols)):
        piv = None
        for r in range(rk, h):
            if rows[r][c] % 3 != 0:
                piv = r; break
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][c], -1, 3)
        rows[rk] = [(x * inv) % 3 for x in rows[rk]]
        for r in range(h):
            if r != rk and rows[r][c] != 0:
                f = rows[r][c]
                rows[r] = [(rows[r][j] - f * rows[rk][j]) % 3 for j in range(len(cols))]
        rk += 1
    return rk

for label, h, cols in [
    ("H_2", 2, [(1,0),(1,1),(1,2),(2,0)]),
    ("H_3*", 3, [(1,2,0),(2,0,1),(1,0,0),(0,0,1),(0,2,0),(1,1,2)]),
]:
    m = len(cols)
    assert m == 2 * h
    assert len(set(cols)) == m and (0,)*h not in cols
    rk = gf3_rank(cols, h)
    assert rk == h
    ker_nonempty = []
    covered = set()
    for mask in range(1, 1 << m):
        sm = [0]*h
        idx = []
        for i in range(m):
            if (mask >> i) & 1:
                idx.append(i)
                for r in range(h):
                    sm[r] = (sm[r] + cols[i][r]) % 3
        if all(x == 0 for x in sm):
            ker_nonempty.append(idx)
            covered.update(idx)
    c_H = sum((-1)**(m - len(k)) for k in ker_nonempty)
    f_hat = c_H + (-1)**m
    assert c_H == 0 and f_hat == 1 and len(covered) == m
    print(f"  {label}: h={h}, m={m}, rank={rk}, distinct_nonzero=True, covered={len(covered)}/{m}, ker_nonempty={ker_nonempty}, c_H={c_H}, f_hat={f_hat}")

# Negative check: h=1 distinct [(1),(2)]
print("  h=1 [(1),(2)]: c_H =", (-1)**(2-2), "(nonzero)")

print("\n=== 3. PNP-C007 PART (b) 1/pi IDENTITY CHECK ===")
# In Q(w), check mu = (-w/pi, 1/pi, 0) where pi = 1 - w
import sympy as sp
w = sp.Symbol('w')
pi_sym = 1 - w
def qred(expr):
    expr = sp.cancel(expr)
    num_e, den_e = sp.fraction(expr)
    # rationalize denominator using w^2 + w + 1 = 0
    den_conj = den_e.subs(w, w**2)
    n2 = sp.rem(sp.expand(num_e * den_conj), w**2 + w + 1, w)
    d2 = sp.rem(sp.expand(den_e * den_conj), w**2 + w + 1, w)
    return sp.simplify(n2 / d2)
mu = [-w / pi_sym, 1 / pi_sym, sp.Integer(0)]
assert qred(sum(mu)) == 1
assert qred(sum(mu[c] * w**c for c in range(3))) == 0
print("  mu = (-w/pi, 1/pi, 0): sum mu = 1, sum mu*w^c = 0 (kills Y_i using only 1/pi, norm 3)")

print("\n=== 4. PNP-C007 PART (c) 80-DIGIT MPMATH.IV ROOTS, LEGENDRE & BOXES ===")
def h3(a):
    return -(a * mp.log(a, 3) + (1 - a) * mp.log(1 - a, 3))
def g1(a):
    return h3(a) + 1 - a
def g1p(a):
    return mp.log((1 - a) / (3 * a), 3)
def g2(a):
    return h3(a)
def g2p(a):
    return mp.log((1 - a) / a, 3)

rho_star = mp.re(mp.findroot(lambda r: h3(2*r) - 3*r, mp.mpf("0.20547126")))
gamma_inf = (1 + rho_star) / 3
rho_sing = mp.re(mp.findroot(lambda r: h3(2*r) - r, mp.mpf("0.41499112")))
print(f"  rho*      = {mp.nstr(rho_star, 22)}")
print(f"  gamma_inf = {mp.nstr(gamma_inf, 22)} (base={mp.nstr(3**gamma_inf, 16)}, gamma_2={mp.nstr(gamma_inf*mp.log(3,2), 16)})")
print(f"  rho_sing  = {mp.nstr(rho_sing, 22)} (base={mp.nstr(3**rho_sing, 16)})")
for u in [mp.mpf("0.05"), mp.mpf("0.5"), mp.mpf("1")]:
    def Fz(z):
        psi = z / (3 + z) + u * z / (1 + z)
        return mp.log(3 + z, 3) + u * mp.log(1 + z, 3) - psi * mp.log(z, 3) - (1 + psi / 2)
    zstar = mp.re(mp.findroot(Fz, mp.mpf("2.5")))
    rstar = (zstar / (3 + zstar) + u * zstar / (1 + zstar)) / 2
    gm = (1 + rstar) / (3 + u)
    glin = (3 * gamma_inf + u * rho_sing) / (3 + u)
    assert gm > glin
    print(f"  u={str(u):4s}: z*={mp.nstr(zstar, 10)}, gamma_mixed={mp.nstr(gm, 12)} > linear={mp.nstr(glin, 12)}")

# Robbins prefactor
for n, k in [(2, 1), (3, 1)]:
    P = mp.sqrt(2 * mp.pi) * mp.exp(mp.mpf(1)/(12*k) + mp.mpf(1)/(12*(n-k)) - mp.mpf(1)/(12*n+1))
    print(f"  Robbins P({n},{k}) = {mp.nstr(P, 10)} (sqrt(8) = {mp.nstr(mp.sqrt(8), 10)})")

# Interval arithmetic box verification
mp.iv.dps = 80
def iv_h3(a):
    ln3 = mp.iv.log(3)
    return -(a * mp.iv.log(a) + (1 - a) * mp.iv.log(1 - a)) / ln3

# Bracket rho_star and rho_sing rigorously
def bracket_root(fn, lo_s, hi_s):
    lo, hi = mp.iv.mpf(lo_s), mp.iv.mpf(hi_s)
    assert fn(lo).a > 0 and fn(hi).b < 0
    return mp.iv.mpf([lo.a, hi.b])

rs_lo = mp.nstr(rho_star - mp.mpf("1e-50"), 60)
rs_hi = mp.nstr(rho_star + mp.mpf("1e-50"), 60)
rho_iv = bracket_root(lambda r: iv_h3(2*r) - 3*r, rs_lo, rs_hi)
gi_iv = (1 + rho_iv) / 3
rg_lo = mp.nstr(rho_sing - mp.mpf("1e-50"), 60)
rg_hi = mp.nstr(rho_sing + mp.mpf("1e-50"), 60)
sing_iv = bracket_root(lambda r: iv_h3(2*r) - r, rg_lo, rg_hi)
a1_iv, a2_iv = 2 * rho_iv, 2 * sing_iv
ln3_iv = mp.iv.log(3)
c1_iv = -mp.iv.log((1 - (a1_iv + mp.iv.mpf("0.01"))) / (3 * (a1_iv + mp.iv.mpf("0.01")))) / ln3_iv
c2_iv = -mp.iv.log((1 - (a2_iv + mp.iv.mpf("0.02"))) / (a2_iv + mp.iv.mpf("0.02"))) / ln3_iv

def iv_ceil_eq(ivx, k):
    p = ivx * k
    if k == 0:
        assert p.a == 0 and p.b == 0
        return 0
    c = int(math.ceil(float(p.mid)))
    while c - 1 >= p.b:
        c -= 1
    while c < p.a:
        c += 1
    assert (c - 1) < p.a and p.b <= c, f"ambiguous ceil at k={k}"
    return c

for label, gcut_iv, T_chk, S_chk in [
    ("Rung 3 (334/89)^(1/3)", mp.iv.log(mp.iv.mpf(334)/89) / (3 * ln3_iv), 4720, 577),
    ("PNP-C003 10552^(1/21)", mp.iv.log(mp.iv.mpf(10552)) / (21 * ln3_iv), 10006, 615),
    ("PNP-C003 padded (10010,620)", mp.iv.log(mp.iv.mpf(10552)) / (21 * ln3_iv), 10010, 620),
]:
    rcut_iv = 3 * gcut_iv - 1
    def tail_lb_iv(t):
        at = 2 * rcut_iv + mp.iv.mpf(1) / t
        return (iv_h3(at) + 1 - at - mp.iv.log(2 * t) / (2 * t * ln3_iv)) / 3
    if "Rung 3" in label:
        assert tail_lb_iv(1061).b < gcut_iv.a and tail_lb_iv(1062).a > gcut_iv.b
        print(f"  pure tail_lb Rung 3: 1061 < cut < 1062 CERTIFIED (iv)")
    elif T_chk == 10006:
        assert tail_lb_iv(2337).b < gcut_iv.a and tail_lb_iv(2338).a > gcut_iv.b
        print(f"  pure tail_lb C003:   2337 < cut < 2338 CERTIFIED (iv)")
    dt_iv = 3 * (gi_iv - gcut_iv)
    ds_iv = sing_iv - gcut_iv
    tstar_iv = 1 / (2 * dt_iv * ln3_iv)
    sstar_iv = 1 / (2 * ds_iv * ln3_iv)
    Ft = lambda t: dt_iv * t - mp.iv.log(2 * t) / (2 * ln3_iv) - c1_iv
    Fs = lambda s: ds_iv * s - mp.iv.log(2 * s) / (2 * ln3_iv) - c2_iv
    mt_lo = Ft(tstar_iv).a
    for t in range(100):
        lo_c = iv_ceil_eq(a1_iv, t)
        ft = mp.iv.log(mp.iv.mpf(math.comb(t, lo_c) * 3**(t - lo_c))) / ln3_iv - 3 * gcut_iv * t
        if ft.a < mt_lo: mt_lo = ft.a
    ms_lo = Fs(sstar_iv).a
    for s in range(50):
        lo_c = iv_ceil_eq(a2_iv, s)
        fs = mp.iv.log(mp.iv.mpf(math.comb(s, lo_c))) / ln3_iv - gcut_iv * s
        if fs.a < ms_lo: ms_lo = fs.a
    mT = float((Ft(T_chk).a + ms_lo).a)
    mS = float((mt_lo + Fs(S_chk).a).a)
    assert mT > 0 and mS > 0
    print(f"  box {label}: T={T_chk} (iv_margin={mT:+.6f}), S={S_chk} (iv_margin={mS:+.6f})")

# Exact LB spot checks
def LB(t, s, h):
    res = 3**(t + h)
    for w1 in range(t + 1):
        c1 = math.comb(t, w1) * 3**(t - w1)
        for w2 in range(max(0, 2*h + 1 - w1), s + 1):
            res += c1 * math.comb(s, w2)
    return res

def norrellProdBound(t, s):
    res = 3**(t + 1)
    for j in range(t + 1):
        for l in range(s + 1):
            if (t - j) + (s - l) >= 3:
                res += math.comb(t, j) * math.comb(s, l) * 3**j
    return res

for t in range(15):
    for s in range(15):
        assert LB(t, s, 1) == norrellProdBound(t, s)

assert LB(0,4,1) == 8 and LB(1,2,1) == 10 and LB(0,5,2) == 10
assert LB(2,2,1) == 36 and LB(3,1,1) == 92 and LB(7,0,1) == 10552
assert LB(22,0,4) == 3854040270871 and LB(25,1,5) == 319604967508481
assert LB(22,0,4)**76 < LB(25,1,5)**66
assert LB(390,0,79) * 89**390 <= 334**390
assert all(LB(391,0,h) * 89**391 > 334**391 for h in range(70, 90))
assert LB(359,1,73)**3 * 89**(3*359+1) <= 334**(3*359+1)
assert LB(77,7,18)**3 * 89**(3*77+7) <= 334**(3*77+7)
assert LB(82,7,19)**3 * 89**(3*82+7) <= 334**(3*82+7)
assert all(LB(77,8,h)**3 * 89**(3*77+8) > 334**(3*77+8) for h in range(10, 30))
print("  All exact LB spot checks, norrellProdBound match (0..14)^2, and boundary strictness PASSED.")

# Lean version
lv = subprocess.check_output(["lean", "--version"]).decode().strip()
print(f"\nLocal Lean version: {lv}")
print("ALL STAGE 1 INDEPENDENT SANITY CHECKS PASSED.")
