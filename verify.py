#!/usr/bin/env python3
"""Small-case checks for the note "Formula size of block compositions and the
positive-weight adversary bound of the inner function".

Standard library only. Exit code 0 means every check passed.

What this script does, and what it does not do:
  * It checks finite instances of the definitions, lemmas and examples of
    PROOF.md (tiny functions, tiny formulas, tiny projections), and the
    elementary arithmetic used in the proofs and remarks.
  * It does NOT prove Theorems K1, K2, A or A'. Those are proved on paper
    only; a passing run only means that no small counterexample was found
    in the ranges listed below.

Exact arithmetic (integers and fractions) is used everywhere except in
check 8, where inequalities involving logarithms are tested in floating
point with an explicit safety margin, as noted there.

    python3 verify.py          # about 10-30 seconds
    python3 verify.py --deep   # adds the exhaustive formula-size table for
                               # 4-variable functions (a few minutes)
"""

import itertools
import math
import random
import sys
import time
from fractions import Fraction

DEEP = "--deep" in sys.argv
FAILURES = []
U = 2  # the Kleene value "u"; 0 and 1 are themselves


def check(cond, msg):
    if not cond:
        FAILURES.append(msg)
        print("  FAIL:", msg)
    return cond


def section(title):
    print()
    print("== " + title)


# ---------------------------------------------------------------------------
# Boolean functions as truth tables: tt[x] for x in range(2**n); bit i of x is
# variable i. Block composition: variable (i, j) of f<>g is bit i*m + j.
# ---------------------------------------------------------------------------

def tt_of(n, fn):
    return tuple(fn(tuple((x >> i) & 1 for i in range(n))) for x in range(1 << n))


def tt_to_int(tt):
    return sum(1 << x for x, b in enumerate(tt) if b)


def compose(f, k, g, m):
    def fn(bits):
        ys = []
        for i in range(k):
            blk = bits[i * m:(i + 1) * m]
            ys.append(g[sum(b << j for j, b in enumerate(blk))])
        return f[sum(b << i for i, b in enumerate(ys))]
    return tt_of(k * m, fn)


def nonconstant_functions(n):
    out = []
    for code in range(1, (1 << (1 << n)) - 1):
        out.append(tuple((code >> x) & 1 for x in range(1 << n)))
    return out


def formula_sizes(n, bound):
    """Minimal number of literal leaves of a De Morgan formula, for all
    functions on n variables of size <= bound. Returns dict int-tt -> size.
    Constants get size 0. Functions absent from the dict have size > bound."""
    N = 1 << n
    full = (1 << N) - 1
    best = {0: 0, full: 0}
    levels = [[] for _ in range(bound + 1)]
    for i in range(n):
        t = sum(1 << x for x in range(N) if (x >> i) & 1)
        for lit in (t, full ^ t):
            if lit not in best:
                best[lit] = 1
                levels[1].append(lit)
    for s in range(2, bound + 1):
        new = set()
        for a in range(1, s // 2 + 1):
            for F in levels[a]:
                for G in levels[s - a]:
                    x = F & G
                    y = F | G
                    if x not in best:
                        new.add(x)
                    if y not in best:
                        new.add(y)
        for t in new:
            best[t] = s
        levels[s] = list(new)
    return best


def certificate_complexities(g, m):
    """(C_0(g), C_1(g)) by brute force."""
    best = {0: 0, 1: 0}
    for x in range(1 << m):
        val = g[x]
        need = m
        for size in range(0, m + 1):
            ok = False
            for S in itertools.combinations(range(m), size):
                good = True
                for z in range(1 << m):
                    if all(((z >> j) & 1) == ((x >> j) & 1) for j in S) and g[z] != val:
                        good = False
                        break
                if good:
                    ok = True
                    break
            if ok:
                need = size
                break
        best[val] = max(best[val], need)
    return best[0], best[1]


# ---------------------------------------------------------------------------
# Exact linear algebra
# ---------------------------------------------------------------------------

def is_psd(M):
    """Exact test that a symmetric rational matrix is positive semidefinite
    (symmetric Gaussian elimination; a zero pivot forces a zero row)."""
    A = [[Fraction(v) for v in row] for row in M]
    n = len(A)
    for p in range(n):
        piv = A[p][p]
        if piv < 0:
            return False
        if piv == 0:
            if any(A[p][q] != 0 for q in range(p, n)):
                return False
            continue
        for r in range(p + 1, n):
            if A[r][p] != 0:
                f = A[r][p] / piv
                for c in range(p, n):
                    A[r][c] -= f * A[p][c]
    return True


def matmul(A, B):
    n, l, m = len(A), len(B), len(B[0])
    out = [[0] * m for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        Oi = out[i]
        for t in range(l):
            a = Ai[t]
            if a:
                Bt = B[t]
                for j in range(m):
                    if Bt[j]:
                        Oi[j] += a * Bt[j]
    return out


def norm_sq_at_most(M, c):
    """Exact test of ||M||^2 <= c for a symmetric matrix M: c*I - M^2 is PSD."""
    M2 = matmul(M, M)
    n = len(M)
    return is_psd([[(c if i == j else 0) - M2[i][j] for j in range(n)] for i in range(n)])


def rayleigh(M, x):
    """||Mx||^2 / ||x||^2, exactly. A lower bound on ||M||^2."""
    Mx = [sum(Fraction(M[i][j]) * x[j] for j in range(len(x))) for i in range(len(M))]
    return sum(v * v for v in Mx) / sum(Fraction(v) * v for v in x)


# ---------------------------------------------------------------------------
# Positive adversary matrices (Section 2.4)
# ---------------------------------------------------------------------------

def edge_matrix(m, edges, weights=None):
    N = 1 << m
    G = [[0] * N for _ in range(N)]
    for t, (a, b) in enumerate(edges):
        w = 1 if weights is None else weights[t]
        G[a][b] = w
        G[b][a] = w
    return G


def part(G, m, j):
    N = len(G)
    return [[G[a][b] if ((a ^ b) >> j) & 1 else 0 for b in range(N)] for a in range(N)]


def check_witness(name, g, m, G, x, claim):
    """Check that G is a positive adversary matrix for g, that every part
    G o D_j has norm at most 1, and that ||G||^2 >= claim (Rayleigh with x).
    Conclusion: ADV_+(g)^2 >= claim."""
    N = 1 << m
    ok = True
    for a in range(N):
        for b in range(N):
            ok &= G[a][b] == G[b][a] and G[a][b] >= 0
            if g[a] == g[b]:
                ok &= G[a][b] == 0
    ok &= any(G[a][b] for a in range(N) for b in range(N))
    check(ok, name + ": not a positive adversary matrix")
    for j in range(m):
        check(norm_sq_at_most(part(G, m, j), 1), name + ": part %d has norm > 1" % j)
    r = rayleigh(G, x)
    check(r >= claim, name + ": Rayleigh quotient %s < %s" % (r, claim))
    return r


def point(bits):
    return sum(b << j for j, b in enumerate(bits))


def cube_witness(m):
    edges = [(a, a ^ (1 << j)) for a in range(1 << m) for j in range(m) if bin(a).count("1") % 2 == 1]
    return edge_matrix(m, edges)


def layer_witness(m, lo):
    """Cube edges between Hamming weights lo and lo+1."""
    edges = [(a, a ^ (1 << j)) for a in range(1 << m) if bin(a).count("1") == lo
             for j in range(m) if not (a >> j) & 1]
    return edge_matrix(m, edges)


def side_indicator(g, m, side):
    return [1 if g[a] == side else 0 for a in range(1 << m)]


def xor_fn(m):
    return tt_of(m, lambda b: sum(b) % 2)


def and_fn(m):
    return tt_of(m, lambda b: int(all(b)))


def maj_fn(m):
    return tt_of(m, lambda b: int(2 * sum(b) > m))


# ---------------------------------------------------------------------------
# Kleene's logic and hazard-free extensions (Section 2.2)
# ---------------------------------------------------------------------------

def completions(alpha):
    choices = [(0, 1) if a == U else (a,) for a in alpha]
    return itertools.product(*choices)


def hf_ext(tt, alpha):
    vals = {tt[point(c)] for c in completions(alpha)}
    return vals.pop() if len(vals) == 1 else U


# ---------------------------------------------------------------------------
# Random De Morgan formulas. A formula is ('lit', var, neg) or (op, A, B).
# ---------------------------------------------------------------------------

def random_formula(nvars, leaves, rng):
    if leaves == 1:
        return ("lit", rng.randrange(nvars), rng.randrange(2))
    a = rng.randint(1, leaves - 1)
    return (rng.choice("&|"), random_formula(nvars, a, rng), random_formula(nvars, leaves - a, rng))


def f_leaves(F):
    return 1 if F[0] == "lit" else f_leaves(F[1]) + f_leaves(F[2])


def f_depth(F):
    return 0 if F[0] == "lit" else 1 + max(f_depth(F[1]), f_depth(F[2]))


def f_eval_points(F, points):
    """Values of F at a list of Boolean points (tuples), as a tuple."""
    if F[0] == "lit":
        return tuple(p[F[1]] ^ F[2] for p in points)
    A = f_eval_points(F[1], points)
    B = f_eval_points(F[2], points)
    if F[0] == "&":
        return tuple(x & y for x, y in zip(A, B))
    return tuple(x | y for x, y in zip(A, B))


def f_tt(F, n):
    pts = [tuple((x >> i) & 1 for i in range(n)) for x in range(1 << n)]
    return f_eval_points(F, pts)


def subformulas(F):
    out = [F]
    if F[0] != "lit":
        out += subformulas(F[1]) + subformulas(F[2])
    return out


def gates(F):
    return [G for G in subformulas(F) if G[0] != "lit"]


def substitute(Ff, k, Fg, m):
    """Formula for f<>g from formulas for f (k vars) and g (m vars)."""
    def neg(F):
        if F[0] == "lit":
            return ("lit", F[1], 1 - F[2])
        return ("|" if F[0] == "&" else "&", neg(F[1]), neg(F[2]))

    def shift(F, i):
        if F[0] == "lit":
            return ("lit", F[1] + i * m, F[2])
        return (F[0], shift(F[1], i), shift(F[2], i))

    def go(F):
        if F[0] == "lit":
            G = shift(Fg, F[1])
            return neg(G) if F[2] else G
        return (F[0], go(F[1]), go(F[2]))
    return go(Ff)


# ---------------------------------------------------------------------------
# The checks
# ---------------------------------------------------------------------------

def check_formula_sizes():
    section("1. Formula sizes of small functions (exhaustive search over formulas)")
    L2 = formula_sizes(2, 4)
    L3 = formula_sizes(3, 10)
    for tt in nonconstant_functions(2):
        check(tt_to_int(tt) in L2, "a 2-variable function has size > 4")
    sizes2 = sorted(set(L2[tt_to_int(t)] for t in nonconstant_functions(2)))
    print("  sizes of non-constant 2-variable functions:", sizes2)
    check(sizes2 == [1, 2, 4], "2-variable sizes")
    check(L2[tt_to_int(xor_fn(2))] == 4, "L(XOR_2) = 4")
    examples = {
        "AND_3": and_fn(3),
        "Maj_3": maj_fn(3),
        "x1 & (x2 | x3)": tt_of(3, lambda b: b[0] & (b[1] | b[2])),
        "XOR_3": xor_fn(3),
    }
    for name, tt in examples.items():
        print("  L(%s) = %s" % (name, L3.get(tt_to_int(tt), "> 10")))
    check(L3[tt_to_int(maj_fn(3))] == 5, "L(Maj_3) = 5")
    check(L3[tt_to_int(examples["x1 & (x2 | x3)"])] == 3, "L(x1 & (x2|x3)) = 3")
    return L2, L3


def check_adversary_values(L3):
    section("2. Positive adversary bounds: exact witnesses and upper bounds (Fact 2.6, Cor. 4.2, Sec. 5.2)")
    # XOR_m: cube adjacency, ADV_+ = m.
    for m in range(1, 5):
        g = xor_fn(m)
        lb = check_witness("XOR_%d" % m, g, m, cube_witness(m), side_indicator(g, m, 1), m * m)
        c0, c1 = certificate_complexities(g, m)
        check(c0 * c1 == m * m, "C0*C1 for XOR_%d" % m)
        print("  XOR_%d: %s <= ADV_+^2 <= C0*C1 = %d" % (m, lb, c0 * c1))
    # AND_m: star, ADV_+^2 = m.
    for m in range(1, 6):
        g = and_fn(m)
        top = (1 << m) - 1
        G = edge_matrix(m, [(top, top ^ (1 << j)) for j in range(m)])
        lb = check_witness("AND_%d" % m, g, m, G, side_indicator(g, m, 1), m)
        c0, c1 = certificate_complexities(g, m)
        check(lb == c0 * c1 == m, "ADV_+(AND_%d)^2 = %d" % (m, m))
    print("  AND_m, m = 1..5: ADV_+^2 = m (witness = upper bound C0*C1)")
    # Maj_m: layers floor(m/2), floor(m/2)+1; ADV_+^2 = (floor(m/2)+1)*ceil(m/2).
    for m in range(1, 8):
        g = maj_fn(m)
        th = m // 2 + 1
        val = th * (m - th + 1)
        check(val == (m // 2 + 1) * ((m + 1) // 2), "Maj formula identity m=%d" % m)
        layer = [1 if bin(a).count("1") == th else 0 for a in range(1 << m)]
        lb = check_witness("Maj_%d" % m, g, m, layer_witness(m, th - 1), layer, val)
        c0, c1 = certificate_complexities(g, m)
        check(lb == val == c0 * c1, "ADV_+(Maj_%d)^2 = %d" % (m, val))
    print("  Maj_m, m = 1..7: ADV_+^2 = (floor(m/2)+1)*ceil(m/2) (witness = C0*C1); ADV_+(Maj_3) = 2")
    # h_s = AND_s(x) OR OR_s(y): ADV_+^2 >= 2s with the matrix of Proposition 5.2.
    for s in (2, 3):
        m = 2 * s
        g = tt_of(m, lambda b: int(all(b[:s]) or any(b[s:])))
        ones_x = (1 << s) - 1
        edges = []
        for i in range(s):
            bi = ones_x ^ (1 << i)
            edges.append((ones_x, bi))
            for j in range(s):
                edges.append((bi | (1 << (s + j)), bi))
        x = [1 if (a & ((1 << s) - 1)) != ones_x and (a >> s) == 0 and bin(a & ones_x).count("1") == s - 1
             else 0 for a in range(1 << m)]
        lb = check_witness("h_%d" % s, g, m, edge_matrix(m, edges), x, 2 * s)
        print("  h_%d: ADV_+^2 >= %s (= 2s; L(h_s) = 2s since h_s is read-once)" % (s, lb))
    # x1 & (x2 | x3): ADV_+^2 >= 3 = L.
    g = tt_of(3, lambda b: b[0] & (b[1] | b[2]))
    P = lambda *bits: point(bits)
    edges = [(P(1, 1, 0), P(1, 0, 0)), (P(1, 0, 1), P(1, 0, 0)), (P(1, 1, 0), P(0, 1, 0)),
             (P(1, 0, 1), P(0, 0, 1)), (P(1, 1, 1), P(0, 1, 1))]
    x = [0] * 8
    x[P(1, 1, 0)] = x[P(1, 0, 1)] = 1
    lb = check_witness("x1&(x2|x3)", g, 3, edge_matrix(3, edges), x, 3)
    check(lb == 3 == L3[tt_to_int(g)], "ADV_+^2 = L = 3 for x1 & (x2 | x3)")
    print("  x1 & (x2 | x3): ADV_+^2 = 3 = L")
    # Exact1_3: ADV_+^2 >= 7.
    g = tt_of(3, lambda b: int(sum(b) == 1))
    edges = [(a, a ^ (1 << j)) for a in range(8) if bin(a).count("1") == 1 for j in range(3)]
    lb = check_witness("Exact1_3", g, 3, edge_matrix(3, edges), side_indicator(g, 3, 1), 7)
    print("  Exact1_3: ADV_+^2 >= %s" % lb)
    print("  (Adv_s values of Section 5.2 are not recomputed here.)")


def check_gate_charge(rng, trials):
    section("3. Lemma 4.1 (gate charge ||M_h||^2 <= s_h), exact, random formulas")
    cases = [("XOR_2", 2, 2, cube_witness(2), xor_fn(2)),
             ("AND_2", 2, 2, edge_matrix(2, [(3, 2), (3, 1)]), and_fn(2)),
             ("Maj_3", 2, 3, layer_witness(3, 1), maj_fn(3))]
    total = 0
    for name, k, m, G, g in cases:
        n = k * m
        N = 1 << n
        # W(x, z) = G(x_i, z_i) if x, z differ exactly in block i.
        W = [[0] * N for _ in range(N)]
        mask = (1 << m) - 1
        for x in range(N):
            for z in range(N):
                diff = [i for i in range(k) if ((x >> (i * m)) & mask) != ((z >> (i * m)) & mask)]
                if len(diff) == 1:
                    i = diff[0]
                    W[x][z] = G[(x >> (i * m)) & mask][(z >> (i * m)) & mask]
        reps = trials if n <= 4 else max(2, trials // 4)
        for _ in range(reps):
            F = random_formula(n, rng.randint(2, 7), rng)
            for h in subformulas(F):
                t = f_tt(h, n)
                Mh = [[W[x][z] if t[x] != t[z] else 0 for z in range(N)] for x in range(N)]
                check(norm_sq_at_most(Mh, f_leaves(h)), "gate charge fails (%s)" % name)
                total += 1
    print("  %d subformulas checked (k=2; inner XOR_2, AND_2, Maj_3); no violation" % total)


def check_projection_commutes():
    section("4. Lemma 4.4 (projection along pairs with different g-values commutes with the hazard-free extension)")
    count = 0
    for k, m in ((2, 2), (2, 3)):
        if m == 2:
            fs, gs = nonconstant_functions(k), nonconstant_functions(m)
        else:
            fs = [and_fn(2), xor_fn(2)]
            gs = [maj_fn(3), tt_of(3, lambda b: b[0] & (b[1] | b[2]))]
        for g in gs:
            pairs = [(a, b) for a in range(1 << m) for b in range(1 << m) if g[a] != g[b]]
            for f in fs:
                fg = compose(f, k, g, m)
                for choice in itertools.product(pairs, repeat=k):
                    c = [g[a] for a, _ in choice]
                    for y in itertools.product((0, 1, U), repeat=k):
                        alpha = []
                        for i, (a, b) in enumerate(choice):
                            for j in range(m):
                                aj, bj = (a >> j) & 1, (b >> j) & 1
                                if aj == bj:
                                    alpha.append(aj)
                                elif y[i] == U:
                                    alpha.append(U)
                                else:
                                    alpha.append(aj if y[i] == 0 else bj)
                        lhs = hf_ext(fg, alpha)
                        yc = [U if y[i] == U else y[i] ^ c[i] for i in range(k)]
                        rhs = hf_ext(f, yc)
                        check(lhs == rhs, "projection does not commute")
                        count += 1
    print("  %d (f, g, pairs, y) instances, k = 2: all f, g for m = 2; f in {AND_2, XOR_2}, g in {Maj_3, x1&(x2|x3)} for m = 3; no violation" % count)
    # The negative example after Lemma 4.4: XOR_2 and the equal-value pair 01, 10.
    g = xor_fn(2)
    alpha = [U, U]  # block 01 / 10 projected with y = u: both coordinates become u
    check(hf_ext(g, alpha) == U, "XOR_2 at (u, u) should be u")
    print("  equal-value pair (01, 10) for XOR_2: projected value at y = u is u while g is constant 1 on the pair: as stated")


def biregular_cases():
    """Inner functions with 0/1 adversary matrices that are biregular graphs.
    Then the Perron vector is constant on each side, lambda^2 = d_1 * d_0, and
    the edge distribution nu of Section 4.2 is uniform on ordered edges."""
    out = []
    for name, m, G, g in (("XOR_2", 2, cube_witness(2), xor_fn(2)),
                          ("AND_2", 2, edge_matrix(2, [(3, 2), (3, 1)]), and_fn(2)),
                          ("Maj_3", 3, layer_witness(3, 1), maj_fn(3))):
        N = 1 << m
        degs = {}
        for a in range(N):
            d = sum(1 for b in range(N) if G[a][b])
            if d:
                degs.setdefault(g[a], set()).add(d)
        assert all(len(v) == 1 for v in degs.values())
        lam2 = degs[0].pop() * degs[1].pop()
        edges = [(a, b) for a in range(N) for b in range(N) if G[a][b]]
        out.append((name, m, g, edges, lam2))
    return out


def sqrt_le(lhs, rhs_sq):
    """Exact test lhs <= sqrt(rhs_sq) for rationals."""
    return lhs <= 0 or lhs * lhs <= rhs_sq


def check_theorem_A_prime(rng, trials):
    section("5. Lemmas 4.5, 4.6 and Theorem A' (exact expectations over the projection)")
    nreal = 0
    nform = 0
    for name, m, g, edges, lam2 in biregular_cases():
        for k in (2, 3):
            n = k * m
            if n > 9:
                continue
            p_edge = Fraction(1, len(edges))
            reals = list(itertools.product(edges, repeat=k))
            ys = [tuple((y >> i) & 1 for i in range(k)) for y in range(1 << k)]
            for _ in range(trials):
                F = random_formula(n, rng.randint(2, 9), rng)
                s, d = f_leaves(F), f_depth(F)
                gate_list = gates(F)
                exp_size = Fraction(0)
                p_lit_root = Fraction(0)
                p_birth = [Fraction(0)] * len(gate_list)
                for real in reals:
                    pts = []
                    for y in ys:
                        bits = []
                        for i, (a, b) in enumerate(real):
                            blk = a if y[i] == 0 else b
                            bits += [(blk >> j) & 1 for j in range(m)]
                        pts.append(tuple(bits))
                    memo = {}

                    def proj(H):
                        key = id(H)
                        if key not in memo:
                            memo[key] = f_eval_points(H, pts)
                        return memo[key]

                    def kind(t):
                        if len(set(t)) == 1:
                            return ("const", None)
                        for i in range(k):
                            col = tuple(y[i] for y in ys)
                            if t == col or t == tuple(1 - v for v in col):
                                return ("lit", i)
                        return ("complex", None)

                    def size_G(H):
                        kd, _ = kind(proj(H))
                        if kd == "const":
                            return 0
                        if kd == "lit":
                            return 1
                        return sum(size_G(C) for C in (H[1], H[2]))

                    sz = size_G(F)
                    births = 0
                    for gi, H in enumerate(gate_list):
                        ka, ia = kind(proj(H[1]))
                        kb, ib = kind(proj(H[2]))
                        if ka == kb == "lit" and ia != ib:
                            births += 1
                            p_birth[gi] += p_edge ** k
                    lit_root = kind(proj(F))[0] == "lit"
                    # Lemma 4.6(c), per realisation.
                    check(sz <= (d + 1) * births + (1 if lit_root else 0), "Lemma 4.6(c) fails")
                    exp_size += p_edge ** k * sz
                    if lit_root:
                        p_lit_root += p_edge ** k
                    nreal += 1
                # Lemma 4.5(b): Pr[birth(A,B)] <= sqrt(s_A s_B)/lambda^2.
                for gi, H in enumerate(gate_list):
                    sa, sb = f_leaves(H[1]), f_leaves(H[2])
                    check(p_birth[gi] * p_birth[gi] * lam2 * lam2 <= sa * sb, "Lemma 4.5(b) fails")
                # Lemma 4.5(a) at the root: Pr[literal] <= sqrt(s)/lambda.
                check(p_lit_root * p_lit_root * lam2 <= s, "Lemma 4.5(a) fails")
                # Theorem A': E[s(G)] <= d(d+1)s/(2 lambda^2) + sqrt(s)/lambda.
                lhs = exp_size - Fraction(d * (d + 1) * s, 2 * lam2)
                check(sqrt_le(lhs, Fraction(s, lam2)), "Theorem A' fails")
                nform += 1
    print("  %d formulas, %d realisations (inner XOR_2, AND_2, Maj_3; k = 2, 3): no violation" % (nform, nreal))


def check_theorem_A_on_compositions(L2, rng):
    section("6. Theorem A on formulas that compute f<>g (substituted formulas)")
    count = 0
    for name, m, g, edges, lam2 in biregular_cases():
        Fg = {"XOR_2": ("|", ("&", ("lit", 0, 0), ("lit", 1, 1)), ("&", ("lit", 0, 1), ("lit", 1, 0))),
              "AND_2": ("&", ("lit", 0, 0), ("lit", 1, 0)),
              "Maj_3": ("|", ("&", ("lit", 0, 0), ("|", ("lit", 1, 0), ("lit", 2, 0))),
                        ("&", ("lit", 1, 0), ("lit", 2, 0)))}[name]
        check(f_tt(Fg, m) == g, "inner formula for " + name)
        k = 2
        Ffs = [("&", ("lit", 0, 0), ("lit", 1, 0)), ("|", ("lit", 0, 1), ("lit", 1, 0)),
               ("|", ("&", ("lit", 0, 0), ("lit", 1, 1)), ("&", ("lit", 0, 1), ("lit", 1, 0)))]
        for Ff in Ffs:
            f = f_tt(Ff, k)
            Lf = L2[tt_to_int(f)]
            F = substitute(Ff, k, Fg, m)
            check(f_tt(F, k * m) == compose(f, k, g, m), "substituted formula")
            s, d = f_leaves(F), f_depth(F)
            check(Fraction(Lf) <= Fraction(d * (d + 1) * s, 2 * lam2), "Theorem A fails")
            count += 1
    print("  %d (f, g) pairs, k = 2: L(f) <= d(d+1)s/(2 lambda^2) holds" % count)
    # Section 6(vii): f = g = Maj_3, 25 leaves, depth 6: 5 <= 6*7*25/8 = 131.25.
    check(Fraction(6 * 7 * 25, 2 * 4) == Fraction(13125, 100), "6(vii) arithmetic")


def khrapchenko(tt, n):
    ones = [x for x in range(1 << n) if tt[x]]
    zeros = [x for x in range(1 << n) if not tt[x]]
    E = sum(1 for x in ones for j in range(n) if not tt[x ^ (1 << j)])
    return Fraction(E * E, len(ones) * len(zeros))


def check_k2_m2(L2):
    section("7. All 14 x 14 pairs with k = m = 2: L(f) * ADV_+(g)^2 <= L(f<>g) (no loss factor)")
    adv2 = {}
    for g in nonconstant_functions(2):
        c0, c1 = certificate_complexities(g, 2)
        Lg = L2[tt_to_int(g)]
        # Lower witnesses: literal 1, AND-type 2 (star), XOR-type 4 (cube); upper C0*C1.
        lower = {1: 1, 2: 2, 4: 4}[Lg]
        check(lower == c0 * c1, "ADV_+^2 not determined for a 2-variable function")
        adv2[g] = lower
    bound = 15 if DEEP else 8
    t0 = time.time()
    L4 = formula_sizes(4, bound)
    print("  formula sizes of 4-variable functions computed up to %d leaves (%.1f s)" % (bound, time.time() - t0))
    worst = Fraction(0)
    via_khr = 0
    for f in nonconstant_functions(2):
        Lf = L2[tt_to_int(f)]
        for g in nonconstant_functions(2):
            target = Lf * adv2[g]
            h = compose(f, 2, g, 2)
            key = tt_to_int(h)
            if key in L4:
                Lh = L4[key]
                check(target <= Lh, "k=m=2 pair violates the loss-free inequality")
                worst = max(worst, Fraction(target, Lh))
            elif bound >= target - 1:
                worst = max(worst, Fraction(target, bound + 1))
            else:
                # Not reached by the search: certify via Khrapchenko's bound.
                kb = khrapchenko(h, 4)
                check(kb >= target, "Khrapchenko bound too small")
                via_khr += 1
    print("  max of L(f)*ADV_+(g)^2 / L(f<>g) over the 196 pairs: %s" % worst
          + ("" if DEEP else "  (%d pairs certified by Khrapchenko's bound; exact sizes with --deep)" % via_khr))
    check(worst <= 1, "ratio exceeds 1")
    if DEEP:
        check(tt_to_int(xor_fn(4)) not in L4, "L(XOR_4) <= 15?")
        print("  L(XOR_4) >= 16 confirmed by exhaustive search")


def check_arithmetic():
    section("8. Arithmetic in the statements and remarks")
    # Remark 3.2: 2 <= 1*2*2/2 = 2 (equality).
    check(Fraction(1 * 2 * 2, 2) == 2, "Remark 3.2")
    # Section 6(ii): without the factor d(d+1) Theorem A would read 4 <= 2 at k=2, m=1 (XOR_2).
    check(Fraction(4, 2 * 1) == 2 and not 4 <= 2, "6(ii)")
    # Section 5.1 finite instance: N=32, k=16, q=1/17, s=1024, d=10.
    q = Fraction(1, 32 - 16 + 1)
    s, d = 1024, 10
    rhs_rational = Fraction(d * (d + 1) * s, 2) * q * q
    check(rhs_rational == Fraction(56320, 289), "5.1 rational part")
    rhs = rhs_rational + 32 * q  # sqrt(1024) = 32
    check(rhs == Fraction(56864, 289), "5.1 right side = 56864/289")
    check(rhs < 256 == 16 * 16, "5.1: 56864/289 < 256 = L(XOR_16)")
    check(khrapchenko(xor_fn(4), 4) == 16, "Khrapchenko for XOR_4")
    print("  Remark 3.2, Section 6(ii), 6(vii), and the Section 5.1 instance (56864/289 = %.4f < 256): ok"
          % float(rhs))
    # Lemma 2.5, Step 3: 3 + 3 ln2 w^2 2^w <= 2^(3w) for real w >= 1 (float grid, margin 1e-9).
    worst = min(2 ** (3 * w) - (3 + 3 * math.log(2) * w * w * 2 ** w)
                for w in [1 + i / 1000 for i in range(20001)])
    check(worst > 1e-9, "Lemma 2.5 Step 3")
    # h(1) = 2.5 - 3 ln 2 > 0.
    check(2.5 - 3 * math.log(2) > 0.4, "h(1) > 0")
    # Section 8(a): log2(2 k 3^k m^2) <= 2.6 (k + log2(m+1)), and 1.62^2 >= 2.6.
    viol = 0
    for kk in range(1, 301):
        for e in range(0, 41):
            for mm in {1, 2, 3, 2 ** e, 2 ** e + 1, max(1, 2 ** e - 1)}:
                lhs = 1 + math.log2(kk) + kk * math.log2(3) + 2 * math.log2(mm)
                if lhs > 2.6 * (kk + math.log2(mm + 1)) + 1e-12:
                    viol += 1
    check(viol == 0, "Section 8(a) inequality")
    check(Fraction(162, 100) ** 2 >= Fraction(26, 10), "1.62^2 >= 2.6")
    # The step from T <= S 2^{C sqrt log(S+1)} to S >= T / 2^{C sqrt log(T+1)} (C = 9), integers.
    C = 9
    bad = 0
    for S in range(1, 400):
        for T in range(1, 3000, 7):
            if T <= S * 2 ** (C * math.sqrt(math.log2(S + 1))) and not S >= T / 2 ** (C * math.sqrt(math.log2(T + 1))):
                bad += 1
    check(bad == 0, "final step of Section 4.6")
    print("  Lemma 2.5 Step 3 (grid w in [1, 21]), Section 8(a) (k <= 300, m <= 2^40), final step of 4.6: ok")


def main():
    t0 = time.time()
    rng = random.Random(20261208)
    print("verify.py: small-case checks (not a proof of the theorems)%s" % (" [--deep]" if DEEP else ""))
    L2, L3 = check_formula_sizes()
    check_adversary_values(L3)
    check_gate_charge(rng, 60 if DEEP else 16)
    check_projection_commutes()
    check_theorem_A_prime(rng, 60 if DEEP else 12)
    check_theorem_A_on_compositions(L2, rng)
    check_k2_m2(L2)
    check_arithmetic()
    print()
    print("elapsed %.1f s" % (time.time() - t0))
    if FAILURES:
        print("FAILED: %d check(s)" % len(FAILURES))
        sys.exit(1)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
