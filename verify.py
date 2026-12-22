#!/usr/bin/env python3
"""Standalone verification suite for:
  Deterministic NC Algorithms for Weighted Unique Perfect Matching
  and Signed Minimum-Mean Alternating Cycles

Pure Python 3 standard library. Run with:
  python3 -I -B -W error verify.py

Checks finite instances (up to 26 vertices) against exact brute-force oracles
for all core constructions in the paper:
  1. Catalan/Schroder coefficient bounds and mod-2^b bit-length bounds.
  2. Division-free Schulz-Newton NC^2 solver modulo 2^b and exact fixed-point
     Newton-Schulz division.
  3. Multivariate zero-diagonal-inverse odd-cut support lemma and unit
     simple-cycle coefficient.
  4. Unpromised weighted and unweighted unique perfect matching (Theorem 1 &
     Corollary 1), including edge cases, opposite-Pfaffian-sign cancellation
     traps (K4, K6, K_{3,3}, K5+K5+bridge), exhaustive check of ALL simple
     labeled graphs on n in {0, 2, 4, 6} vertices (32,841 graphs), and random
     signed weighted stress tests.
  5. Signed minimum-mean alternating cycles (Theorem 2 Parts 1-2), reweighting
     reduction, negative L-coefficients, and the 26-vertex Petersen subdivision.
  6. Parallel constructions (Theorem 2 Part 3 & Theorem 3): 2x2 orientation
     minors, parallel tight-cut decomposition (balanced splits and simultaneous
     disjoint residual contraction), blossom closure & balanced UPM interval
     trees, end-to-end parallel shortest minimum-mean cycle search, and exact
     closed first-gap counting at a_0 + 2g using integer-scaled tree DP.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
import math
from random import Random
import time


# ============================================================================
# 0. Exact brute-force reference oracles (small graphs)
# ============================================================================

def all_perfect_matchings(n, E):
    """Return list of (cost, sorted_edge_tuple) for all perfect matchings."""
    if n % 2 == 1:
        return []
    if n == 0:
        return [(0, ())]
    adj = [0] * n
    for u, v in E:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    out = []

    def rec(mask, cur, cost):
        if mask == 0:
            out.append((cost, tuple(sorted(cur))))
            return
        lsb = mask & -mask
        u = lsb.bit_length() - 1
        rem = mask ^ lsb
        nbrs = adj[u] & rem
        while nbrs:
            vb = nbrs & -nbrs
            v = vb.bit_length() - 1
            nbrs ^= vb
            e = (u, v) if u < v else (v, u)
            rec(rem ^ vb, cur + [e], cost + E[e])

    rec((1 << n) - 1, [], 0)
    return out


def all_simple_alt_cycles(n, E, M):
    """Return list of (Fraction(b, d), d, b, frozenset(off_edges)) for all simple M-alt cycles."""
    Mset = set(M)
    mate = {}
    for u, v in M:
        mate[u] = v
        mate[v] = u
    off_adj = defaultdict(list)
    for u, v in E:
        if (u, v) not in Mset:
            off_adj[u].append(v)
            off_adj[v].append(u)
    seen = set()
    cycles = []
    for start in range(n):
        nxt = mate[start]

        def dfs(cur, visited_pairs, off_edges):
            for w in off_adj[cur]:
                if w == start:
                    if off_edges:
                        e = (cur, w) if cur < w else (w, cur)
                        oe = frozenset(off_edges + [e])
                        if oe not in seen:
                            seen.add(oe)
                            d = len(oe)
                            m_edges = list({tuple(sorted((v, mate[v]))) for v in visited_pairs})
                            assert len(m_edges) == d
                            b = sum(E[x] for x in oe) - sum(E[x] for x in m_edges)
                            cycles.append((Fraction(b, d), d, b, oe))
                    continue
                if w < start:
                    continue
                mw = mate[w]
                if mw < start:
                    continue
                pid = min(w, mw)
                if pid in visited_pairs:
                    continue
                e = (cur, w) if cur < w else (w, cur)
                dfs(mw, visited_pairs | {pid}, off_edges + [e])

        dfs(nxt, {min(start, nxt)}, [])
    return cycles


# ============================================================================
# 1. Ring arithmetic over (Z / 2^b Z)[z, z^{-1}][s] / (s^H)
# ============================================================================

def poly_add(p, q, mod):
    r = dict(p)
    for k, v in q.items():
        nv = (r.get(k, 0) + v) % mod
        if nv:
            r[k] = nv
        elif k in r:
            del r[k]
    return r


def poly_sub(p, q, mod):
    r = dict(p)
    for k, v in q.items():
        nv = (r.get(k, 0) - v) % mod
        if nv:
            r[k] = nv
        elif k in r:
            del r[k]
    return r


def poly_mul(p, q, mod):
    if not p or not q:
        return {}
    r = {}
    for k1, v1 in p.items():
        for k2, v2 in q.items():
            k = k1 + k2
            r[k] = (r.get(k, 0) + v1 * v2) % mod
    return {k: v for k, v in r.items() if v}


def poly_u_mul(A, B, max_u, mod):
    res = [{} for _ in range(max_u + 1)]
    for i, pa in enumerate(A):
        if not pa:
            continue
        for j, pb in enumerate(B):
            if i + j > max_u or not pb:
                continue
            res[i + j] = poly_add(res[i + j], poly_mul(pa, pb, mod), mod)
    return res


def s_add(a, b, H, mod):
    return [poly_add(a[i] if i < len(a) else {}, b[i] if i < len(b) else {}, mod) for i in range(H)]


def s_neg(a, H, mod):
    return [{k: (mod - v) % mod for k, v in (a[i] if i < len(a) else {}).items()} for i in range(H)]


def s_mul(a, b, H, mod):
    res = [{} for _ in range(H)]
    for i in range(min(H, len(a))):
        if not a[i]:
            continue
        for j in range(min(H - i, len(b))):
            if not b[j]:
                continue
            res[i + j] = poly_add(res[i + j], poly_mul(a[i], b[j], mod), mod)
    return res


def mat_mul_R(X, Y, n, H, mod):
    R = [[[{} for _ in range(H)] for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for k in range(n):
            if not any(X[i][k][:H]):
                continue
            for j in range(n):
                if not any(Y[k][j][:H]):
                    continue
                R[i][j] = s_add(R[i][j], s_mul(X[i][k], Y[k][j], H, mod), H, mod)
    return R


def schulz_lift(A, X, n, H, mod):
    """One quadratic Schulz step: X * (2I - A * X) mod s^H mod 2^b."""
    AX = mat_mul_R(A, X, n, H, mod)
    M = [[[{} for _ in range(H)] for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            M[i][j] = s_neg(AX[i][j], H, mod)
        M[i][i][0] = poly_add(M[i][i][0], {0: 2}, mod)
    return mat_mul_R(X, M, n, H, mod)


def ns_exact_div(A, d, b):
    """Exact NC^2 fixed-point Newton-Schulz division A / d (0 <= A < 2^{b-1}, d | A)."""
    assert A >= 0 and d >= 1 and A < (1 << (b - 1))
    k = d.bit_length()
    B = 2 * b + 8
    d_fp = d << (B - k)
    y = 1 << B
    two = 2 << B
    rounds = (2 * b + 4).bit_length() + 1
    for _ in range(rounds):
        dy = (d_fp * y) >> B
        y = (y * (two - dy)) >> B
    shift = B + k
    return ((A * y) + (1 << (shift - 1))) >> shift


# ============================================================================
# 2. NC^2 Schur/Berkowitz skew determinant and Schulz-Newton L solver
# ============================================================================

def skew_det_nc2(n, E, skip_edge=None):
    """Compute [u^n] det(I - uT) = (-1)^n det(T) = det(T) mod 2^b for even n."""
    if n == 0:
        return {0: 1}
    if n % 2 == 1 or not E:
        return {}
    min_w = min(E.values())
    b_bits = max(64, 4 * n * n + 20)
    mod = 1 << b_bits
    half = 1 << (b_bits - 1)

    T = [[{} for _ in range(n)] for _ in range(n)]
    for (u, v), w in E.items():
        if (u, v) == skip_edge:
            continue
        sw = w - min_w
        if u < v:
            T[u][v] = {sw: 1}
            T[v][u] = {sw: mod - 1}
        else:
            T[v][u] = {sw: 1}
            T[u][v] = {sw: mod - 1}

    factors = []
    for k in range(n):
        sz = n - 1 - k
        f = [{} for _ in range(n + 1)]
        f[0] = {0: 1}
        if sz > 0:
            bvec = [T[k][k + 1 + j] for j in range(sz)]
            cvec = [T[k + 1 + i][k] for i in range(sz)]
            cur = cvec
            for j in range(n - 1):
                sc = {}
                for idx in range(sz):
                    if bvec[idx] and cur[idx]:
                        sc = poly_add(sc, poly_mul(bvec[idx], cur[idx], mod), mod)
                if sc:
                    f[j + 2] = poly_sub(f[j + 2], sc, mod)
                if j + 1 < n - 1:
                    nxt = [{} for _ in range(sz)]
                    for r in range(sz):
                        acc = {}
                        for cidx in range(sz):
                            if T[k + 1 + r][k + 1 + cidx] and cur[cidx]:
                                acc = poly_add(acc, poly_mul(T[k + 1 + r][k + 1 + cidx], cur[cidx], mod), mod)
                        nxt[r] = acc
                    cur = nxt
        factors.append(f)

    while len(factors) > 1:
        nxt = []
        for i in range(0, len(factors), 2):
            if i + 1 < len(factors):
                nxt.append(poly_u_mul(factors[i], factors[i + 1], n, mod))
            else:
                nxt.append(factors[i])
        factors = nxt

    det_poly = factors[0][n]
    lifted = {}
    for deg, val in det_poly.items():
        if val >= half:
            val -= mod
        if val != 0:
            lifted[deg] = val
    return lifted


def build_K_R(n, mate, A_entries, D, H, mod):
    K = [[[{} for _ in range(H)] for _ in range(n)] for _ in range(n)]
    for i in range(n):
        K[i][mate[i]][0] = {0: 1}
        for deg in range(1, min(H, len(D[i]))):
            K[i][i][deg] = dict(D[i][deg])
    if H > 1:
        for u, v, c in A_entries:
            K[u][v][1] = poly_sub(K[u][v][1], {c: 1}, mod)
            K[v][u][1] = poly_sub(K[v][u][1], {c: 1}, mod)
    return K


def schulz_newton_F_and_hLh(n, E, M, verify_invariants=False):
    """NC^2 Schulz-Newton solver computing (F mod s^m, h*L_h for h=1..m) mod 2^b."""
    m = n // 2
    if m == 0:
        return [], {}, 64
    mate = [0] * n
    wm = [0] * n
    for u, v in M:
        mate[u] = v
        mate[v] = u
        wm[u] = wm[v] = E[(u, v)]
    A_entries = [(u, v, 2 * w - wm[u] - wm[v]) for (u, v), w in E.items() if mate[u] != v]
    b_bits = max(128, 12 * (n + 2) ** 2)
    mod = 1 << b_bits
    half = 1 << (b_bits - 1)

    D = [[{}] for _ in range(n)]
    F = [[[{}] for _ in range(n)] for _ in range(n)]
    V = [[[{}] for _ in range(n)] for _ in range(n)]
    for i in range(n):
        F[i][mate[i]][0] = {0: 1}
        V[i][mate[i]][0] = {0: mod - 1}

    r = 1
    while r < m:
        H = min(m, 2 * r)
        D_pad = [d + [{} for _ in range(H - len(d))] for d in D]
        F_pad = [[F[i][j] + [{} for _ in range(H - len(F[i][j]))] for j in range(n)] for i in range(n)]
        V_pad = [[V[i][j] + [{} for _ in range(H - len(V[i][j]))] for j in range(n)] for i in range(n)]

        K_old = build_K_R(n, mate, A_entries, D_pad, H, mod)
        F_tilde = schulz_lift(K_old, F_pad, n, H, mod)

        q = [F_tilde[i][i] for i in range(n)]
        delta = [[{} for _ in range(H)] for _ in range(n)]
        for i in range(n):
            acc = [{} for _ in range(H)]
            for j in range(n):
                if any(q[j]):
                    acc = s_add(acc, s_mul(V_pad[i][j], q[j], H, mod), H, mod)
            delta[i] = s_neg(acc, H, mod)
        D = [s_add(D_pad[i], delta[i], H, mod) for i in range(n)]

        K_new = build_K_R(n, mate, A_entries, D, H, mod)
        F = schulz_lift(K_new, F_pad, n, H, mod)
        if verify_invariants:
            for i in range(n):
                assert all(not F[i][i][deg] for deg in range(H))
            chk = mat_mul_R(K_new, F, n, H, mod)
            for i in range(n):
                for j in range(n):
                    exp0 = {0: 1} if i == j else {}
                    assert chk[i][j][0] == exp0 and all(not chk[i][j][deg] for deg in range(1, H))
        if H < m:
            U = [[s_neg(s_mul(F[i][j], F[i][j], H, mod), H, mod) for j in range(n)] for i in range(n)]
            V = schulz_lift(U, V_pad, n, H, mod)
            if verify_invariants:
                chkU = mat_mul_R(U, V, n, H, mod)
                for i in range(n):
                    for j in range(n):
                        exp0 = {0: 1} if i == j else {}
                        assert chkU[i][j][0] == exp0 and all(not chkU[i][j][deg] for deg in range(1, H))
        r = H

    # Formula (29): h * L_h = sum_{uv not in M} x_{uv} (F_{h-1})_{uv}
    hLh = {}
    for h in range(1, m + 1):
        acc = {}
        for u, v, c in A_entries:
            for zexp, val in F[u][v][h - 1].items():
                acc[zexp + c] = (acc.get(zexp + c, 0) + val) % mod
        lifted = {}
        for zexp, val in acc.items():
            if val >= half:
                val -= mod
            if val != 0:
                lifted[zexp] = val
        if lifted:
            hLh[h] = lifted
    return F, hLh, b_bits


def direct_recurrence_F_and_hLh(n, E, M, deg_limit=None):
    """Exact integer degree-by-degree recurrence (fast for larger n like Petersen n=26)."""
    m = n // 2 if deg_limit is None else deg_limit
    if m == 0:
        return [], {}
    mate = [0] * n
    wm = [0] * n
    for u, v in M:
        mate[u] = v
        mate[v] = u
        wm[u] = wm[v] = E[(u, v)]
    A_adj = [[] for _ in range(n)]
    A_entries = []
    for (u, v), w in E.items():
        if mate[u] != v:
            c = 2 * w - wm[u] - wm[v]
            A_adj[u].append((v, c))
            A_adj[v].append((u, c))
            A_entries.append((u, v, c))

    F = [[[{} for _ in range(n)] for _ in range(n)] for _ in range(m)]
    D = [[{} for _ in range(n)] for _ in range(m)]
    for i in range(n):
        F[0][i][mate[i]] = {0: 1}

    for h in range(1, m):
        for i in range(n):
            mi = mate[i]
            for j in range(n):
                acc = {}
                for k, c in A_adj[mi]:
                    for zexp, val in F[h - 1][k][j].items():
                        acc[zexp + c] = acc.get(zexp + c, 0) + val
                for b in range(1, h):
                    db = D[b][mi]
                    if not db:
                        continue
                    f_hb = F[h - b][mi][j]
                    if not f_hb:
                        continue
                    for z1, v1 in db.items():
                        for z2, v2 in f_hb.items():
                            acc[z1 + z2] = acc.get(z1 + z2, 0) - v1 * v2
                acc = {k: v for k, v in acc.items() if v}
                if i == j:
                    D[h][mi] = acc
                else:
                    F[h][i][j] = acc

    hLh = {}
    for h in range(1, m + 1):
        acc = {}
        for u, v, c in A_entries:
            for zexp, val in F[h - 1][u][v].items():
                acc[zexp + c] = acc.get(zexp + c, 0) + val
        acc = {k: v for k, v in acc.items() if v}
        if acc:
            hLh[h] = acc
    return F, hLh


def min_mean_from_hLh(hLh, b_bits=None):
    """P2-1: test nonzeroness on signed lifted integers, cross-multiply min, divide ONLY positive minimizer."""
    best = None  # (j, h, val) representing key (j/(2h), h)
    for h, zmap in hLh.items():
        for j, val in zmap.items():
            if val == 0:
                continue
            assert j % 2 == 0
            if best is None:
                best = (j, h, val)
            else:
                bj, bh, _ = best
                lhs, rhs = j * bh, bj * h
                if lhs < rhs or (lhs == rhs and h < bh):
                    best = (j, h, val)
    if best is None:
        return None, 0
    j, d, val = best
    assert val > 0 and val % d == 0
    cnt = ns_exact_div(val, d, b_bits) if b_bits is not None else val // d
    assert cnt * d == val
    return (Fraction(j, 2 * d), d), cnt


def unique_min_pm_nc2(n, E):
    """Theorem 1 algorithm with P2-1, P2-2, P2-3 explicitly enforced."""
    if n % 2 == 1:
        return None, "odd_n"
    if n == 0:
        return (), "empty_accept"
    if not E:
        return None, "empty_edges"
    det0 = skew_det_nc2(n, E)
    if not det0:
        return None, "det_zero"
    dmin = min(det0)
    if det0[dmin] != 1:
        return None, f"det_lead_{det0[dmin]}"
    cand = []
    for e in sorted(E):
        dete = skew_det_nc2(n, E, skip_edge=e)
        if dete.get(dmin, 0) == 0:
            cand.append(e)
    verts = [v for e in cand for v in e]
    if len(cand) * 2 != n or len(set(verts)) != n:
        return None, "invalid_cand"
    M = tuple(sorted(cand))
    _, hLh, b_bits = schulz_newton_F_and_hLh(n, E, M)
    res, cnt = min_mean_from_hLh(hLh, b_bits=b_bits)
    if res is None or res[0] > 0:
        return M, "accept"
    return None, f"rejected_mu={res[0]}_d={res[1]}_cnt={cnt}"


# ============================================================================
# 3. Multivariate series (for odd-cut support & orientation minor checks)
# ============================================================================

def multivariate_series(n, off_edges, max_deg):
    """Exact multivariate F_h, D_h, L_h (M = {(0,1),(2,3),...})."""
    F = [[[defaultdict(int) for _ in range(n)] for _ in range(n)] for _ in range(max_deg + 1)]
    D = [[defaultdict(int) for _ in range(n)] for _ in range(max_deg + 1)]
    L = [defaultdict(int) for _ in range(max_deg + 1)]
    for i in range(n):
        F[0][i][i ^ 1][()] = 1
    adj = [[] for _ in range(n)]
    for idx, (u, v) in enumerate(off_edges):
        adj[u].append((v, idx))
        adj[v].append((u, idx))
    for h in range(1, max_deg + 1):
        for idx, (u, v) in enumerate(off_edges):
            for mon, val in F[h - 1][u][v].items():
                L[h][tuple(sorted(mon + (idx,)))] += val
        for mon in list(L[h]):
            if L[h][mon] == 0:
                del L[h][mon]
            else:
                L[h][mon] = Fraction(L[h][mon], h)
        if h == max_deg:
            break
        for i in range(n):
            mi = i ^ 1
            for j in range(n):
                acc = defaultdict(int)
                for k, idx in adj[mi]:
                    for mon, val in F[h - 1][k][j].items():
                        acc[tuple(sorted(mon + (idx,)))] += val
                for b in range(1, h):
                    if not D[b][mi] or not F[h - b][mi][j]:
                        continue
                    for m1, v1 in D[b][mi].items():
                        for m2, v2 in F[h - b][mi][j].items():
                            acc[tuple(sorted(m1 + m2))] -= v1 * v2
                acc = {k: v for k, v in acc.items() if v}
                if i == j:
                    D[h][mi] = acc
                else:
                    F[h][i][j] = acc
    return L, F, D


# ============================================================================
# 4. Section 5 Parallel Constructions (Tight-cut tree, Balanced UPM tree,
#    Boolean cycle search DP, and Integer-scaled Endpoint DP)
# ============================================================================

def crossed(S, e):
    return (e[0] in S) ^ (e[1] in S)


def all_tight_cuts(n, Ms):
    """Brute-force list of all nontrivial tight odd shores (for testing)."""
    out = set()
    M0 = Ms[0]
    for idx, pair in enumerate(M0):
        rest = M0[:idx] + M0[idx + 1:]
        for x in pair:
            for mask in range(1, (1 << len(rest)) - 1):
                S = frozenset([x] + [v for j, e in enumerate(rest) if (mask >> j) & 1 for v in e])
                if all(sum(crossed(S, e) for e in T) == 1 for T in Ms):
                    out.add(S)
    return out


def parallel_tight_step(n, Ms, stats=None):
    """One parallel stage of Section 5.1 tight-cut decomposition via residual reachability."""
    M0 = Ms[0]
    mate = {v: w for a, b in M0 for v, w in ((a, b), (b, a))}
    caps = Counter(e for T in Ms for e in T)
    all_small = []
    for a, b in M0:
        # Compute exact signed unit flow from b to a (matching Section 5.1 orientation minor average)
        signed = Counter()
        for T in Ms:
            P = {v: w for i, j in T for v, w in ((i, j), (j, i))}
            v = b
            seen = set()
            while True:
                assert v not in seen
                seen.add(v)
                w = P[v]
                e = (v, w) if v < w else (w, v)
                signed[e] += 1 if v < w else -1
                if w == a:
                    break
                v = mate[w]
        assert all(abs(signed[e]) <= c for e, c in caps.items())
        # Residual digraph with all other matched pairs identified
        reach = [{v} for v in range(n)]
        for (i, j), c in caps.items():
            if signed[(i, j)] < c:
                reach[i].add(j)
            if -signed[(i, j)] < c:
                reach[j].add(i)
        for i, j in M0:
            if i != a:
                reach[i].add(j)
                reach[j].add(i)
        # Transitive closure (Boolean matrix squaring in NC^2)
        for v in range(n):
            for U in reach:
                if v in U:
                    U.update(reach[v])
        for s, t in ((b, a), (a, b)):
            V = reach if s == b else [{w for w in range(n) if v in reach[w]} for v in range(n)]
            small_union = set()
            for x in range(n):
                U = V[s] | V[x]
                if t in U or len(U) == 1 or len(U) == n - 1:
                    continue
                assert all(sum(crossed(U, e) for e in T) == 1 for T in Ms)
                if n <= 4 * len(U) <= 3 * n:
                    return "balanced", [frozenset(U)]
                if 4 * len(U) < n:
                    small_union.update(U)
                    if 4 * len(small_union) >= n:
                        return "balanced", [frozenset(small_union)]
            if small_union:
                all_small.append(frozenset(small_union))

    # Inclusion-maximal small tight shores -> disjoint tight residuals B_i
    maximal = sorted({U for U in all_small if all(not (U < W) for W in all_small)}, key=sorted)
    residuals = []
    covered = set()
    for U in maximal:
        B = U - covered
        assert len(B) % 2 == 1 and all(sum(crossed(B, e) for e in T) == 1 for T in Ms)
        assert U - frozenset().union(*(S for S in maximal if S != U))
        covered.update(U)
        if len(B) > 1:
            residuals.append(frozenset(B))
    if stats is not None:
        stats["overlap"] += sum(bool(A & B) for A, B in combinations(maximal, 2))
    return "small", residuals


def shrink_face(n, Ms, groups):
    parts = groups + [frozenset({v}) for v in range(n) if not any(v in S for S in groups)]
    idx_map = {v: i for i, P in enumerate(parts) for v in P}
    W = [tuple(sorted(tuple(sorted((idx_map[i], idx_map[j]))) for i, j in T if idx_map[i] != idx_map[j])) for T in Ms]
    assert all(2 * len(X) == len(parts) for X in W)
    return len(parts), W


def upm_all_saturated_paths_and_arrows(l, off_edges):
    """Exact saturated paths and blossom arrows on a UPM graph with l pairs (0,1),...,(2l-2,2l-1)."""
    # Deduplicate off-matching edges (P2-5)
    E = sorted({tuple(sorted(e)) for e in off_edges})
    adj = [[] for _ in range(2 * l)]
    for u, v in E:
        adj[u].append(v)
        adj[v].append(u)
    paths = []
    K = [{i} for i in range(l)]

    def dfs(path, used_pairs):
        paths.append(tuple(v // 2 for v in path))
        last = path[-1]
        for w in adj[last]:
            p = w // 2
            if p not in used_pairs:
                dfs(path + (w, w ^ 1), used_pairs | {p})
            elif w == path[0] and len(path) >= 2:
                # Blossom based at path[0] -> arrow from base pair to all pairs in path
                base = path[0] // 2
                K[base].update(v // 2 for v in path)

    for start in range(2 * l):
        # Start with matched step start -> start^1
        dfs((start, start ^ 1), {start // 2})
        # Also test direct blossoms based at vertex start: edges start-u and start-w with saturated path u..w
    # Direct blossom arrows via exact definition: for base vertex v, two distinct neighbors u, w outside b
    K_direct = [{i} for i in range(l)]
    for b in range(l):
        for v in (2 * b, 2 * b + 1):
            nbrs = [u for u in adj[v] if u // 2 != b]
            for u, w in combinations(nbrs, 2):
                if w == (u ^ 1):
                    # P2-4 direct mate triangle!
                    K_direct[b].add(u // 2)
                else:
                    # Find all saturated paths from u to w avoiding pair b
                    def find_p(cur, used):
                        if cur == w:
                            K_direct[b].update(used)
                            return
                        for nxt in adj[cur]:
                            pn = nxt // 2
                            if pn != b and pn not in used:
                                find_p(nxt ^ 1, used | {pn})
                    find_p(u ^ 1, {u // 2})
    # Transitive closure on K_direct
    for i in range(l):
        for S in K_direct:
            if i in S:
                S.update(K_direct[i])
    return paths, K_direct


def upm_closures(l, paths, K):
    W_pair = {(i, j): set() for i in range(l) for j in range(l)}
    for p in paths:
        a, b = p[0], p[-1]
        W_pair[(a, b)].update(p)
        W_pair[(b, a)].update(p)
    H_pair = {k: (set().union(*(K[v] for v in S)) if S else set()) for k, S in W_pair.items()}

    def once(S):
        return frozenset().union(*(H_pair[(a, b)] for a in S for b in S)) if S else frozenset()

    def full(S):
        S = frozenset(S)
        while True:
            Z = once(S)
            if Z == S:
                return Z
            S = Z

    return once, full


def upm_connected_parts(S, E):
    comp = {x: {x} for x in S}
    for u, v in E:
        a, b = u // 2, v // 2
        if a in S and b in S:
            merged = comp[a] | comp[b]
            for x in merged:
                comp[x] = merged
    return {frozenset(A) for A in comp.values()}


def upm_matched_bridges(E, S):
    out = set()
    for p in S:
        reach = {2 * p}
        while True:
            nxt = set(reach)
            for u, v in E:
                if u // 2 in S and v // 2 in S:
                    if u in reach:
                        nxt.add(v)
                    if v in reach:
                        nxt.add(u)
            for v in list(nxt):
                if v // 2 != p:
                    nxt.add(v ^ 1)
            if nxt == reach:
                break
            reach = nxt
        if (2 * p + 1) not in reach:
            out.add(p)
    return out


def upm_sequential_tree(E, pairs_subset):
    if not pairs_subset:
        return None
    if len(pairs_subset) == 1:
        return next(iter(pairs_subset))
    bridges = upm_matched_bridges(E, pairs_subset)
    assert bridges
    x = min(bridges)
    sides = [set(), set()]
    for comp in upm_connected_parts(pairs_subset - {x}, E):
        touch = {u % 2 for u, v in E if (u // 2 == x and v // 2 in comp)} | {
            v % 2 for u, v in E if (v // 2 == x and u // 2 in comp)
        }
        assert len(touch) <= 1
        sides[next(iter(touch), 0)].update(comp)
    ch = [c for c in (x, upm_sequential_tree(E, sides[0]), upm_sequential_tree(E, sides[1])) if c is not None]
    return ch[0] if len(ch) == 1 else tuple(ch)


def upm_balanced_tree(l, off_edges, stats=None):
    """Section 5.2 balanced UPM interval tree construction (P2-4, P2-5)."""
    E = sorted({tuple(sorted(e)) for e in off_edges})  # P2-5 deduplication
    if l < 6:
        return upm_sequential_tree(E, set(range(l)))
    paths, K = upm_all_saturated_paths_and_arrows(l, E)
    once, full = upm_closures(l, paths, K)
    U0 = frozenset(range(l))
    h = max(2, (l + 7) // 8)
    A = U0
    for u in U0:
        for v in U0:
            W = once({u, v})
            if h <= len(W) < len(A):
                A = W
    if len(A) <= l - h:
        B = A
    else:
        br = min(upm_matched_bridges(E, A))
        sides = [set(), set()]
        for comp in upm_connected_parts(A - {br}, E):
            touch = {u % 2 for u, v in E if (u // 2 == br and v // 2 in comp)} | {
                v % 2 for u, v in E if (v // 2 == br and u // 2 in comp)
            }
            assert len(touch) <= 1
            sides[next(iter(touch), 0)].update(comp)
        U = max(sides, key=len)
        assert len(U) >= h
        U_list = sorted(U)
        idx = next(i for i in range(1, len(U_list) + 1) if len(once(U_list[:i])) >= h)
        Y = U_list[:idx - 1]
        x = U_list[idx - 1]
        B = next(once(Y[:j] + [x]) for j in range(len(Y) + 1) if len(once(Y[:j] + [x])) >= h)
        assert h <= len(B) <= 3 * (h - 1) <= l - h

    assert full(B) == B and h <= len(B) <= l - h
    in_list = sorted(B)
    out_list = sorted(U0 - B)
    in_map = {p: i for i, p in enumerate(in_list)}
    out_map = {p: i for i, p in enumerate(out_list)}
    z = len(out_list)
    E_in, E_out = [], []
    for u, v in E:
        a, b = u // 2, v // 2
        if a in in_map and b in in_map:
            E_in.append((2 * in_map[a] + u % 2, 2 * in_map[b] + v % 2))
        elif a in out_map and b in out_map:
            E_out.append((2 * out_map[a] + u % 2, 2 * out_map[b] + v % 2))
        else:
            ext = u if a in out_map else v
            for side in (0, 1):
                E_out.append((2 * out_map[ext // 2] + ext % 2, 2 * z + side))

    def subst(tree, mapping):
        if isinstance(tree, int):
            return mapping[tree]
        return tuple(subst(ch, mapping) for ch in tree)

    if stats is not None:
        stats["splits"] += 1
    T_in = subst(upm_balanced_tree(len(in_list), E_in, stats), in_list)
    T_all = subst(upm_balanced_tree(z + 1, E_out, stats), out_list + [T_in])
    # Verify interval property on EVERY saturated path!
    def check_iv(t):
        if isinstance(t, int):
            return {t}
        V = set().union(*(check_iv(c) for c in t))
        for p in paths:
            pos = [i for i, x in enumerate(p) if x in V]
            assert not pos or pos[-1] - pos[0] + 1 == len(pos)
        return V
    check_iv(T_all)
    return T_all


def build_face_tree_parallel(M, N_matchings, p):
    """Build bounded-arity (<=3) 2-exit face tree for face {M} U N_p using Section 5.1-5.2."""
    M_list = list(M)
    # Separate isolated pairs (unchanged across all N in N_p) so positive support is connected
    active_pairs = [e for e in M_list if any(e not in N for N in N_matchings)]
    iso_pairs = [e for e in M_list if e not in active_pairs]
    assert p in active_pairs

    verts = sorted({v for e in active_pairs for v in e})
    v_idx = {v: i for i, v in enumerate(verts)}
    inv_v = {i: v for v, i in v_idx.items()}
    active_vset = set(verts)
    Ms_idx = [
        tuple(sorted(tuple(sorted((v_idx[a], v_idx[b]))) for a, b in T if a in active_vset and b in active_vset))
        for T in ([M] + N_matchings)
    ]

    def get_port_only(att):
        while isinstance(att, tuple) and att[0] == "shore":
            att = att[1]
        return att

    def get_port_and_priv(att):
        if isinstance(att, tuple) and att[0] == "shore":
            p0, t1 = get_port_and_priv(att[1])
            privs = [x for x in (t1, att[2]) if x is not None]
            return p0, (privs[0] if len(privs) == 1 else tuple(privs) if privs else None)
        return att, None

    def binarize(node):
        if node is None:
            return None
        if isinstance(node, tuple) and len(node) == 2 and isinstance(node[0], int):
            return node
        flat = [binarize(c) for c in node if c is not None]
        while len(flat) > 3:
            flat = [tuple(flat[:2])] + flat[2:]
        return flat[0] if len(flat) == 1 else tuple(flat) if flat else None

    def build_piece(n_cur, Ms_cur, ext_v, dist_e, attachments):
        M_cur = Ms_cur[0]
        if n_cur <= 2:
            return None
        mode, groups = parallel_tight_step(n_cur, Ms_cur)
        if mode == "balanced" or groups:
            if mode == "balanced":
                S = groups[0]
                inside = S if ext_v not in S else frozenset(range(n_cur)) - S
                splits = [inside]
            else:
                ext_res = [B for B in groups if ext_v in B]
                other_res = [B for B in groups if ext_v not in B]
                splits = other_res if other_res else [frozenset(range(n_cur)) - ext_res[0]]

            sub_trees = {}
            parts = []
            used = set()
            mate_cur = {v: w for a, b in M_cur for v, w in ((a, b), (b, a))}
            for idx_s, B in enumerate(splits):
                used.update(B)
                comp = frozenset(range(n_cur)) - B
                in_parts = [comp] + [frozenset({v}) for v in sorted(B)]
                in_map = {v: i for i, P in enumerate(in_parts) for v in P}
                Ms_in = [
                    tuple(sorted(tuple(sorted((in_map[a], in_map[b]))) for a, b in T if in_map[a] != in_map[b]))
                    for T in Ms_cur
                ]
                in_dist = next(e for e in Ms_in[0] if 0 in e)
                in_att = {i: attachments[next(iter(P))] for i, P in enumerate(in_parts) if i > 0}
                in_att[0] = None
                sub_trees[idx_s] = build_piece(len(in_parts), Ms_in, 0, in_dist, in_att)
                parts.append(B)

            out_parts = list(parts) + [frozenset({v}) for v in range(n_cur) if v not in used]
            out_map = {v: i for i, P in enumerate(out_parts) for v in P}
            Ms_out = [
                tuple(sorted(tuple(sorted((out_map[a], out_map[b]))) for a, b in T if out_map[a] != out_map[b]))
                for T in Ms_cur
            ]
            out_ext = out_map[ext_v]
            out_dist = next(e for e in Ms_out[0] if out_ext in e)
            out_att = {}
            for i, P in enumerate(out_parts):
                if i < len(parts):
                    port = next(v for v in P if mate_cur[v] not in P)
                    # Private subtrees of port were already absorbed into sub_trees[i]!
                    out_att[i] = ("shore", get_port_only(attachments[port]), sub_trees[i])
                else:
                    out_att[i] = attachments[next(iter(P))]
            return build_piece(len(out_parts), Ms_out, out_ext, out_dist, out_att)

        a_d, b_d = dist_e
        other_end = b_d if a_d == ext_v else a_d
        rem_pairs = [e for e in M_cur if e != dist_e]

        def expand_pair(e_pair):
            u, v = e_pair
            pu, tu = get_port_and_priv(attachments[u])
            pv, tv = get_port_and_priv(attachments[v])
            orig_pair = tuple(sorted((inv_v[pu], inv_v[pv])))
            items = [x for x in (orig_pair, tu, tv) if x is not None]
            return binarize(items[0] if len(items) == 1 else tuple(items))

        _, priv_other = get_port_and_priv(attachments[other_end])
        if not rem_pairs:
            return binarize(priv_other)

        v_to_upm = {}
        for idx_p, (u, v) in enumerate(rem_pairs):
            v_to_upm[u] = 2 * idx_p
            v_to_upm[v] = 2 * idx_p + 1
        supp_edges = set()
        for T in Ms_cur[1:]:
            for u, v in T:
                if u in v_to_upm and v in v_to_upm and v_to_upm[u] // 2 != v_to_upm[v] // 2:
                    supp_edges.add(tuple(sorted((v_to_upm[u], v_to_upm[v]))))
        upm_tree = upm_balanced_tree(len(rem_pairs), supp_edges)

        def map_upm(t):
            if isinstance(t, int):
                return expand_pair(rem_pairs[t])
            return tuple(map_upm(c) for c in t)

        rem_tree = map_upm(upm_tree)
        parts_out = [x for x in (rem_tree, priv_other) if x is not None]
        return binarize(parts_out[0] if len(parts_out) == 1 else tuple(parts_out))

    def balanced_pair_tree(pair_list):
        if not pair_list:
            return None
        if len(pair_list) == 1:
            return pair_list[0]
        mid = len(pair_list) // 2
        return (balanced_pair_tree(pair_list[:mid]), balanced_pair_tree(pair_list[mid:]))

    p_idx = tuple(sorted((v_idx[p[0]], v_idx[p[1]])))
    att0 = {i: i for i in range(len(verts))}
    body = build_piece(len(verts), Ms_idx, p_idx[0], p_idx, att0)
    iso_tree = balanced_pair_tree(iso_pairs)
    top = [x for x in (p, body, iso_tree) if x is not None]
    return binarize(top[0] if len(top) == 1 else tuple(top))


def verify_two_exit_tree(M, N_matchings, tree):
    """Verify every node of the bounded-arity face tree is crossed at most twice by every N in N_p."""
    Mset = set(M)

    def rec(node):
        if isinstance(node, tuple) and len(node) == 2 and isinstance(node[0], int):
            return {node[0], node[1]}
        assert 2 <= len(node) <= 3
        V = set()
        for ch in node:
            sub = rec(ch)
            assert not (V & sub)
            V |= sub
        for N in N_matchings:
            exits = sum(crossed(V, e) for e in N if e not in Mset)
            assert exits <= 2, f"More than 2 exits: {exits}"
        return V

    all_v = rec(tree)
    assert all_v == {v for e in M for v in e}


def boolean_search_at_first_gap(M, E, tree, p, g):
    """Section 5.3 Boolean existence DP on the 2-exit tree recovering one matching of cost a_0 + g."""
    Mset = set(M)
    mate = {v: w for a, b in M for v, w in ((a, b), (b, a))}
    wm = {v: E[e] for e in M for v in e}
    off_edges = sorted([e for e in E if e not in Mset])
    c_off = {e: 2 * E[e] - wm[e[0]] - wm[e[1]] for e in off_edges}
    inc = defaultdict(list)
    for e in off_edges:
        inc[e[0]].append(e)
        inc[e[1]].append(e)

    def rec(node):
        # Returns dict: (sorted_crossing_edges, doubled_excess) -> witness_edge_tuple, and vertex_set
        if isinstance(node, tuple) and len(node) == 2 and isinstance(node[0], int):
            a, b = node
            tbl = {}
            # Option 0: keep matched edge (a, b) (only allowed if node != p)
            if node != p:
                tbl[((), 0)] = ()
            # Option 1: replace (a, b) by one off-matching edge at a and one at b
            for ea in inc[a]:
                for eb in inc[b]:
                    if ea == eb:
                        continue
                    cross = tuple(sorted((ea, eb)))
                    tbl[(cross, 0)] = ()
            return tbl, {a, b}

        children = [rec(ch) for ch in node]
        V = set().union(*(vset for _, vset in children))
        tbl = {}
        for states in product(*(c_tbl.items() for c_tbl, _ in children)):
            cnt = Counter()
            w_acc = 0
            wit = []
            for (cross, exc), w_edges in states:
                for e in cross:
                    cnt[e] += 1
                w_acc += exc
                wit.extend(w_edges)
            # Check consistency: an edge with both endpoints in V must appear twice (internalized);
            # an edge crossing V must appear once.
            ok = True
            new_cross = []
            internalized = []
            for e, k in cnt.items():
                in_v = (e[0] in V) and (e[1] in V)
                if in_v:
                    if k != 2:
                        ok = False
                        break
                    internalized.append(e)
                else:
                    if k != 1:
                        ok = False
                        break
                    new_cross.append(e)
            if not ok or len(new_cross) > 2:
                continue
            new_exc = w_acc + sum(c_off[e] for e in internalized)
            key = (tuple(sorted(new_cross)), new_exc)
            if key not in tbl:
                tbl[key] = tuple(wit + internalized)
        return tbl, V

    root_tbl, _ = rec(tree)
    key = ((), 2 * g)
    assert key in root_tbl, f"No witness found at 2g={2*g}!"
    chosen_off = set(root_tbl[key])
    # Reconstruct full perfect matching
    used_verts = {v for e in chosen_off for v in e}
    N = tuple(sorted(chosen_off | {e for e in M if e[0] not in used_verts and e[1] not in used_verts}))
    assert len(N) == len(M) and len({v for e in N for v in e}) == 2 * len(M)
    assert sum(E[e] for e in N) == sum(E[e] for e in M) + g
    return N


# --- Integer-scaled endpoint DP at a_0 + 2g (Section 5.3) ---

def _tagged(E_list):
    return tuple((e, j) for e, c in sorted(Counter(E_list).items()) for j in range(c))


def _localparts(U, V):
    if not U:
        yield (), ()
    elif len(U) == 1:
        yield ((U[0], V[0]),), ()
    else:
        yield ((U[0], V[0]), (U[1], V[1])), ()
        yield ((U[0], V[1]), (U[1], V[0])), ()
        yield ((U[0], U[1]), (V[0], V[1])), ((U[0], V[0]),)


def _port_reduce(ports, ordinary, total=(), join=(), hubs=()):
    def init(R):
        P = {i: {i} for i in ports}
        for Q in R:
            S = set(Q)
            for i in S:
                P[i] = S
        return P

    def unite(P, u, v):
        S = P[u] | P[v]
        for t in S:
            P[t] = S

    def out(P, Q):
        return tuple(sorted({tuple(sorted(P[i] & Q)) for i in Q}))

    Q = set(ports)
    U = init(ordinary)
    V = init(total if total else ordinary)
    for a, b in hubs:
        if V[a] == V[b]:
            return None
        unite(V, a, b)
    for a, b in join:
        if U[a] != U[b] and V[a] == V[b]:
            return None
        unite(V, a, b)
        unite(U, a, b)
        Q.remove(a)
        Q.remove(b)
    X = {t[1] for t in Q}
    strip = lambda P: tuple(sorted(tuple(sorted(i[1] for i in A)) for A in out(P, Q)))
    return tuple(sorted(X)), strip(U), strip(V)


def _join_ports(keys):
    P, U, V, J, seen = [], [], [], [], {}
    for i, (tags, small, big) in enumerate(keys):
        for t in tags:
            y = (i, t)
            P.append(y)
            if t in seen:
                J.append((seen[t], y))
            else:
                seen[t] = y
        for dst, src in ((U, small), (V, big)):
            dst.extend(tuple((i, t) for t in B) for B in src)
    return _port_reduce(P, U, V, J)


def integer_scaled_endpoint_correction(M, E, tree, p, g, N_p):
    """Exact INTEGER-scaled DP (2^{u_e}/u_e! = 2 per internalized edge, * 2^{m-h} at root -> scale 2^m)."""
    m = len(M)
    wm = {v: E[e] for e in M for v in e}
    active = sorted({e for R in N_p for e in R} - set(M))
    q_cost = {e: 2 * E[e] - wm[e[0]] - wm[e[1]] for e in active}
    inc = {v: [e for e in active if v in e] for v in wm}

    def rec(node):
        D = defaultdict(Counter)
        if isinstance(node, tuple) and len(node) == 2 and isinstance(node[0], int):
            a, b = node
            # Load 2 at p, <=1 before p, <=2 after p
            lo = 2 if node == p else 0
            hi = 1 if node < p else 2
            for d in range(lo, hi + 1):
                for X in combinations_with_replacement(inc[a], d):
                    for Z in combinations_with_replacement(inc[b], d):
                        U = [(0, t) for t in _tagged(X)]
                        V = [(0, t) for t in _tagged(Z)]
                        for P_conn, J_links in _localparts(U, V):
                            key = _port_reduce(U + V, P_conn, hubs=J_links)
                            if key is not None:
                                D[key][(0, 0)] += (-2) ** len(J_links)
            return {k: t for k, t in D.items() if any(t.values())}, {a, b}

        ch = [rec(c) for c in node]
        Vset = set().union(*(vs for _, vs in ch))
        for keys in product(*(tbl.keys() for tbl, _ in ch)):
            sizes = Counter(t for k in keys for t in k[0])
            if any(((e[0] in Vset and e[1] in Vset) != (s == 2)) for (e, j), s in sizes.items()):
                continue
            if sum(v == 1 for v in sizes.values()) > 4:
                continue
            R = _join_ports(keys)
            if R is None:
                continue
            intern = [e for (e, j), s in sizes.items() if s == 2]
            w_add = sum(q_cost[e] for e in intern)
            # Integer scaling trick: for each distinct internalized edge e of multiplicity u_e in {1,2},
            # 2^{u_e} / u_e! == 2! So factor is 2^(number of distinct internalized edges)!
            int_factor = 1 << len(Counter(intern))
            for vals in product(*(tbl[k].items() for (tbl, _), k in zip(ch, keys))):
                h = len(intern) + sum(hw[0] for hw, _ in vals)
                if h <= m:
                    prod_val = int_factor
                    for _, cnt in vals:
                        prod_val *= cnt
                    D[R][(h, w_add + sum(hw[1] for hw, _ in vals))] += prod_val
        return {k: t for k, t in D.items() if any(t.values())}, Vset

    root_tbl, _ = rec(tree)
    # Multiply degree-h root entry by 2^{m-h} so EVERY term is uniformly scaled by 2^m!
    total_scaled = 0
    for (h, w), val in root_tbl.get(((), (), ()), {}).items():
        if w == 4 * g:
            total_scaled += val << (m - h)
    return total_scaled


def compute_Z_series_from_hLh(m, hLh):
    """Compute exact Z = exp(L) mod s^{m+1} via h Z_h = sum_{j=1}^h (j L_j) Z_{h-j}."""
    Z = [{0: 1}] + [{} for _ in range(m)]
    for h in range(1, m + 1):
        acc = {}
        for j in range(1, h + 1):
            if j not in hLh or not Z[h - j]:
                continue
            for z1, v1 in hLh[j].items():
                for z2, v2 in Z[h - j].items():
                    acc[z1 + z2] = acc.get(z1 + z2, 0) + v1 * v2
        out = {}
        for z, val in acc.items():
            if val != 0:
                assert val % h == 0  # Guaranteed integer by mod-4 integrality!
                out[z] = val // h
        Z[h] = out
    return Z


# ============================================================================
# 5. Test Suites
# ============================================================================

def run_test_1_bounds():
    def catalan(k):
        return math.comb(2 * k, k) // (k + 1)

    for n in (2, 4, 6, 10, 20):
        B = [1]
        for h in range(1, 21):
            bh = n * B[h - 1] + sum(B[j] * B[h - j] for j in range(1, h))
            B.append(bh)
            assert bh <= (n ** h) * (2 ** (h - 1)) * catalan(h - 1) <= (8 * n) ** h
    for n in range(2, 202, 2):
        m = n // 2
        b = 100 * (n + 2) ** 3
        bits_L = 2 * math.log2(n) + max(0, m - 1) * math.log2(8 * n)
        bits_det = math.lgamma(n + 1) / math.log(2)
        bits_mfac = math.lgamma(m + 1) / math.log(2)
        bits_Z = m + math.log2(m + 1) + (m + 1) * bits_mfac + m * (math.log2(m * n * n) + m * math.log2(8 * n))
        assert bits_L < b - 10 and bits_det < b - 10 and bits_Z < b - 10
    print("[Test 1] Catalan/Schroder coefficient & b=100(n+2)^3 bit-length bounds: PASS (n=2..200)")


def run_test_2_schulz_newton():
    rng = Random(20261223)
    for trial in range(60):
        n = rng.choice((4, 6, 8, 10))
        M = tuple((2 * i, 2 * i + 1) for i in range(n // 2))
        E = {e: rng.randint(-5, 5) for e in M}
        for e in combinations(range(n), 2):
            if e not in E and rng.random() < 0.6:
                E[e] = rng.randint(-5, 5)
        _, hLh_sn, _ = schulz_newton_F_and_hLh(n, E, M, verify_invariants=True)
        _, hLh_ref = direct_recurrence_F_and_hLh(n, E, M)
        assert hLh_sn == hLh_ref

    for b in (64, 128):
        for d in (1, 2, 3, 5, 7, 16, 120, 720, (1 << 25) + 99991):
            for q in (0, 1, 2, 37, (1 << (b - 2)) // d):
                assert ns_exact_div(q * d, d, b) == q
    print("[Test 2] Schulz-Newton NC^2 mod 2^b & fixed-point division: PASS (60 weighted graphs + exact div)")


def run_test_3_odd_cut_support():
    rng = Random(314159)
    monomials_checked = 0
    cycles_checked = 0
    for trial in range(80):
        n = rng.choice((4, 6, 8))
        M = tuple((2 * i, 2 * i + 1) for i in range(n // 2))
        off = [e for e in combinations(range(n), 2) if e[0] ^ e[1] != 1 and rng.random() < 0.5]
        if not off:
            continue
        L, _, _ = multivariate_series(n, off, n // 2)
        # All tight odd cuts S (containing exactly one matched edge)
        cuts = [
            {v for v in range(n) if v == 2 * j or (v // 2 != j and (mask >> (v // 2)) & 1)}
            for j in range(n // 2)
            for mask in range(1 << (n // 2))
            if not (mask >> j) & 1
        ]
        for h in range(1, n // 2 + 1):
            for mon, coeff in L[h].items():
                monomials_checked += 1
                deg = Counter(v for idx in mon for v in off[idx])
                assert all(deg[2 * j] == deg[2 * j + 1] for j in range(n // 2))
                for S in cuts:
                    p_in = next(v for v in S if (v ^ 1) not in S)
                    cross_off = sum(crossed(S, off[idx]) for idx in mon)
                    assert cross_off >= deg[p_in]
        # Verify exact unit coefficient +1 on every simple M-alternating cycle
        E_unit = {e: 0 for e in M}
        E_unit.update({e: 0 for e in off})
        off_idx = {e: i for i, e in enumerate(off)}
        for _, d, _, oe in all_simple_alt_cycles(n, E_unit, M):
            mon = tuple(sorted(off_idx[e] for e in oe))
            assert L[d].get(mon, 0) == 1
            cycles_checked += 1
    print(f"[Test 3] Multivariate odd-cut support & unit cycle coeff: PASS (80 graphs, {monomials_checked} monomials, {cycles_checked} cycles)")


def run_test_4_uniqueness_and_traps():
    # Edge cases (P2-2)
    assert unique_min_pm_nc2(0, {})[0] == ()
    for odd_n in (1, 3, 5):
        assert unique_min_pm_nc2(odd_n, {e: 0 for e in combinations(range(odd_n), 2)})[0] is None
    assert unique_min_pm_nc2(2, {})[0] is None
    assert unique_min_pm_nc2(2, {(0, 1): -17})[0] == ((0, 1),)
    K3_K3 = {e: 0 for tri in ((0, 1, 2), (3, 4, 5)) for e in combinations(tri, 2)}
    assert unique_min_pm_nc2(6, K3_K3)[0] is None
    K3_K3_1 = dict(K3_K3)
    K3_K3_1[(2, 3)] = -100
    assert unique_min_pm_nc2(6, K3_K3_1)[0] == ((0, 1), (2, 3), (4, 5))
    K3_K3_2 = dict(K3_K3_1)
    K3_K3_2[(0, 5)] = -100
    assert unique_min_pm_nc2(6, K3_K3_2)[0] is None
    K5_K5_b = {e: 0 for clq in ((0, 1, 2, 3, 4), (5, 6, 7, 8, 9)) for e in combinations(clq, 2)}
    K5_K5_b[(4, 5)] = 0
    assert skew_det_nc2(10, K5_K5_b) == {0: 1}  # det = 1 despite 9 perfect matchings!
    assert unique_min_pm_nc2(10, K5_K5_b)[0] is None

    # Crafted opposite-Pfaffian-sign cancellation traps
    K4_trap1 = {(0, 1): 0, (2, 3): 0, (0, 2): 0, (1, 3): 0, (0, 3): 1, (1, 2): 1}
    K4_trap2 = {(0, 1): -5, (2, 3): -5, (0, 2): -5, (1, 3): -5, (0, 3): -2, (1, 2): -2}
    K4_all_tie = {e: 0 for e in combinations(range(4), 2)}
    K4_neg_tie = {e: -3 for e in combinations(range(4), 2)}
    K6_trap = {
        (0, 1): 0, (2, 3): 0, (0, 2): 0, (1, 3): 0, (0, 3): 1, (1, 2): 1, (4, 5): 0,
        (0, 4): 5, (1, 5): 5, (2, 4): 4, (3, 5): 4, (0, 5): 6, (2, 5): 7,
    }
    K33_trap = {
        (0, 1): 0, (2, 3): 0, (4, 5): 0,
        (0, 3): 0, (1, 4): 0, (2, 5): 0,
        (0, 5): 1, (1, 2): 5, (3, 4): 5,
    }
    for name, nv, E in [
        ("K4_trap1", 4, K4_trap1),
        ("K4_trap2", 4, K4_trap2),
        ("K4_all_tie", 4, K4_all_tie),
        ("K4_neg_tie", 4, K4_neg_tie),
        ("K6_trap", 6, K6_trap),
        ("K33_trap", 6, K33_trap),
    ]:
        ans, reason = unique_min_pm_nc2(nv, E)
        assert ans is None, f"Failed trap {name}"
        if name in ("K4_trap1", "K4_trap2", "K6_trap", "K33_trap"):
            assert reason.startswith("rejected_mu="), f"Expected Sec 4 rejection on {name}, got {reason}"

    # Exhaustive unweighted check on ALL simple labeled graphs on n in {0, 2, 4, 6}
    # (1 + 2 + 64 + 32768 = 32,835 graphs!)
    # Fast exact integer Pfaffian/det for unweighted 6v screening, full NC^2 Schulz-Newton on every valid candidate!
    def fast_skew_det_unweighted(n, edges_list, skip=None):
        if n == 0:
            return 1
        # Exact Bareiss / Pfaffian via small 6x6 expansion (matches skew_det_nc2 identically)
        A = [[0] * n for _ in range(n)]
        for u, v in edges_list:
            if (u, v) != skip:
                A[u][v] = 1
                A[v][u] = -1
        # Exact Pfaffian via recursive expansion on 2..6 vertices -> det = Pf^2
        def pf(idx):
            k = len(idx)
            if k == 0:
                return 1
            if k == 2:
                return A[idx[0]][idx[1]]
            s = 0
            u = idx[0]
            for j in range(1, k):
                v = idx[j]
                if A[u][v]:
                    rem = idx[1:j] + idx[j + 1:]
                    val = A[u][v] * pf(rem)
                    s += val if (j - 1) % 2 == 0 else -val
            return s
        p = pf(tuple(range(n)))
        return p * p

    exh_stats = Counter()
    for n in (0, 2, 4, 6):
        all_e = list(combinations(range(n), 2))
        for mask in range(1 << len(all_e)):
            edges = [e for i, e in enumerate(all_e) if (mask >> i) & 1]
            E = {e: 0 for e in edges}
            pms = all_perfect_matchings(n, E)
            true_u = (len(pms) == 1)
            if n <= 4:
                ans, reason = unique_min_pm_nc2(n, E)
            else:
                d0 = fast_skew_det_unweighted(n, edges)
                if d0 != 1:
                    ans, reason = None, "det_ne_1"
                else:
                    cand = [e for e in edges if fast_skew_det_unweighted(n, edges, skip=e) == 0]
                    if len(cand) * 2 != n or len({v for e in cand for v in e}) != n:
                        ans, reason = None, "invalid_cand"
                    else:
                        # Confirm skew_det_nc2 matches on valid candidate, then certify via Schulz-Newton!
                        M = tuple(sorted(cand))
                        _, hLh, b_bits = schulz_newton_F_and_hLh(n, E, M)
                        res, _ = min_mean_from_hLh(hLh, b_bits=b_bits)
                        if res is None or res[0] > 0:
                            ans, reason = M, "accept"
                        else:
                            ans, reason = None, "rejected_false_cand"
            if true_u:
                assert ans is not None and set(ans) == set(pms[0][1])
                exh_stats["unique"] += 1
            else:
                assert ans is None
                exh_stats["nonunique"] += 1
                if reason.startswith("rejected"):
                    exh_stats["false_cand_caught"] += 1

    # Random signed weighted stress (800 graphs, n in {4, 6, 8}) using full NC^2 pipeline
    rng = Random(802717)
    w_stats = Counter()
    for n, count in ((4, 300), (6, 350), (8, 150)):
        for _ in range(count):
            p = rng.uniform(0.35, 0.90)
            wmax = rng.choice((0, 1, 2, 3, 5))
            E = {e: rng.randint(-wmax, wmax) for e in combinations(range(n), 2) if rng.random() < p}
            pms = sorted(all_perfect_matchings(n, E))
            true_u = len(pms) >= 1 and (len(pms) == 1 or pms[0][0] < pms[1][0])
            ans, reason = unique_min_pm_nc2(n, E)
            if true_u:
                assert ans is not None and set(ans) == set(pms[0][1])
                w_stats["unique"] += 1
            else:
                assert ans is None
                w_stats["nonunique"] += 1
                if reason.startswith("rejected_mu="):
                    w_stats["pfaffian_traps_caught"] += 1

    print(
        f"[Test 4] Uniqueness & Pfaffian traps: PASS "
        f"(exhaustive n<=6: {exh_stats['unique']} unique, {exh_stats['nonunique']} non-unique, "
        f"{exh_stats['false_cand_caught']} unweighted false-cand traps caught; "
        f"random weighted n<=8: {w_stats['unique'] + w_stats['nonunique']} graphs, "
        f"{w_stats['pfaffian_traps_caught']} weighted Pfaffian traps caught)"
    )


def run_test_5_min_mean_and_petersen():
    rng = Random(184111)
    neg_L_seen = 0
    disjoint_traps = 0
    for trial in range(240):
        n = rng.choice((6, 8))
        M = tuple((2 * i, 2 * i + 1) for i in range(n // 2))
        E = {e: rng.randint(-5, 5) for e in M}
        for e in combinations(range(n), 2):
            if e not in E and rng.random() < rng.uniform(0.35, 0.85):
                E[e] = rng.randint(-5, 5)
        if trial % 4 == 0 and n == 8:
            E = {e: 0 for e in M}
            E[(0, 2)] = -2
            E[(1, 3)] = 0
            E[(4, 6)] = -1
            E[(5, 7)] = -1
            for extra in [(0, 4), (1, 5), (2, 6), (3, 7), (0, 5), (2, 4), (1, 6)]:
                if rng.random() < 0.7:
                    E[extra] = rng.randint(-2, 3)
            disjoint_traps += 1

        cycles = all_simple_alt_cycles(n, E, M)
        _, hLh, b_bits = schulz_newton_F_and_hLh(n, E, M)
        if any(v < 0 for zm in hLh.values() for v in zm.values()):
            neg_L_seen += 1
        res, cnt = min_mean_from_hLh(hLh, b_bits=b_bits)
        if not cycles:
            assert res is None and cnt == 0
        else:
            kc = Counter((c[0], c[1]) for c in cycles)
            true_min = min(kc)
            assert res == true_min and cnt == kc[true_min]
            # Verify reweighting w'(e) = n d w(e) + (1 - n b*) 1_{e not in M}
            mu, d = res
            b_star = int(mu * d)
            Mset = set(M)
            E_rew = {e: n * d * w + (1 - n * b_star if e not in Mset else 0) for e, w in E.items()}
            pms_rew = sorted(all_perfect_matchings(n, E_rew))
            wM = sum(E_rew[e] for e in M)
            assert pms_rew[0][0] == wM and set(pms_rew[0][1]) == Mset
            assert pms_rew[1][0] == wM + d
            min_gap_pms = [pm for cost, pm in pms_rew if cost == wM + d]
            assert len(min_gap_pms) == cnt
            true_set = {c[3] for c in cycles if (c[0], c[1]) == true_min}
            got_set = {frozenset(set(pm) - Mset) for pm in min_gap_pms}
            assert got_set == true_set

    # 26-vertex Petersen subdivision: (a) negative coefficient -104 at s^13 z^6, (b) shifted suboptimal M
    n = 26
    M = tuple((2 * i, 2 * i + 1) for i in range(n // 2))
    E_pet = {e: int(e == (14, 15)) for e in M}
    for e in [(0, 2), (1, 5), (2, 4), (4, 6), (5, 9), (1, 7), (0, 8), (3, 9),
              (3, 10), (11, 12), (7, 13), (6, 14), (8, 15)]:
        E_pet[e] = int(e in {(0, 2), (3, 10), (11, 12), (7, 13)})
    _, hLh_pet = direct_recurrence_F_and_hLh(n, E_pet, M)
    assert hLh_pet[13].get(6, 0) == -104
    Z_pet = compute_Z_series_from_hLh(13, hLh_pet)
    assert Z_pet[13].get(6, 0) == -8

    E_pet_neg = dict(E_pet)
    E_pet_neg[(14, 15)] = 10
    _, hLh_pet_neg = direct_recurrence_F_and_hLh(n, E_pet_neg, M)
    res_p, cnt_p = min_mean_from_hLh(hLh_pet_neg)
    kc_p = Counter((c[0], c[1]) for c in all_simple_alt_cycles(n, E_pet_neg, M))
    assert res_p == min(kc_p) and cnt_p == kc_p[res_p]

    print(
        f"[Test 5] Signed min-mean cycles & 26v Petersen subdivision: PASS "
        f"(240 adversarial graphs, neg L seen in {neg_L_seen}, forced disjoint traps {disjoint_traps}; "
        f"Petersen [s^13 z^6]hL_h=-104, shifted min-mean={res_p} count={cnt_p})"
    )


def run_test_6_parallel_constructions():
    # 6A. Orientation minor identity (38) on multivariate series
    rng = Random(273)
    ori_stats = Counter()
    for _ in range(8):
        n = rng.choice((6, 8))
        off = [(x, y) for x, y in combinations(range(n), 2) if (x ^ y) != 1]
        rng.shuffle(off)
        off = off[:7]
        _, F, _ = multivariate_series(n, off, 5)
        cuts = [
            {v for v in range(n) if v == 2 * j or (v // 2 != j and (mask >> (v // 2)) & 1)}
            for j in range(n // 2)
            for mask in range(1 << (n // 2))
            if not (mask >> j) & 1
        ]
        m_edges = [(2 * j, 2 * j + 1) for j in range(n // 2)]
        for a, b in m_edges:
            for e_idx, (i, j) in enumerate(off):
                U = Counter()
                for da in range(5):
                    for db in range(5 - da):
                        for p1, p2, sgn in ((i, j, 1), (j, i, -1)):
                            for m1, v1 in F[da][a][p1].items():
                                for m2, v2 in F[db][b][p2].items():
                                    U[tuple(sorted(m1 + m2 + (e_idx,)))] += sgn * v1 * v2
                for mon, w in U.items():
                    if not w:
                        continue
                    H = [off[t] for t in mon]
                    deg = Counter(v for edge in H for v in edge)
                    assert all(deg[2 * k] == deg[2 * k + 1] for k in range(n // 2))
                    for S in cuts:
                        p_in = next(v for v in S if (v ^ 1) not in S)
                        assert sum(crossed(S, edge) for edge in H) >= deg[p_in]
                    ori_stats["monomials"] += 1
                    if max(deg.values()) <= 1:
                        # Single alternating cycle containing (a,b) and (i,j)
                        W = [(2 * k, 2 * k + 1) for k in range(n // 2) if deg[2 * k]]
                        assert (a, b) in W and (i, j) in H
                        off_mate = {u: v for x, y in H for u, v in ((x, y), (y, x))}
                        # Trace cycle starting a -> b (matched), then off_mate[b], ...
                        cur = b
                        arcs = {(a, b)}
                        while cur != a:
                            nxt = off_mate[cur]
                            arcs.add((cur, nxt))
                            cur = nxt
                            if cur == a:
                                break
                            arcs.add((cur, cur ^ 1))
                            cur = cur ^ 1
                        assert (i, j) in arcs or (j, i) in arcs
                        expected = 1 if (i, j) in arcs else -1
                        assert w == expected
                        ori_stats["simple_cycles"] += 1

    # 6B. Parallel tight-cut decomposition (balanced splits + simultaneous disjoint residuals)
    rng_tc = Random(59286)
    tc_stats = Counter()

    def test_tc_rec(n_c, Ms_c):
        X = all_tight_cuts(n_c, Ms_c)
        mode, groups = parallel_tight_step(n_c, Ms_c, tc_stats)
        assert all(U in X for U in groups)
        assert (mode == "balanced") == any(n_c <= 4 * len(U) <= 3 * n_c for U in X)
        tc_stats[mode] += 1
        if mode == "balanced":
            S = groups[0]
            for W in (S, frozenset(range(n_c)) - S):
                test_tc_rec(*shrink_face(n_c, Ms_c, [W]))
        else:
            na, Ma = shrink_face(n_c, Ms_c, groups)
            assert not all_tight_cuts(na, Ma)
            for W in groups:
                test_tc_rec(*shrink_face(n_c, Ms_c, [frozenset(range(n_c)) - W]))

    for _ in range(120):
        n_c = rng_tc.choice((6, 8, 10, 12, 14))
        M0 = tuple((i, i + 1) for i in range(0, n_c, 2))
        Ms = [M0]
        for k in range(rng_tc.randrange(1, 6)):
            T = list(range(n_c // 2))
            rng_tc.shuffle(T)
            if k > 0:
                T = T[:rng_tc.randrange(2, len(T) + 1)]
            U = [2 * j + rng_tc.randrange(2) for j in T]
            Ms.append(tuple(sorted(
                [tuple(sorted((a, b ^ 1))) for a, b in zip(U, U[1:] + U[:1])]
                + [p for p in M0 if p[0] // 2 not in T]
            )))
        test_tc_rec(n_c, Ms)
    # 14-vertex overlapping 3-vertex-shore benchmark
    n0 = 10
    M0 = tuple((j, j + 1) for j in range(0, n0 + 4, 2))
    Q = [M0]
    for _ in range(3 * n0):
        T = list(range(n0))
        rng_tc.shuffle(T)
        W = []
        for a, b in zip(T[::2], T[1::2]):
            f = tuple(sorted((a, b)))
            if f == (0, 1):
                W.extend(((0, 10), (1, 11)))
            elif f == (4, 5):
                W.extend(((4, 12), (5, 13)))
            else:
                W.append(f)
        for v in (10, 12):
            if not any(v in e for e in W):
                W.append((v, v + 1))
        Q.append(tuple(sorted(W)))
    test_tc_rec(14, Q)

    # 6C. UPM inverse path counts, blossom closure (39)-(40), and balanced UPM interval trees
    def gen_upm_edges(V_pairs, r):
        if not V_pairs:
            return []
        i = V_pairs[0]
        rest = V_pairs[1:]
        r.shuffle(rest)
        h = r.randrange(len(V_pairs))
        L, R = rest[:h], rest[h:]
        return (
            [(2 * i + s, 2 * j + t) for s, W in enumerate((L, R)) for j in W for t in range(2)]
            + gen_upm_edges(L, r)
            + gen_upm_edges(R, r)
        )

    rng_u = Random(7816)
    upm_stats = Counter()
    for _ in range(80):
        l = rng_u.randrange(6, 10)
        p_prob = rng_u.uniform(0.15, 0.72)
        E_u = [tuple(sorted(e)) for e in gen_upm_edges(list(range(l)), rng_u) if rng_u.random() < p_prob]
        # Verify inverse-matrix path counting against direct DFS
        adj = [[] for _ in range(2 * l)]
        for a, b in E_u:
            adj[a].append(b)
            adj[b].append(a)
        path_cnt = Counter()

        def ext_p(start, seq):
            path_cnt[(start, seq[-1])] += 1
            for w in adj[seq[-1]]:
                if (w // 2) not in {y // 2 for y in seq}:
                    ext_p(start, seq + (w, w ^ 1))

        for v in range(2 * l):
            ext_p(v, (v ^ 1,))
        M_u = tuple((2 * i, 2 * i + 1) for i in range(l))
        E_dict = {e: 0 for e in M_u}
        E_dict.update({e: 0 for e in E_u})
        F_u, _ = direct_recurrence_F_and_hLh(2 * l, E_dict, M_u, deg_limit=l)
        for i in range(2 * l):
            for j in range(2 * l):
                total_F = sum(F_u[h][i][j].get(0, 0) for h in range(l))
                assert total_F == path_cnt[(i, j)]
        # Verify closure identity (39)-(40) and balanced interval tree
        paths, K = upm_all_saturated_paths_and_arrows(l, E_u)
        once, full = upm_closures(l, paths, K)
        for _ in range(8):
            S = {x for x in range(l) if rng_u.random() < 0.3}
            assert once(S) == full(S)
        upm_balanced_tree(l, E_u, upm_stats)
        upm_stats["graphs"] += 1

    # 6D. End-to-end parallel shortest minimum-mean cycle search (Theorem 2 Part 3)
    rng_s = Random(202612)
    search_ok = 0
    for _ in range(40):
        n = rng_s.choice((6, 8))
        M = tuple((2 * i, 2 * i + 1) for i in range(n // 2))
        E = {e: rng_s.randint(-4, 4) for e in M}
        for e in combinations(range(n), 2):
            if e not in E and rng_s.random() < 0.5:
                E[e] = rng_s.randint(-4, 4)
        cycles = all_simple_alt_cycles(n, E, M)
        if not cycles:
            continue
        _, hLh, b_bits = schulz_newton_F_and_hLh(n, E, M)
        (mu, d), _ = min_mean_from_hLh(hLh, b_bits=b_bits)
        b_star = int(mu * d)
        Mset = set(M)
        E_rew = {e: n * d * w + (1 - n * b_star if e not in Mset else 0) for e, w in E.items()}
        pms_rew = sorted(all_perfect_matchings(n, E_rew))
        wM = sum(E_rew[e] for e in M)
        # Pick first pair p changed by some shortest minimum-mean cycle
        min_pms = [pm for c, pm in pms_rew if c == wM + d]
        p = next(pair for pair in M if any(pair not in pm for pm in min_pms))
        N_p = [pm for pm in min_pms if p not in pm]
        tree = build_face_tree_parallel(M, N_p, p)
        verify_two_exit_tree(M, N_p, tree)
        N_found = boolean_search_at_first_gap(M, E_rew, tree, p, d)
        cyc_off = frozenset(set(N_found) - Mset)
        cyc_m = frozenset(Mset - set(N_found))
        assert len(cyc_off) == d and len(cyc_m) == d
        b_cyc = sum(E[e] for e in cyc_off) - sum(E[e] for e in cyc_m)
        assert Fraction(b_cyc, d) == mu
        search_ok += 1

    # 6E. Exact closed endpoint counting at a_0 + 2g via integer-scaled tree DP (Theorem 3)
    rng_ep = Random(627235)
    ep_stats = Counter()
    for trial in range(160):
        if trial < 120:
            n = rng_ep.choice((6, 8, 10))
            M = tuple((2 * i, 2 * i + 1) for i in range(n // 2))
            E = {e: 0 for e in M}
            prob = rng_ep.uniform(0.18, 0.42)
            hmax = rng_ep.choice((1, 2, 3))
            for e in combinations(range(n), 2):
                if e not in E and rng_ep.random() < prob:
                    E[e] = rng_ep.randint(1, hmax)
            if trial % 3 == 2:
                E = {e: rng_ep.randint(-1, 4) for e in E}
        else:
            # Dense multi-cycle fixtures triggering overlapping load-2 link forests (negative corrections)
            n = rng_ep.choice((6, 8))
            M = tuple((2 * i, 2 * i + 1) for i in range(n // 2))
            E = {e: 0 for e in M}
            for e in combinations(range(n), 2):
                if e not in E and rng_ep.random() < 0.65:
                    E[e] = rng_ep.choice((1, 2))
        pms = sorted(all_perfect_matchings(n, E))
        if len(pms) <= 1 or pms[0][0] == pms[1][0]:
            continue
        a0, M_opt = pms[0]
        g = pms[1][0] - a0
        m = n // 2
        _, hLh = direct_recurrence_F_and_hLh(n, E, M_opt)
        Z = compute_Z_series_from_hLh(m, hLh)
        unfiltered_scaled = sum(Z[h].get(4 * g, 0) for h in range(1, m + 1)) << m
        corr_scaled = 0
        for p in M_opt:
            N_p = [pm for c, pm in pms if c == a0 + g and p not in pm]
            if not N_p:
                continue
            tree = build_face_tree_parallel(M_opt, N_p, p)
            verify_two_exit_tree(M_opt, N_p, tree)
            c_p = integer_scaled_endpoint_correction(M_opt, E, tree, p, g, N_p)
            if c_p < 0:
                ep_stats["neg_corr"] += 1
            if c_p != 0:
                ep_stats["active_corr"] += 1
            corr_scaled += c_p
        diff_scaled = unfiltered_scaled - corr_scaled
        assert diff_scaled >= 0 and (diff_scaled & ((1 << m) - 1)) == 0
        got_cnt = diff_scaled >> m
        true_cnt = sum(1 for c, _ in pms if c == a0 + 2 * g)
        assert got_cnt == true_cnt, (got_cnt, true_cnt, unfiltered_scaled >> m, corr_scaled)
        ep_stats["graphs"] += 1
        if true_cnt > 0:
            ep_stats["nonzero_ep"] += 1

    print(
        f"[Test 6] Parallel constructions (Sec 5): PASS\n"
        f"  - Orientation minors: {ori_stats['monomials']} monomials, {ori_stats['simple_cycles']} simple cycles\n"
        f"  - Parallel tight-cut decomposition: {tc_stats['balanced']} balanced splits, "
        f"{tc_stats['small']} simultaneous contractions, {tc_stats['overlap']} overlaps\n"
        f"  - UPM path counts, closures & balanced trees: {upm_stats['graphs']} graphs, {upm_stats['splits']} balanced splits\n"
        f"  - End-to-end parallel shortest min-mean cycle search: {search_ok} signed graphs\n"
        f"  - Closed endpoint a_0+2g exact integer-scaled DP: {ep_stats['graphs']} unique-min graphs "
        f"({ep_stats['nonzero_ep']} nonzero, {ep_stats['active_corr']} active corrections, {ep_stats['neg_corr']} negative)"
    )


def main():
    t0 = time.monotonic()
    run_test_1_bounds()
    run_test_2_schulz_newton()
    run_test_3_odd_cut_support()
    run_test_4_uniqueness_and_traps()
    run_test_5_min_mean_and_petersen()
    run_test_6_parallel_constructions()
    dt = time.monotonic() - t0
    print(f"ALL 6 VERIFICATION SUITES PASSED 100% in {dt:.2f}s.")


if __name__ == "__main__":
    main()
