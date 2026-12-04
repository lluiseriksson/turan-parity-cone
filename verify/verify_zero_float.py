"""AST-audited, strict-import-whitelisted, zero-float pure-stdlib verifier
for the Universal Parity-Barrier Bound on H_k^r:
    pi(H_k^r) <= B(r, k) = (k - 2)/r - (2k - r - 3) / (k r (r + 2))
for all odd r >= 3 and all even k with (r + 5)/2 <= k <= r + 1.

Uses ONLY exact Python integer arithmetic (zero floats, zero true division).
"""

import ast
import itertools
import math
import pathlib
import random
import sys

ALLOWED_IMPORTS = frozenset({"ast", "itertools", "math", "pathlib", "random", "sys"})


def self_audit_ast() -> None:
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=__file__)
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name not in ALLOWED_IMPORTS:
                    raise RuntimeError(f"Disallowed import: {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            raise RuntimeError(f"Disallowed from-import: {node.module}")
        elif isinstance(node, ast.Div):
            raise RuntimeError("Disallowed true-division operator '/' found in AST")
        elif isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            raise RuntimeError(f"Disallowed float literal: {node.value}")
        elif isinstance(node, ast.Name) and node.id == "float":
            raise RuntimeError("Disallowed reference to float")
    print("[AST AUDIT] PASSED: strict stdlib whitelist, zero floats, zero '/'.")


def M_int(r: int, k: int) -> int:
    return (r + 2) * k * k - 2 * (r + 3) * k + (r + 3)


def Bden_int(r: int, k: int) -> int:
    return k * r * (r + 2)


def gamma_num_int(r: int, k: int) -> int:
    return k * (r + 2) - r


def local_excess_scaled(r: int, k: int, twoE: int, S2: int) -> int:
    m = M_int(r, k)
    gn = gamma_num_int(r, k)
    return (
        -r * m * twoE
        + k * (r + 2) * (twoE * twoE + twoE - 3 * S2)
        + gn * ((r + 3) * S2 - (r + 1) * twoE - twoE * twoE)
    )


def diag_gap_scaled(r: int, k: int, a: int) -> int:
    return a * (2 * M_int(r, k) - r * gamma_num_int(r, k) - r * a)


def verify_cone_grid() -> None:
    count = 0
    for r in range(3, 200, 2):
        for k in range(4, r + 2, 2):
            if 2 * k < r + 5:
                continue
            count += 1
            m = M_int(r, k)
            bd = Bden_int(r, k)
            gn = gamma_num_int(r, k)
            assert m > 0 and bd > 0 and gn > 0
            # Strict Sidorenko gap
            assert (k - 2) * bd - m * r == (2 * k - r - 3) * r > 0
            assert m < bd
            # S2 coefficient positivity
            s2_coef = r * (k * (r + 2) - r - 3)
            assert s2_coef > 0
            # Case 1 and Case 2 exact boundary identities
            D = k - 1
            for twoE in (0, (r + 1) * D):
                assert local_excess_scaled(r, k, twoE, D * twoE) == 0
            for d0 in (0, k - 2):
                assert (
                    local_excess_scaled(
                        r, k, (r + 1) * D + d0, (r + 1) * D * D + d0 * d0
                    )
                    == 0
                )
            # Diagonal nonnegativity for every a in 0..k-1
            for a in range(k):
                assert diag_gap_scaled(r, k, a) >= 0
    print(f"[CONE GRID] PASSED: verified all {count} pairs (odd r <= 199, even k in cone).")


def verify_exhaustive_n5() -> None:
    """Exhaustive check over ALL 2^10 = 1,024 labeled simple graphs on 5 vertices (r=3, k=4)."""
    n = 5
    r, k, D = 3, 4, 3
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    checked = 0
    max_excess = -10**18
    for mask in range(1 << len(pairs)):
        adj = [[0] * n for _ in range(n)]
        deg = [0] * n
        for idx, (u, v) in enumerate(pairs):
            if (mask >> idx) & 1:
                adj[u][v] = adj[v][u] = 1
                deg[u] += 1
                deg[v] += 1
        if max(deg) > D:
            continue
        checked += 1
        twoE = sum(deg)
        S2 = sum(d * d for d in deg)
        assert twoE % 2 == 0 and twoE <= n * D - 1
        # Check exact wedge and pair-product identities directly from adjacency matrix
        wedge_sum = 0
        prod_sum = 0
        for u in range(n):
            for v in range(n):
                if u == v:
                    continue
                c_uv = sum(adj[u][w] * adj[v][w] for w in range(n))
                wedge_sum += c_uv
                prod_sum += (deg[u] - adj[u][v]) * (deg[v] - adj[u][v])
        assert wedge_sum == S2 - twoE
        assert prod_sum == twoE * twoE + twoE - 3 * S2
        ex = local_excess_scaled(r, k, twoE, S2)
        assert ex <= 0
        if ex > max_excess:
            max_excess = ex
    assert checked == 768 and max_excess == 0
    print(f"[EXHAUSTIVE n=5] PASSED: all {checked} graphs with Delta <= 3 verified (max excess = {max_excess}).")


def verify_exhaustive_n7() -> None:
    """Exhaustive check over ALL 2^21 = 2,097,152 labeled simple graphs on 7 vertices (r=5, k=6)."""
    n = 7
    r, k, D = 5, 6, 5
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    # Precompute incident bitmasks per vertex for speed
    inc_mask = [0] * n
    for idx, (u, v) in enumerate(pairs):
        bit = 1 << idx
        inc_mask[u] |= bit
        inc_mask[v] |= bit
    checked = 0
    max_excess = -10**18
    for mask in range(1 << 21):
        d0 = (mask & inc_mask[0]).bit_count()
        if d0 > D:
            continue
        d1 = (mask & inc_mask[1]).bit_count()
        if d1 > D:
            continue
        d2 = (mask & inc_mask[2]).bit_count()
        if d2 > D:
            continue
        d3 = (mask & inc_mask[3]).bit_count()
        if d3 > D:
            continue
        d4 = (mask & inc_mask[4]).bit_count()
        if d4 > D:
            continue
        d5 = (mask & inc_mask[5]).bit_count()
        if d5 > D:
            continue
        d6 = (mask & inc_mask[6]).bit_count()
        if d6 > D:
            continue
        checked += 1
        twoE = d0 + d1 + d2 + d3 + d4 + d5 + d6
        S2 = d0 * d0 + d1 * d1 + d2 * d2 + d3 * d3 + d4 * d4 + d5 * d5 + d6 * d6
        ex = local_excess_scaled(r, k, twoE, S2)
        if ex > 0:
            raise AssertionError(f"Violation at mask={mask}: twoE={twoE}, S2={S2}, ex={ex}")
        if ex > max_excess:
            max_excess = ex
    assert max_excess == 0
    print(f"[EXHAUSTIVE n=7] PASSED: all {checked:,} graphs with Delta <= 5 verified (max excess = {max_excess}).")


def verify_exact_int_averaging_and_bound() -> None:
    """Pure-integer verification of the global sum-of-squares identity and finite-N bound
    on concrete H_k^r-free hypergraphs (r=3,k=4,N=6,7; r=5,k=6,N=7,8; r=7,k=6,N=9)."""
    rng = random.Random(20261204)
    cases = [(3, 4, 6), (3, 4, 7), (5, 6, 7), (5, 6, 8), (7, 6, 9)]
    for r, k, N in cases:
        verts = list(range(N))
        rsets = list(itertools.combinations(verts, r))
        # Build a maximal-ish H_k^r-free hypergraph greedily
        order = list(rsets)
        rng.shuffle(order)
        edges = set()
        # Track edge counts in every (r+1)-subset
        rp1_counts = {s: 0 for s in itertools.combinations(verts, r + 1)}
        for e in order:
            e_set = set(e)
            exts = [tuple(sorted(e_set | {v})) for v in verts if v not in e_set]
            if all(rp1_counts[s] + 1 < k for s in exts):
                edges.add(e)
                for s in exts:
                    rp1_counts[s] += 1
        eH = len(edges)
        binomNr = math.comb(N, r)

        # Multiply everything by 2 * r * M * Bden to stay 100% pure integer!
        # Recall:
        #   m=0 weight on flag size a: v(a) = (r*B - a) / (r * sqrt(B)), so v(a)*v(b) = (r*B - a)*(r*B - b) / (r^2 * B)
        #   Since r*B = M / (k*(r+2)), let L = k*(r+2), so r*B - a = (M - L*a) / L,
        #   and 1 / (r^2 * B) = L / (r * M).
        #   Thus v(a)*v(b) = (M - L*a)*(M - L*b) / (r * M * L).
        #   And m=1 weight: gamma * sum_{w in R} (1[w in A] - a/r)*(1[w in B] - b/r)
        #   with gamma = gn / M:
        #   scaled by r^2 * M * L:
        #     m=0 scaled term: r * (M - L*a) * (M - L*b)
        #     m=1 scaled term: gn * L * sum_{w in R} (r * 1[w in A] - a) * (r * 1[w in B] - b)
        #   Both are EXACT INTEGERS!
        m = M_int(r, k)
        bd = Bden_int(r, k)
        gn = gamma_num_int(r, k)
        L = k * (r + 2)
        scale = r * r * m * L  # strictly positive integer

        sq_scaled = 0
        diag_scaled = 0
        for R in rsets:
            R_set = set(R)
            others = [u for u in verts if u not in R_set]
            flags = {}
            for u in others:
                fl = set()
                for w in R:
                    if tuple(sorted((R_set - {w}) | {u})) in edges:
                        fl.add(w)
                flags[u] = fl
            # m = 0 square
            s0 = sum(m - L * len(flags[u]) for u in others)
            sq_scaled += r * s0 * s0
            diag_scaled += r * sum((m - L * len(flags[u])) ** 2 for u in others)
            # m = 1 squares
            for w in R:
                sw = sum((r if w in flags[u] else 0) - len(flags[u]) for u in others)
                sq_scaled += gn * L * sw * sw
                diag_scaled += gn * L * sum(
                    ((r if w in flags[u] else 0) - len(flags[u])) ** 2 for u in others
                )

        offdiag_scaled = sq_scaled - diag_scaled
        assert sq_scaled >= 0

        # Check diagonal bound: diag_scaled <= scale * (N - r) * binomNr * B = r * m * m * (N - r) * binomNr
        # Check: scale * B = (r^2 * m * L) * (m / (r * L)) = r * m * m!
        assert diag_scaled <= r * m * m * (N - r) * binomNr

        # Compute exact sum of localExcessScaled over all (r+2)-subsets W!
        sum_local_ex = 0
        for W in itertools.combinations(verts, r + 2):
            W_set = set(W)
            deg = [0] * (r + 2)
            for i in range(r + 2):
                for j in range(i + 1, r + 2):
                    if tuple(sorted(W_set - {W[i], W[j]})) in edges:
                        deg[i] += 1
                        deg[j] += 1
            assert max(deg) <= k - 1
            twoE = sum(deg)
            S2 = sum(d * d for d in deg)
            ex = local_excess_scaled(r, k, twoE, S2)
            assert ex <= 0
            sum_local_ex += ex

        # Exact algebraic bridge between global offdiag_scaled and sum_local_ex!
        # Wait: offdiag = 2 * sum_W Psi_loc(W), and localExcessScaled = 2*r*m*(E_W + Psi_loc(W) - B*Npair)
        # => 2*r*m*(sum_W E_W - B*Npair*C(N,r+2)) + r*m*offdiag = sum_local_ex
        # Multiply by r*L (= Bden):
        #   2*r*m*Bden*(C(N-r,2)*eH) - 2*r*m*m*(C(N-r,2)*binomNr) + offdiag_scaled = Bden * sum_local_ex!
        cNr2 = (N - r) * (N - r - 1) // 2
        lhs_bridge = 2 * r * m * bd * cNr2 * eH - 2 * r * m * m * cNr2 * binomNr + offdiag_scaled
        rhs_bridge = bd * sum_local_ex
        assert lhs_bridge == rhs_bridge, f"Bridge mismatch: {lhs_bridge} != {rhs_bridge}"

        # Finally check the main finite-N bound directly!
        assert (N - r - 1) * bd * eH <= (N - r) * m * binomNr
        print(
            f"[FINITE-N EXACT] (r={r}, k={k}, N={N}): eH={eH}/{binomNr}, "
            f"bridge exact={lhs_bridge == rhs_bridge}, finite-N bound PASSED."
        )


def verify_landmarks() -> None:
    landmarks = [
        (7, 6, 107, 189, 116),
        (9, 8, 131, 198, 142),
        (11, 10, 47, 65, 185),
        (13, 12, 448, 585, 239),
        (15, 14, 1423, 1785, 301),
        (17, 16, 1061, 1292, 372),
        (11, 8, 311, 572, 324),
        (13, 10, 46, 75, 314),
        (15, 12, 113, 170, 356),
        (15, 10, 679, 1275, 696),
    ]
    for r, k, num, den, n_cross in landmarks:
        m = M_int(r, k)
        bd = Bden_int(r, k)
        g = math.gcd(m, bd)
        assert m // g == num and bd // g == den, f"Mismatch for ({r},{k}): {m//g}/{bd//g}"
        assert num * r < (k - 2) * den
        # Verify exact minimal crossover n_cross: beats (k-2)/r at n_cross, does NOT at n_cross - 1
        assert (2 * k - r - 3) * (n_cross - r - 1) > m
        assert (2 * k - r - 3) * (n_cross - 1 - r - 1) <= m
    print(f"[LANDMARKS] PASSED: all {len(landmarks)} landmark rationals and exact crossovers verified.")


def main() -> None:
    self_audit_ast()
    verify_cone_grid()
    verify_exhaustive_n5()
    verify_exhaustive_n7()
    verify_exact_int_averaging_and_bound()
    verify_landmarks()
    print("ALL ZERO-FLOAT PURE-INTEGER VERIFICATION CHECKS PASSED 100%.")


if __name__ == "__main__":
    main()
