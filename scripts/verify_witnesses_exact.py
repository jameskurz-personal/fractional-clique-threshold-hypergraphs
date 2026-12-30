#!/usr/bin/env python3
"""Standalone pure-Python exact integer verifier for all 9 blow-up dual lower-bound
witnesses (q = 4..12) in Theorem 3.

Zero external dependencies (Python standard library only, exact arbitrary-precision
integer arithmetic, zero floating point).

Usage:
    python3 scripts/verify_witnesses_exact.py [path/to/record_witnesses_q4_to_q12.json]
"""
from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path


def nck(n: int, k: int) -> int:
    return math.comb(n, k) if 0 <= k <= n else 0


def has_indep_dfs(adj: list[list[int]], depth: int, need: int, cur: list[int], cand: int) -> bool:
    rem = need - depth
    if rem == 0:
        return True
    if cand.bit_count() < rem:
        return False
    if rem == 1:
        return True
    while cand:
        lsb = cand & -cand
        v = lsb.bit_length() - 1
        cand ^= lsb
        nc = cand
        for i in range(depth):
            nc &= ~adj[cur[i]][v]
        if nc.bit_count() >= rem - 1:
            cur[depth] = v
            if has_indep_dfs(adj, depth + 1, need, cur, nc):
                return True
        if cand.bit_count() < rem:
            break
    return False


def has_indep_containing(m: int, adj: list[list[int]], init_v: list[int], need: int) -> bool:
    init_d = len(init_v)
    if need <= init_d:
        return True
    cand = (1 << m) - 1
    cur = [0] * max(need, init_d)
    for i, v in enumerate(init_v):
        cur[i] = v
        cand &= ~(1 << v)
    for i in range(init_d):
        for j in range(i + 1, init_d):
            cand &= ~adj[init_v[i]][init_v[j]]
    return has_indep_dfs(adj, init_d, need, cur, cand)


def verify_exhaustive_cliques(
    m: int,
    q: int,
    forb_list: list[tuple[int, int, int]],
    y_map: dict[tuple[int, int, int], int],
    expected_slope_ord: int,
    expected_int_ord: int,
    expected_D: int,
) -> tuple[int, int]:
    """Exhaustively enumerate every allowed q-clique multiset (multiplicity <= 2)
    and verify 100% allowed-triple coverage and c . y >= 0 in exact integer arithmetic."""
    is_forb = [[[False] * m for _ in range(m)] for _ in range(m)]
    for i in range(m):
        is_forb[i][i][i] = True
    for a, b, c in forb_list:
        for x, y, z in (
            (a, b, c),
            (a, c, b),
            (b, a, c),
            (b, c, a),
            (c, a, b),
            (c, b, a),
        ):
            is_forb[x][y][z] = True

    d_max = 0
    for a in range(m):
        for b in range(a, m):
            cnt = sum(1 for c in range(m) if is_forb[a][b][c])
            if cnt > d_max:
                d_max = cnt
    assert d_max == expected_D, f"Expected D={expected_D}, got {d_max}"

    allowed: list[tuple[int, int, int]] = []
    t2id: dict[tuple[int, int, int], int] = {}
    slope_ord = 0
    rep_ord = 0
    for a in range(m):
        for b in range(a, m):
            for c in range(b, m):
                if is_forb[a][b][c]:
                    continue
                tr = (a, b, c)
                mult = 6 if (a < b < c) else 3
                yv = y_map.get(tr, 0)
                slope_ord += mult * yv
                if a == b or b == c:
                    rep_ord += mult * yv
                t2id[tr] = len(allowed)
                allowed.append(tr)
    int_ord = -rep_ord
    assert slope_ord == expected_slope_ord, f"slope mismatch: {slope_ord} != {expected_slope_ord}"
    assert int_ord == expected_int_ord, f"intercept mismatch: {int_ord} != {expected_int_ord}"
    assert slope_ord < 0 and 2 * slope_ord + int_ord < 0

    covered = [False] * len(allowed)
    n_cliques = 0
    min_dot: int | None = None
    Q = [0] * q

    def dfs(pos: int, start_v: int, prev_cnt: int) -> None:
        nonlocal n_cliques, min_dot
        if pos == q:
            n_cliques += 1
            dot = 0
            for i in range(q):
                qi = Q[i]
                for j in range(i + 1, q):
                    qj = Q[j]
                    for k in range(j + 1, q):
                        tr = (qi, qj, Q[k])
                        covered[t2id[tr]] = True
                        dot += y_map.get(tr, 0)
            assert dot >= 0, f"Dual violation dot={dot} < 0 on clique {Q}"
            if min_dot is None or dot < min_dot:
                min_dot = dot
            return
        for v in range(start_v, m):
            ncnt = prev_cnt + 1 if (pos > 0 and v == Q[pos - 1]) else 1
            if ncnt > 2:
                continue
            ok = True
            for i in range(pos):
                row_i = is_forb[Q[i]]
                for j in range(i + 1, pos):
                    if row_i[Q[j]][v]:
                        ok = False
                        break
                if not ok:
                    break
            if not ok:
                continue
            Q[pos] = v
            dfs(pos + 1, v, ncnt)

    dfs(0, 0, 0)
    assert all(covered), f"Uncovered allowed triples: {covered.count(False)}"
    assert min_dot is not None and min_dot == 0
    print(
        f"    [EXHAUSTIVE EXACT CLIQUE CHECK] D={d_max} allowed_rows={len(allowed)} "
        f"covered={len(allowed)}/{len(allowed)} cliques={n_cliques} min(c.y)={min_dot} "
        f"slope={slope_ord} int={int_ord} -> PASS"
    )
    return len(allowed), n_cliques


def main() -> None:
    if sys.version_info < (3, 10):
        raise SystemExit(
            f"verify_witnesses_exact.py requires Python 3.10+ (found {sys.version.split()[0]})"
        )
    t0 = time.perf_counter()
    default_path = Path(__file__).resolve().parent.parent / "data" / "record_witnesses_q4_to_q12.json"
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else default_path
    with path.open("r", encoding="utf-8") as fh:
        records = json.load(fh)
    assert isinstance(records, list) and len(records) == 9

    print("=== EXACT PURE-PYTHON VERIFICATION OF ALL 9 RECORD WITNESSES (q = 4..12) ===")
    for rec in records:
        q = int(rec["q"])
        kind = rec["kind"]
        fam = rec["family"]
        m = int(rec["base_size"])
        D = int(rec["D"])
        lb_num = int(rec["lower_bound_num"])
        lb_den = int(rec["lower_bound_den"])
        slope_exp = int(rec["slope_ord"])
        int_exp = int(rec["intercept_ord"])

        g = math.gcd(m - D, m)
        assert (m - D) // g == lb_num and m // g == lb_den

        print(
            f"Verifying q={q} ({fam}): m={m}, D={D} -> "
            f"delta_2*(K_{q}^(3)) >= {lb_num}/{lb_den}"
        )

        if kind == "full_lp_dual":
            forb = [tuple(sorted(map(int, tr))) for tr in rec["missing_triples"]]
            y_map = {tuple(sorted(map(int, kv[0]))): int(kv[1]) for kv in rec["dual_by_row"]}
            verify_exhaustive_cliques(m, q, forb, y_map, slope_exp, int_exp, D)
        else:
            assert kind == "disjoint_union_8type_dual"
            m0 = int(rec["m0"])
            t = int(rec["t_isolated"])
            alpha0 = int(rec["alpha0"])
            assert m == m0 + t

            adj = [[0] * m0 for _ in range(m0)]
            codeg = [[0] * m0 for _ in range(m0)]
            b0_set: set[tuple[int, int, int]] = set()
            b0_list: list[tuple[int, int, int]] = []
            for tr in rec["base_triples_B0"]:
                a, b, c = int(tr[0]), int(tr[1]), int(tr[2])
                assert 0 <= a < b < c < m0
                tup = (a, b, c)
                assert tup not in b0_set
                b0_set.add(tup)
                b0_list.append(tup)
                adj[a][b] |= 1 << c
                adj[b][a] |= 1 << c
                adj[a][c] |= 1 << b
                adj[c][a] |= 1 << b
                adj[b][c] |= 1 << a
                adj[c][b] |= 1 << a
                codeg[a][b] += 1
                codeg[b][a] += 1
                codeg[a][c] += 1
                codeg[c][a] += 1
                codeg[b][c] += 1
                codeg[c][b] += 1

            max_d = max(
                [1] + [codeg[a][b] for a in range(m0) for b in range(a + 1, m0)]
            )
            assert max_d == D

            # 1. Exhaustive proof that alpha(B0) <= alpha0
            cur_v = [0] * (alpha0 + 1)
            all_mask = (1 << m0) - 1
            assert not has_indep_dfs(adj, 0, alpha0 + 1, cur_v, all_mask), (
                f"Found independent set of size {alpha0 + 1} in B0!"
            )

            # 2. Proof that every allowed triple type in H_s (s >= 2) is covered by an allowed q-clique
            need_in = max(0, (q - 2 * t + 1) // 2)
            for a in range(m0):
                for b in range(a + 1, m0):
                    assert has_indep_containing(m0, adj, [a, b], max(2, need_in))
                    for c in range(b + 1, m0):
                        if (adj[a][b] >> c) & 1:
                            continue
                        assert has_indep_containing(m0, adj, [a, b, c], max(3, need_in))
            assert 2 * alpha0 + 2 * t >= q
            assert has_indep_dfs(adj, 0, max(1, need_in), [0] * max(1, need_in), all_mask)

            # 3. Exact 8-type profile dual verification
            y8 = [int(v) for v in rec["y8"]]
            assert len(y8) == 8
            n_profiles = 0
            min_prof_dot: int | None = None
            for k_in in range(q + 1):
                k_ext = q - k_in
                for r2_in in range(k_in // 2 + 1):
                    if k_in - r2_in > min(m0, alpha0):
                        continue
                    for r2_ext in range(k_ext // 2 + 1):
                        if k_ext - r2_ext > t:
                            continue
                        c_in_rep = r2_in * (k_in - 2) if k_in >= 3 else 0
                        c_in_dist = nck(k_in, 3) - c_in_rep if k_in >= 3 else 0
                        c_cross21 = (nck(k_in, 2) - r2_in) * k_ext
                        c_cross21r = r2_in * k_ext
                        c_cross12 = k_in * (nck(k_ext, 2) - r2_ext)
                        c_cross12r = k_in * r2_ext
                        c_ext_rep = r2_ext * (k_ext - 2) if k_ext >= 3 else 0
                        c_ext_dist = nck(k_ext, 3) - c_ext_rep if k_ext >= 3 else 0
                        c_vec = (
                            c_in_dist,
                            c_in_rep,
                            c_cross21,
                            c_cross21r,
                            c_cross12,
                            c_cross12r,
                            c_ext_dist,
                            c_ext_rep,
                        )
                        assert sum(c_vec) == nck(q, 3)
                        dot = sum(ci * yi for ci, yi in zip(c_vec, y8))
                        assert dot >= 0, f"Profile violation: {dot}"
                        if min_prof_dot is None or dot < min_prof_dot:
                            min_prof_dot = dot
                        n_profiles += 1

            # 4. Exact finite ordered target evaluation for all s >= 2
            b_ord_s3 = (
                6 * (nck(m0, 3) - len(b0_list)),
                3 * m0 * (m0 - 1),
                6 * nck(m0, 2) * t,
                3 * m0 * t,
                6 * m0 * nck(t, 2),
                3 * m0 * t,
                6 * nck(t, 3),
                3 * t * (t - 1),
            )
            is_rep = (0, 1, 0, 1, 0, 1, 0, 1)
            slope_ord = sum(b * y for b, y in zip(b_ord_s3, y8))
            rep_ord = sum(b * y for b, y, rep in zip(b_ord_s3, y8, is_rep) if rep)
            int_ord = -rep_ord
            assert slope_ord == slope_exp
            assert int_ord == int_exp
            assert slope_ord < 0
            assert 2 * slope_ord + int_ord < 0
            for s in (2, 3, 10, 10**6):
                assert s * s * (s * slope_ord + int_ord) < 0

            print(
                f"    [EXACT 8-TYPE PROOF] |B0|={len(b0_list)} maxD={max_d} "
                f"alpha(B0)<={alpha0} (exhaustive: 0 indep {alpha0 + 1}-sets) "
                f"all_edges_covered=YES profiles={n_profiles} min(prof.y)={min_prof_dot} "
                f"slope={slope_ord} int={int_ord} (all s>=2 < 0) -> PASS"
            )

            # 5. Direct exhaustive clique-by-clique cross-check for q <= 7
            if q <= 7:
                y_map = {}
                for a in range(m):
                    for b in range(a, m):
                        for c in range(b, m):
                            if a == b == c:
                                continue
                            tr = (a, b, c)
                            if tr in b0_set:
                                continue
                            n_in = int(a < m0) + int(b < m0) + int(c < m0)
                            rep = a == b or b == c
                            tp = (
                                (1 if rep else 0)
                                if n_in == 3
                                else (3 if rep else 2)
                                if n_in == 2
                                else (5 if rep else 4)
                                if n_in == 1
                                else (7 if rep else 6)
                            )
                            y_map[tr] = y8[tp]
                verify_exhaustive_cliques(m, q, b0_list, y_map, slope_exp, int_exp, D)

    elapsed = time.perf_counter() - t0
    print(
        f"ALL 9 RECORD WITNESSES (q = 4..12) CERTIFIED IN EXACT PYTHON ARITHMETIC ({elapsed:.3f}s)!"
    )


if __name__ == "__main__":
    main()
