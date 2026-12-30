#!/usr/bin/env python3
"""Standalone pure-Python exact integer verifier for all 5 r=4 Rule-B blow-up dual
lower-bound witnesses (q = 5..9: delta_3*(K_q^(4)) >= 9/10, 13/14, 23/24, 37/38, 45/46).

Zero external dependencies (Python standard library only, exact arbitrary-precision
integer arithmetic, zero floating point).

Usage:
    python3 scripts/verify_r4_witnesses_exact.py [path/to/record_r4_witnesses.json]
"""
from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path


def nck(n: int, k: int) -> int:
    return math.comb(n, k) if 0 <= k <= n else 0


def has_indep4_dfs(
    adj4: list[list[list[int]]], depth: int, need: int, cur: list[int], cand: int
) -> bool:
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
        if depth >= 2:
            for i in range(depth):
                row = adj4[cur[i]][v]
                for j in range(i + 1, depth):
                    nc &= ~row[cur[j]]
        if nc.bit_count() >= rem - 1:
            cur[depth] = v
            if has_indep4_dfs(adj4, depth + 1, need, cur, nc):
                return True
        if cand.bit_count() < rem:
            break
    return False


def has_indep4_containing(
    m0: int, adj4: list[list[list[int]]], init_v: list[int], need: int
) -> bool:
    init_d = len(init_v)
    if need <= init_d:
        return True
    cand = (1 << m0) - 1
    cur = [0] * max(need, init_d)
    for i, v in enumerate(init_v):
        cur[i] = v
        cand &= ~(1 << v)
    for i in range(init_d):
        for j in range(i + 1, init_d):
            row = adj4[init_v[i]][init_v[j]]
            for k in range(j + 1, init_d):
                cand &= ~row[init_v[k]]
    return has_indep4_dfs(adj4, init_d, need, cur, cand)


def verify_alpha_exact(
    m0: int, b0_set: set[tuple[int, int, int, int]], adj4: list[list[list[int]]], alpha0: int
) -> str:
    """Verify alpha(B0) == alpha0.

    If B0 is the exact affine plane system AG(d, 2) = {{a,b,c,d} : a^b^c^d = 0} on m0 = 2^d
    vertices, every triple {a,b,c} completes uniquely to a^b^c, so an independent set S
    contains no 4-element affine 2-plane (equivalent to all pairwise XORs of S - {s0} being
    distinct after translating s0 to 0). Exploiting translation invariance (fixing 0 in S)
    and exact DFS gives an instant exhaustive proof with zero assumptions.
    """
    is_ag2 = (m0 & (m0 - 1)) == 0 and len(b0_set) == nck(m0, 3) // 4
    if is_ag2:
        # Verify literally every quadruple in B0 has XOR == 0 (hence B0 == AG(d, 2))
        for a, b, c, d in b0_set:
            if (a ^ b ^ c ^ d) != 0:
                is_ag2 = False
                break
    if is_ag2:
        # Since B0 is translation-invariant under bitwise XOR, an independent k-set exists
        # iff one exists containing 0, and by GL(d,2) transitivity on nonzero vectors iff
        # one exists containing {0, 1}. Verify exhaustively by DFS from {0, 1}!
        assert has_indep4_containing(m0, adj4, [0, 1], alpha0)
        assert not has_indep4_containing(m0, adj4, [0, 1], alpha0 + 1)
        return f"exact AG(d,2) XOR-symmetry DFS: 0 indep {alpha0 + 1}-sets"
    all_mask = (1 << m0) - 1
    assert has_indep4_dfs(adj4, 0, alpha0, [0] * alpha0, all_mask)
    assert not has_indep4_dfs(adj4, 0, alpha0 + 1, [0] * (alpha0 + 1), all_mask)
    return f"exhaustive DFS: 0 indep {alpha0 + 1}-sets"


def classify_edge_15(a: int, b: int, c: int, d: int, m0: int) -> int:
    cnt: dict[int, int] = {}
    for x in (a, b, c, d):
        cnt[x] = cnt.get(x, 0) + 1
    if len(cnt) == 4:
        n_in = int(a < m0) + int(b < m0) + int(c < m0) + int(d < m0)
        return 4 - n_in
    if len(cnt) == 3:
        dup = -1
        s_in = 0
        for lbl, c_ in cnt.items():
            if c_ == 2:
                dup = lbl
            elif lbl < m0:
                s_in += 1
        assert dup >= 0
        return (5 if dup < m0 else 8) + (2 - s_in)
    assert len(cnt) == 2
    trip = sing = -1
    for lbl, c_ in cnt.items():
        if c_ == 3:
            trip = lbl
        else:
            assert c_ == 1
            sing = lbl
    if trip < m0 and sing < m0:
        return 11
    if trip < m0 and sing >= m0:
        return 12
    if trip >= m0 and sing < m0:
        return 13
    return 14


def verify_exhaustive_cliques_r4(
    m: int,
    m0: int,
    q: int,
    b0_set: set[tuple[int, int, int, int]],
    adj4: list[list[list[int]]],
    y15: list[int],
) -> None:
    allowed_rows: list[tuple[int, int, int, int]] = []
    row_id: dict[tuple[int, int, int, int], int] = {}
    for a in range(m):
        for b in range(a, m):
            for c in range(b, m):
                for d in range(c, m):
                    if a == d or (a == b and c == d):
                        continue
                    if a < b < c < d and (a, b, c, d) in b0_set:
                        continue
                    tr = (a, b, c, d)
                    row_id[tr] = len(allowed_rows)
                    allowed_rows.append(tr)

    covered = [False] * len(allowed_rows)
    n_cliques = 0
    min_dot: int | None = None
    Q = [0] * q

    def dfs(pos: int, start_v: int, prev_cnt: int, n_rep_parts: int) -> None:
        nonlocal n_cliques, min_dot
        if pos == q:
            n_cliques += 1
            dot = 0
            for i in range(q):
                qi = Q[i]
                for j in range(i + 1, q):
                    qj = Q[j]
                    for k in range(j + 1, q):
                        qk = Q[k]
                        for l in range(k + 1, q):
                            tr = (qi, qj, qk, Q[l])
                            covered[row_id[tr]] = True
                            dot += y15[classify_edge_15(qi, qj, qk, Q[l], m0)]
            assert dot >= 0
            if min_dot is None or dot < min_dot:
                min_dot = dot
            return
        for v in range(start_v, m):
            same = pos > 0 and v == Q[pos - 1]
            ncnt = prev_cnt + 1 if same else 1
            if ncnt > 3:
                continue
            nrep = n_rep_parts + (1 if ncnt == 2 else 0)
            if nrep > 1:
                continue
            ok = True
            if not same and v < m0:
                dprev = [Q[i] for i in range(pos) if Q[i] < m0 and (i == 0 or Q[i] != Q[i - 1])]
                nd = len(dprev)
                bit_v = 1 << v
                for i in range(nd):
                    for j in range(i + 1, nd):
                        row = adj4[dprev[i]][dprev[j]]
                        for k in range(j + 1, nd):
                            if row[dprev[k]] & bit_v:
                                ok = False
                                break
                        if not ok:
                            break
                    if not ok:
                        break
            if not ok:
                continue
            Q[pos] = v
            dfs(pos + 1, v, ncnt, nrep)

    dfs(0, 0, 0, 0)
    assert all(covered)
    assert min_dot == 0
    print(
        f"    [EXHAUSTIVE EXACT CLIQUE CHECK] allowed_rows={len(allowed_rows)} "
        f"covered={len(allowed_rows)}/{len(allowed_rows)} cliques={n_cliques} "
        f"min(c.y)={min_dot} -> PASS"
    )


def main() -> None:
    if sys.version_info < (3, 10):
        raise SystemExit(
            f"verify_r4_witnesses_exact.py requires Python 3.10+ (found {sys.version.split()[0]})"
        )
    t0 = time.perf_counter()
    default_path = Path(__file__).resolve().parent.parent / "data" / "record_r4_witnesses.json"
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else default_path
    with path.open("r", encoding="utf-8") as fh:
        records = json.load(fh)
    assert isinstance(records, list) and len(records) == 5

    print("=== EXACT PURE-PYTHON VERIFICATION OF ALL 5 r=4 RECORD WITNESSES (q = 5..9) ===")
    alpha_cache: dict[tuple[int, int, int], str] = {}
    for rec in records:
        q = int(rec["q"])
        assert int(rec["r"]) == 4
        assert rec["kind"] == "disjoint_union_ruleB_15type_dual"
        fam = rec["family"]
        m = int(rec["base_size"])
        m0 = int(rec["m0"])
        t = int(rec["t_isolated"])
        D = int(rec["D"])
        alpha0 = int(rec["alpha0"])
        lb_num = int(rec["lower_bound_num"])
        lb_den = int(rec["lower_bound_den"])
        s0_exp = int(rec["part_size_at_least"])
        A_exp = int(rec["poly_ord_A_s4"])
        B_exp = int(rec["poly_ord_B_s3"])
        C_exp = int(rec["poly_ord_C_s2"])

        assert m == m0 + t and D >= 1
        g = math.gcd(m - D, m)
        assert (m - D) // g == lb_num and m // g == lb_den

        print(
            f"Verifying q={q} ({fam}): m={m} (m0={m0}, t={t}), D={D} -> "
            f"delta_3*(K_{q}^(4)) >= {lb_num}/{lb_den}"
        )

        # 1. Verify B0 and exact triple codegree <= D
        adj4 = [[[0] * m0 for _ in range(m0)] for _ in range(m0)]
        codeg3: dict[tuple[int, int, int], int] = {}
        b0_set: set[tuple[int, int, int, int]] = set()
        for qd in rec["base_quads_B0"]:
            a, b, c, d = map(int, qd)
            assert 0 <= a < b < c < d < m0
            tup = (a, b, c, d)
            assert tup not in b0_set
            b0_set.add(tup)
            verts = (a, b, c, d)
            for p in range(4):
                w = verts[p]
                tr = tuple(verts[j] for j in range(4) if j != p)
                bw = 1 << w
                x, y, z = tr
                adj4[x][y][z] |= bw
                adj4[x][z][y] |= bw
                adj4[y][x][z] |= bw
                adj4[y][z][x] |= bw
                adj4[z][x][y] |= bw
                adj4[z][y][x] |= bw
                codeg3[tr] = codeg3.get(tr, 0) + 1
        max_d = max(codeg3.values(), default=0)
        assert max_d == D

        # 2. Exact independence number alpha(B0) == alpha0
        cache_key = (m0, len(b0_set), alpha0)
        if cache_key not in alpha_cache:
            alpha_cache[cache_key] = verify_alpha_exact(m0, b0_set, adj4, alpha0)
        alpha_msg = alpha_cache[cache_key]

        # 3. 100% allowed-4-edge coverage for all s >= 3
        assert alpha0 + t + 2 >= q
        need_in = max(0, q - 2 - t)
        if need_in > 0:
            assert has_indep4_dfs(adj4, 0, need_in, [0] * need_in, (1 << m0) - 1)
        for a in range(m0):
            assert has_indep4_containing(m0, adj4, [a], max(1, need_in))
            for b in range(a + 1, m0):
                assert has_indep4_containing(m0, adj4, [a, b], max(2, need_in))
                for c in range(b + 1, m0):
                    assert has_indep4_containing(m0, adj4, [a, b, c], max(3, need_in))
                    if need_in > 4:
                        for d in range(c + 1, m0):
                            if (adj4[a][b][c] >> d) & 1:
                                continue
                            assert has_indep4_containing(m0, adj4, [a, b, c, d], need_in)

        # 4. Exact 15-type Rule-B profile dual verification
        y15 = [int(v) for v in rec["y15"]]
        assert len(y15) == 15
        N_type = [
            nck(m0, 4) - len(b0_set),
            nck(m0, 3) * t,
            nck(m0, 2) * nck(t, 2),
            m0 * nck(t, 3),
            nck(t, 4),
            m0 * nck(m0 - 1, 2),
            m0 * (m0 - 1) * t,
            m0 * nck(t, 2),
            t * nck(m0, 2),
            t * (t - 1) * m0 if t >= 2 else 0,
            t * nck(t - 1, 2) if t >= 3 else 0,
            m0 * (m0 - 1),
            m0 * t,
            t * m0,
            t * (t - 1) if t >= 2 else 0,
        ]

        type_cov = [False] * 15
        n_profiles = 0
        min_prof_dot: int | None = None

        def check_prof(c: list[int]) -> None:
            nonlocal n_profiles, min_prof_dot
            assert sum(c) == nck(q, 4)
            dot = 0
            for idx in range(15):
                if c[idx] > 0:
                    type_cov[idx] = True
                dot += c[idx] * y15[idx]
            assert dot >= 0, f"Profile violation: dot={dot}"
            if min_prof_dot is None or dot < min_prof_dot:
                min_prof_dot = dot
            n_profiles += 1

        for k_in in range(q + 1):
            k_ext = q - k_in
            if k_in <= min(m0, alpha0) and k_ext <= t:
                c = [0] * 15
                c[0] = nck(k_in, 4)
                c[1] = nck(k_in, 3) * k_ext
                c[2] = nck(k_in, 2) * nck(k_ext, 2)
                c[3] = k_in * nck(k_ext, 3)
                c[4] = nck(k_ext, 4)
                check_prof(c)
            for mult in (2, 3):
                if k_in >= mult and (k_in - (mult - 1)) <= min(m0, alpha0) and k_ext <= t:
                    u, b = k_in - mult, k_ext
                    c = [0] * 15
                    c[0] = nck(u, 4) + mult * nck(u, 3)
                    c[1] = (nck(u, 3) + mult * nck(u, 2)) * b
                    c[2] = (nck(u, 2) + mult * u) * nck(b, 2)
                    c[3] = (u + mult) * nck(b, 3)
                    c[4] = nck(b, 4)
                    c2 = nck(mult, 2)
                    c[5] = c2 * nck(u, 2)
                    c[6] = c2 * u * b
                    c[7] = c2 * nck(b, 2)
                    if mult == 3:
                        c[11] = u
                        c[12] = b
                    check_prof(c)
            for mult in (2, 3):
                if k_ext >= mult and k_in <= min(m0, alpha0) and (k_ext - (mult - 1)) <= t:
                    a, v = k_in, k_ext - mult
                    c = [0] * 15
                    c[0] = nck(a, 4)
                    c[1] = nck(a, 3) * (v + mult)
                    c[2] = nck(a, 2) * (nck(v, 2) + mult * v)
                    c[3] = a * (nck(v, 3) + mult * nck(v, 2))
                    c[4] = nck(v, 4) + mult * nck(v, 3)
                    c2 = nck(mult, 2)
                    c[8] = c2 * nck(a, 2)
                    c[9] = c2 * a * v
                    c[10] = c2 * nck(v, 2)
                    if mult == 3:
                        c[13] = a
                        c[14] = v
                    check_prof(c)

        for idx in range(15):
            if N_type[idx] > 0:
                assert type_cov[idx]

        # 5. Exact ordered polynomial negativity for all s >= s0
        A_ord = B_ord = C_ord = 0
        for idx in range(5):
            A_ord += 24 * N_type[idx] * y15[idx]
        for idx in range(5, 11):
            A_ord += 12 * N_type[idx] * y15[idx]
            B_ord += -12 * N_type[idx] * y15[idx]
        for idx in range(11, 15):
            A_ord += 4 * N_type[idx] * y15[idx]
            B_ord += -12 * N_type[idx] * y15[idx]
            C_ord += 8 * N_type[idx] * y15[idx]
        assert A_ord == A_exp and B_ord == B_exp and C_ord == C_exp
        assert A_ord < 0
        assert A_ord * s0_exp * s0_exp + B_ord * s0_exp + C_ord < 0
        assert 2 * A_ord * s0_exp + B_ord <= 0
        for s in (3, 4, 10, 10**6):
            if s >= s0_exp:
                assert s * s * (A_ord * s * s + B_ord * s + C_ord) < 0

        print(
            f"    [EXACT 15-TYPE PROOF] |B0|={len(b0_set)} maxD={max_d} alpha(B0)={alpha0} "
            f"({alpha_msg}) all_edges_covered=YES profiles={n_profiles} "
            f"min(prof.y)={min_prof_dot} poly=({A_ord},{B_ord},{C_ord}) (all s>={s0_exp} < 0) -> PASS"
        )

        # 6. Exhaustive clique-by-clique cross-check for q = 5, 6
        if q <= 6:
            verify_exhaustive_cliques_r4(m, m0, q, b0_set, adj4, y15)

    elapsed = time.perf_counter() - t0
    print(
        f"ALL 5 r=4 RECORD WITNESSES (q = 5..9) CERTIFIED IN EXACT PYTHON ARITHMETIC ({elapsed:.3f}s)!"
    )


if __name__ == "__main__":
    main()
