// Standalone, zero-shared-code exact C++/GMP verifier for all 5 r=4 Rule-B blow-up dual witnesses (q = 5..9).
// Compile: g++ -O3 -std=c++20 verify_r4_witnesses_gmp.cpp -lgmpxx -lgmp -o verify_r4_witnesses_gmp
#include <bits/stdc++.h>
#include <gmpxx.h>
using namespace std;

using u64 = uint64_t;
static inline u64 bit(int x) { return u64(1) << x; }

// Minimal self-contained JSON parser (no external dependencies)
struct JVal {
    enum Type { NUM, STR, ARR, OBJ } type = NUM;
    long long num = 0;
    string str;
    vector<JVal> arr;
    map<string, JVal> obj;
    const JVal& operator[](const string& k) const { return obj.at(k); }
    const JVal& operator[](size_t i) const { return arr.at(i); }
};

struct JParser {
    const string &s;
    size_t i = 0;
    void ws() { while (i < s.size() && isspace((unsigned char)s[i])) i++; }
    JVal parse() {
        ws();
        if (s[i] == '{') {
            JVal v; v.type = JVal::OBJ; i++; ws();
            if (s[i] == '}') { i++; return v; }
            while (true) {
                ws(); string k = parse_str(); ws(); assert(s[i] == ':'); i++;
                v.obj[k] = parse(); ws();
                if (s[i] == '}') { i++; break; }
                assert(s[i] == ','); i++;
            }
            return v;
        }
        if (s[i] == '[') {
            JVal v; v.type = JVal::ARR; i++; ws();
            if (s[i] == ']') { i++; return v; }
            while (true) {
                v.arr.push_back(parse()); ws();
                if (s[i] == ']') { i++; break; }
                assert(s[i] == ','); i++;
            }
            return v;
        }
        if (s[i] == '"') { JVal v; v.type = JVal::STR; v.str = parse_str(); return v; }
        JVal v; v.type = JVal::NUM;
        size_t j = i;
        if (s[j] == '-') j++;
        while (j < s.size() && isdigit((unsigned char)s[j])) j++;
        v.num = stoll(s.substr(i, j - i));
        i = j;
        return v;
    }
    string parse_str() {
        assert(s[i] == '"'); i++;
        string r;
        while (s[i] != '"') { r.push_back(s[i++]); }
        i++;
        return r;
    }
};

static long long nCk(int n, int k) {
    if (k < 0 || k > n) return 0;
    long long r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return r;
}

static constexpr int MAXM0 = 64;
static u64 adj4[MAXM0][MAXM0][MAXM0];

// Exhaustive exact independent-set DFS for 4-uniform hypergraph on m0 <= 64 vertices
bool has_indep4_dfs(int depth, int need, int cur[16], u64 cand) {
    int rem = need - depth;
    if (rem == 0) return true;
    if (__builtin_popcountll(cand) < rem) return false;
    if (rem == 1) return true;
    while (cand) {
        int v = __builtin_ctzll(cand);
        cand &= cand - 1;
        u64 nc = cand;
        if (depth >= 2) {
            for (int i = 0; i < depth; i++) {
                const u64 *row = adj4[cur[i]][v];
                for (int j = i + 1; j < depth; j++) nc &= ~row[cur[j]];
            }
        }
        if (__builtin_popcountll(nc) >= rem - 1) {
            cur[depth] = v;
            if (has_indep4_dfs(depth + 1, need, cur, nc)) return true;
        }
        if (__builtin_popcountll(cand) < rem) break;
    }
    return false;
}

bool has_indep4_containing(int m0, int init_d, const int init_v[4], int need) {
    if (need <= init_d) return true;
    u64 all_mask = (m0 == 64) ? ~u64(0) : ((u64(1) << m0) - 1);
    u64 cand = all_mask;
    int cur[16];
    for (int i = 0; i < init_d; i++) {
        cur[i] = init_v[i];
        cand &= ~bit(init_v[i]);
    }
    // Remove any vertex completing a forbidden 4-edge with a triple in init_v
    for (int i = 0; i < init_d; i++)
        for (int j = i + 1; j < init_d; j++)
            for (int k = j + 1; k < init_d; k++)
                cand &= ~adj4[init_v[i]][init_v[j]][init_v[k]];
    return has_indep4_dfs(init_d, need, cur, cand);
}

// Map an allowed 4-edge multiset (sorted 4 labels in 0..m-1, not (4), not (2,2), not in B0) to its exact type 0..14
int classify_edge_15(int a, int b, int c, int d, int m0) {
    // Check multiplicities
    int v[4] = {a, b, c, d};
    map<int, int> cnt;
    for (int x : v) cnt[x]++;
    if (cnt.size() == 4) {
        int n_in = (a < m0) + (b < m0) + (c < m0) + (d < m0);
        return 4 - n_in; // 40->0, 31->1, 22->2, 13->3, 04->4
    }
    if (cnt.size() == 3) {
        int dup = -1, s_in = 0;
        for (auto &[lbl, c_] : cnt) {
            if (c_ == 2) dup = lbl;
            else if (lbl < m0) s_in++;
        }
        assert(dup >= 0);
        if (dup < m0) return 5 + (2 - s_in); // 20->5, 11->6, 02->7
        else return 8 + (2 - s_in);          // 20->8, 11->9, 02->10
    }
    assert(cnt.size() == 2);
    int trip = -1, sing = -1;
    for (auto &[lbl, c_] : cnt) {
        if (c_ == 3) trip = lbl;
        else { assert(c_ == 1); sing = lbl; }
    }
    assert(trip >= 0 && sing >= 0);
    if (trip < m0 && sing < m0) return 11;
    if (trip < m0 && sing >= m0) return 12;
    if (trip >= m0 && sing < m0) return 13;
    return 14;
}

// Concrete finite-graph vertex-level verification at part size s (checks ALL C(ms,3) triples AND exact sum over ALL C(ms,4) edges!)
void verify_concrete_Hs_gmp(int m, int m0, int D, int s, const set<array<int,4>> &B0_set,
                            const mpz_class y15[15], mpz_class A_ord, mpz_class B_ord, mpz_class C_ord) {
    int N = m * s;
    auto is_allowed_edge = [&](int u, int v, int w, int z) -> bool {
        int L[4] = {u / s, v / s, w / s, z / s};
        sort(L, L + 4);
        if (L[0] == L[3]) return false;                      // (4)
        if (L[0] == L[1] && L[2] == L[3]) return false;      // (2,2)
        if (L[0] < L[1] && L[1] < L[2] && L[2] < L[3]) {
            if (B0_set.count({L[0], L[1], L[2], L[3]})) return false;
        }
        return true;
    };

    // 1. Check exact minimum triple codegree over ALL C(N, 3) triples
    int min_codeg = N;
    int max_miss = 0;
    for (int u = 0; u < N; u++)
        for (int v = u + 1; v < N; v++)
            for (int w = v + 1; w < N; w++) {
                int miss = 0;
                for (int z = 0; z < N; z++) {
                    if (z == u || z == v || z == w) continue;
                    if (!is_allowed_edge(u, v, w, z)) miss++;
                }
                max_miss = max(max_miss, miss);
                min_codeg = min(min_codeg, (N - 3) - miss);
            }
    assert(max_miss <= D * s);
    assert(min_codeg >= (m - D) * s - 3);

    // 2. Sum y(e) over ALL concrete allowed 4-edges of H_s in exact GMP
    mpz_class total_y = 0;
    long long n_edges = 0;
    for (int u = 0; u < N; u++)
        for (int v = u + 1; v < N; v++)
            for (int w = v + 1; w < N; w++)
                for (int z = w + 1; z < N; z++) {
                    if (!is_allowed_edge(u, v, w, z)) continue;
                    int L[4] = {u / s, v / s, w / s, z / s};
                    sort(L, L + 4);
                    total_y += y15[classify_edge_15(L[0], L[1], L[2], L[3], m0)];
                    n_edges++;
                }
    mpz_class s_mp(s);
    mpz_class poly_val = s_mp * s_mp * (A_ord * s_mp * s_mp + B_ord * s_mp + C_ord);
    assert(mpz_class(24) * total_y == poly_val);
    assert(total_y < 0);
    cout << "    [CONCRETE FINITE H_" << s << " CHECK] N=" << N << " triples=" << nCk(N,3)
         << " max_miss=" << max_miss << "<=" << (D*s) << " min_codeg=" << min_codeg
         << " allowed_edges=" << n_edges << " 24*sum(y)=" << (mpz_class(24)*total_y)
         << " == poly(s) < 0 -> PASS\n";
}

// Exhaustive clique-by-clique GMP cross-check over all allowed Rule-B q-clique label multisets
void verify_exhaustive_cliques_r4_gmp(int m, int m0, int q, const set<array<int,4>> &B0_set, const mpz_class y15[15]) {
    vector<array<int,4>> allowed_rows;
    map<array<int,4>, int> row_id;
    for (int a = 0; a < m; a++)
        for (int b = a; b < m; b++)
            for (int c = b; c < m; c++)
                for (int d = c; d < m; d++) {
                    if (a == d) continue;                      // (4)
                    if (a == b && c == d) continue;            // (2,2)
                    if (a < b && b < c && c < d && B0_set.count({a,b,c,d})) continue;
                    array<int,4> t = {a,b,c,d};
                    row_id[t] = (int)allowed_rows.size();
                    allowed_rows.push_back(t);
                }
    vector<uint8_t> covered(allowed_rows.size(), 0);
    long long n_cliques = 0;
    bool min_init = false;
    mpz_class min_dot = 0;
    int Q[16];

    function<void(int, int, int, int)> dfs = [&](int pos, int start_v, int prev_cnt, int n_rep_parts) {
        if (pos == q) {
            n_cliques++;
            mpz_class dot = 0;
            for (int i = 0; i < q; i++)
                for (int j = i + 1; j < q; j++)
                    for (int k = j + 1; k < q; k++)
                        for (int l = k + 1; l < q; l++) {
                            array<int,4> t = {Q[i], Q[j], Q[k], Q[l]};
                            covered[row_id.at(t)] = 1;
                            dot += y15[classify_edge_15(t[0], t[1], t[2], t[3], m0)];
                        }
            assert(dot >= 0);
            if (!min_init || dot < min_dot) { min_dot = dot; min_init = true; }
            return;
        }
        for (int v = start_v; v < m; v++) {
            bool same = (pos > 0 && v == Q[pos - 1]);
            int ncnt = same ? (prev_cnt + 1) : 1;
            if (ncnt > 3) continue; // (4) forbidden
            int nrep = n_rep_parts + (ncnt == 2 ? 1 : 0);
            if (nrep > 1) continue; // (2,2) forbidden -> at most 1 part has mult >= 2
            // Check no forbidden 4-edge in B0 with distinct vertices already chosen
            bool ok = true;
            if (!same && v < m0) {
                // Collect distinct earlier vertices in B0
                int dprev[16], nd = 0;
                for (int i = 0; i < pos; i++)
                    if (Q[i] < m0 && (i == 0 || Q[i] != Q[i - 1])) dprev[nd++] = Q[i];
                for (int i = 0; i < nd && ok; i++)
                    for (int j = i + 1; j < nd && ok; j++)
                        for (int k = j + 1; k < nd; k++)
                            if (adj4[dprev[i]][dprev[j]][dprev[k]] & bit(v)) { ok = false; break; }
            }
            if (!ok) continue;
            Q[pos] = v;
            dfs(pos + 1, v, ncnt, nrep);
        }
    };
    dfs(0, 0, 0, 0);

    int n_cov = 0;
    for (auto x : covered) n_cov += x;
    assert(n_cov == (int)allowed_rows.size());
    cout << "    [EXHAUSTIVE GMP CLIQUE CHECK] allowed_rows=" << allowed_rows.size()
         << " covered=" << n_cov << "/" << allowed_rows.size()
         << " cliques=" << n_cliques << " min(c.y)=" << min_dot << " -> PASS\n";
}

int main(int argc, char **argv) {
    string path = argc > 1 ? argv[1] : "data/record_r4_witnesses.json";
    ifstream ifs(path);
    assert(ifs.good());
    string content((istreambuf_iterator<char>(ifs)), istreambuf_iterator<char>());
    JParser parser{content, 0};
    JVal root = parser.parse();
    assert(root.type == JVal::ARR && root.arr.size() == 5);

    cout << "=== EXACT C++/GMP INDEPENDENT VERIFICATION OF ALL 5 r=4 RECORD WITNESSES (q = 5..9) ===\n";
    for (const auto &rec : root.arr) {
        int q = (int)rec["q"].num;
        int r = (int)rec["r"].num;
        assert(r == 4);
        string kind = rec["kind"].str;
        assert(kind == "disjoint_union_ruleB_15type_dual");
        string fam = rec["family"].str;
        int m = (int)rec["base_size"].num;
        int m0 = (int)rec["m0"].num;
        int t = (int)rec["t_isolated"].num;
        int D = (int)rec["D"].num;
        int alpha0 = (int)rec["alpha0"].num;
        int lb_num = (int)rec["lower_bound_num"].num;
        int lb_den = (int)rec["lower_bound_den"].num;
        int s0_exp = (int)rec["part_size_at_least"].num;
        mpz_class A_exp((long)rec["poly_ord_A_s4"].num);
        mpz_class B_exp((long)rec["poly_ord_B_s3"].num);
        mpz_class C_exp((long)rec["poly_ord_C_s2"].num);

        assert(m == m0 + t && m0 <= MAXM0 && D >= 1);
        int g = std::gcd(m - D, m);
        assert((m - D) / g == lb_num && m / g == lb_den);

        cout << "\nVerifying q=" << q << " (" << fam << "): m=" << m << " (m0=" << m0 << ", t=" << t
             << "), D=" << D << " -> delta_3*(K_" << q << "^(4)) >= " << lb_num << "/" << lb_den << "\n";

        // 1. Load B0 and verify exact max triple codegree <= D over ALL triples
        memset(adj4, 0, sizeof(adj4));
        static int codeg3[MAXM0][MAXM0][MAXM0];
        memset(codeg3, 0, sizeof(codeg3));
        set<array<int,4>> B0_set;
        for (const auto &qd : rec["base_quads_B0"].arr) {
            int a = (int)qd[0].num, b = (int)qd[1].num, c = (int)qd[2].num, d = (int)qd[3].num;
            assert(0 <= a && a < b && b < c && c < d && d < m0);
            assert(B0_set.insert({a, b, c, d}).second);
            int v[4] = {a, b, c, d};
            for (int p = 0; p < 4; p++) {
                int w = v[p], tr[3], k = 0;
                for (int j = 0; j < 4; j++) if (j != p) tr[k++] = v[j];
                u64 bw = bit(w);
                adj4[tr[0]][tr[1]][tr[2]] |= bw; adj4[tr[0]][tr[2]][tr[1]] |= bw;
                adj4[tr[1]][tr[0]][tr[2]] |= bw; adj4[tr[1]][tr[2]][tr[0]] |= bw;
                adj4[tr[2]][tr[0]][tr[1]] |= bw; adj4[tr[2]][tr[1]][tr[0]] |= bw;
                codeg3[tr[0]][tr[1]][tr[2]]++;
            }
        }
        int maxD_B0 = 0;
        for (int a = 0; a < m0; a++)
            for (int b = a + 1; b < m0; b++)
                for (int c = b + 1; c < m0; c++)
                    maxD_B0 = max(maxD_B0, codeg3[a][b][c]);
        // Rule B missing triple codegrees:
        //   (3):     s - 3 <= D*s
        //   (2,1):   s - 1 <= D*s  (only (2,2) forbidden; (3,1) and (2,1,1) allowed)
        //   (1,1,1): maxD_B0 * s <= D*s
        assert(maxD_B0 == D);
        assert(1 <= D);

        // 2. Exhaustive bitmask proof that alpha(B0) == alpha0 (0 independent (alpha0+1)-sets!)
        int cur_v[16];
        u64 all_mask = (m0 == 64) ? ~u64(0) : ((u64(1) << m0) - 1);
        assert(!has_indep4_dfs(0, alpha0 + 1, cur_v, all_mask));
        assert(has_indep4_dfs(0, alpha0, cur_v, all_mask));

        // 3. Complete 100% allowed-4-edge coverage proof for ALL s >= 3:
        // Any allowed 4-edge e in H_s can extend to a q-clique by:
        //  - (1,1,1,1) with d_in in B0, d_ext in E_t (d_in+d_ext=4): triple 1 part (+2 vertices),
        //    add all remaining E_t parts -> need e \cap B0 to extend to indep set of size max(d_in, q - 2 - t) in B0.
        //  - (2,1,1) with d_in in B0, d_ext in E_t (d_in+d_ext=3): triple the mult-2 part (+1 vertex),
        //    add remaining E_t parts -> need e \cap B0 to extend to indep set of size max(d_in, q - 2 - t) in B0.
        //  - (3,1) with d_in in B0, d_ext in E_t (d_in+d_ext=2): already has mult-3 part,
        //    add remaining E_t parts -> need e \cap B0 to extend to indep set of size max(d_in, q - 2 - t) in B0.
        assert(alpha0 + t + 2 >= q);
        int need_in = max(0, q - 2 - t);
        if (need_in > 0) assert(has_indep4_dfs(0, need_in, cur_v, all_mask));
        // Explicitly check every 1-set, 2-set, 3-set, and allowed 4-set in B0 extends to max(size, need_in)
        for (int a = 0; a < m0; a++) {
            int iv1[4] = {a, 0, 0, 0};
            assert(has_indep4_containing(m0, 1, iv1, max(1, need_in)));
            for (int b = a + 1; b < m0; b++) {
                int iv2[4] = {a, b, 0, 0};
                assert(has_indep4_containing(m0, 2, iv2, max(2, need_in)));
                for (int c = b + 1; c < m0; c++) {
                    int iv3[4] = {a, b, c, 0};
                    assert(has_indep4_containing(m0, 3, iv3, max(3, need_in)));
                    if (need_in > 4) {
                        for (int d = c + 1; d < m0; d++) {
                            if (adj4[a][b][c] & bit(d)) continue;
                            int iv4[4] = {a, b, c, d};
                            assert(has_indep4_containing(m0, 4, iv4, need_in));
                        }
                    }
                }
            }
        }

        // 4. Exact GMP 15-type Farkas dual verification across ALL valid Rule-B profiles
        mpz_class y15[15];
        assert(rec["y15"].arr.size() == 15);
        for (int i = 0; i < 15; i++) y15[i] = mpz_class((long)rec["y15"][i].num);

        long long N_type[15] = {
            nCk(m0, 4) - (long long)B0_set.size(),
            nCk(m0, 3) * t,
            nCk(m0, 2) * nCk(t, 2),
            (long long)m0 * nCk(t, 3),
            nCk(t, 4),
            (long long)m0 * nCk(m0 - 1, 2),
            (long long)m0 * (m0 - 1) * t,
            (long long)m0 * nCk(t, 2),
            (long long)t * nCk(m0, 2),
            (t >= 2) ? (long long)t * (t - 1) * m0 : 0LL,
            (t >= 3) ? (long long)t * nCk(t - 1, 2) : 0LL,
            (long long)m0 * (m0 - 1),
            (long long)m0 * t,
            (long long)t * m0,
            (t >= 2) ? (long long)t * (t - 1) : 0LL
        };

        bool type_cov[15] = {};
        int n_profiles = 0;
        bool min_init = false;
        mpz_class min_prof_dot = 0;

        auto check_prof = [&](const long long c[15]) {
            long long sum_c = 0;
            mpz_class dot = 0;
            for (int i = 0; i < 15; i++) {
                sum_c += c[i];
                if (c[i] > 0) type_cov[i] = true;
                dot += mpz_class((long)c[i]) * y15[i];
            }
            assert(sum_c == nCk(q, 4));
            assert(dot >= 0);
            if (!min_init || dot < min_prof_dot) { min_prof_dot = dot; min_init = true; }
            n_profiles++;
        };

        for (int k_in = 0; k_in <= q; k_in++) {
            int k_ext = q - k_in;
            // (a) All distinct parts
            if (k_in <= min(m0, alpha0) && k_ext <= t) {
                long long c[15] = {};
                c[0] = nCk(k_in, 4);
                c[1] = nCk(k_in, 3) * k_ext;
                c[2] = nCk(k_in, 2) * nCk(k_ext, 2);
                c[3] = k_in * nCk(k_ext, 3);
                c[4] = nCk(k_ext, 4);
                check_prof(c);
            }
            // (b) One repeated part in B0 of mult r in {2, 3}
            for (int mult : {2, 3}) {
                if (k_in >= mult && (k_in - (mult - 1)) <= min(m0, alpha0) && k_ext <= t) {
                    int u = k_in - mult, b = k_ext;
                    long long c[15] = {};
                    c[0] = nCk(u, 4) + mult * nCk(u, 3);
                    c[1] = (nCk(u, 3) + mult * nCk(u, 2)) * b;
                    c[2] = (nCk(u, 2) + mult * u) * nCk(b, 2);
                    c[3] = (u + mult) * nCk(b, 3);
                    c[4] = nCk(b, 4);
                    long long c2 = nCk(mult, 2);
                    c[5] = c2 * nCk(u, 2);
                    c[6] = c2 * u * b;
                    c[7] = c2 * nCk(b, 2);
                    if (mult == 3) { c[11] = u; c[12] = b; }
                    check_prof(c);
                }
            }
            // (c) One repeated part in E_t of mult r in {2, 3}
            for (int mult : {2, 3}) {
                if (k_ext >= mult && k_in <= min(m0, alpha0) && (k_ext - (mult - 1)) <= t) {
                    int a = k_in, v = k_ext - mult;
                    long long c[15] = {};
                    c[0] = nCk(a, 4);
                    c[1] = nCk(a, 3) * (v + mult);
                    c[2] = nCk(a, 2) * (nCk(v, 2) + mult * v);
                    c[3] = a * (nCk(v, 3) + mult * nCk(v, 2));
                    c[4] = nCk(v, 4) + mult * nCk(v, 3);
                    long long c2 = nCk(mult, 2);
                    c[8] = c2 * nCk(a, 2);
                    c[9] = c2 * a * v;
                    c[10] = c2 * nCk(v, 2);
                    if (mult == 3) { c[13] = a; c[14] = v; }
                    check_prof(c);
                }
            }
        }
        for (int i = 0; i < 15; i++) {
            if (N_type[i] > 0) assert(type_cov[i]);
        }

        // Exact ordered 4-tuple polynomial b_ord(s) . y = s^2 * (A_ord s^2 + B_ord s + C_ord)
        mpz_class A_ord = 0, B_ord = 0, C_ord = 0;
        for (int i = 0; i < 5; i++) A_ord += mpz_class(24) * mpz_class((long)N_type[i]) * y15[i];
        for (int i = 5; i < 11; i++) {
            A_ord += mpz_class(12) * mpz_class((long)N_type[i]) * y15[i];
            B_ord += mpz_class(-12) * mpz_class((long)N_type[i]) * y15[i];
        }
        for (int i = 11; i < 15; i++) {
            A_ord += mpz_class(4) * mpz_class((long)N_type[i]) * y15[i];
            B_ord += mpz_class(-12) * mpz_class((long)N_type[i]) * y15[i];
            C_ord += mpz_class(8) * mpz_class((long)N_type[i]) * y15[i];
        }
        assert(A_ord == A_exp && B_ord == B_exp && C_ord == C_exp);
        assert(A_ord < 0);
        mpz_class s0_mp(s0_exp);
        // Proves A*s^2 + B*s + C < 0 for ALL real s >= s0 (negative leading coeff, negative at s0, non-positive derivative at s0)
        assert(A_ord * s0_mp * s0_mp + B_ord * s0_mp + C_ord < 0);
        assert(mpz_class(2) * A_ord * s0_mp + B_ord <= 0);
        for (long s : {3L, 4L, 10L, 1000000L}) {
            if (s < s0_exp) continue;
            mpz_class sm(s);
            mpz_class val = sm * sm * (A_ord * sm * sm + B_ord * sm + C_ord);
            assert(val < 0);
        }

        cout << "    [EXACT GMP 15-TYPE PROOF] |B0|=" << B0_set.size() << " maxD=" << maxD_B0
             << " alpha(B0)=" << alpha0 << " (exhaustive: 0 indep " << (alpha0+1) << "-sets)"
             << " all_edges_covered=YES profiles=" << n_profiles << " min(prof.y)=" << min_prof_dot << "\n"
             << "    [EXACT GMP POLY PROOF]    b_ord(s).y = s^2*(" << A_ord << "*s^2 + " << B_ord << "*s + " << C_ord
             << ") < 0 for ALL s>=" << s0_exp << " -> PASS\n";

        // 5. Direct concrete finite H_3 check and exhaustive clique-by-clique GMP check for q = 5, 6
        if (q <= 6) {
            verify_concrete_Hs_gmp(m, m0, D, 3, B0_set, y15, A_ord, B_ord, C_ord);
            verify_exhaustive_cliques_r4_gmp(m, m0, q, B0_set, y15);
        }
    }
    cout << "\nALL 5 r=4 RECORD WITNESSES (q = 5..9) INDEPENDENTLY CERTIFIED BY EXACT C++/GMP VERIFIER!\n";
    return 0;
}
