// Standalone, zero-shared-code exact C++/GMP verifier for all 9 blow-up dual lower bound witnesses (q = 4..12).
// Compile: g++ -O3 -std=c++20 verify_witnesses_gmp.cpp -lgmpxx -lgmp -o verify_witnesses_gmp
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

static long nCk(int n, int k) {
    if (k < 0 || k > n) return 0;
    long long r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return r;
}

// Exact exhaustive independent set search (returns true iff an independent set of size `need` exists)
bool has_indep_dfs(int m, const u64 adj[64][64], int depth, int need, int cur[16], u64 cand) {
    int rem = need - depth;
    if (rem == 0) return true;
    if (__builtin_popcountll(cand) < rem) return false;
    if (rem == 1) return true;
    while (cand) {
        int v = __builtin_ctzll(cand);
        cand &= cand - 1;
        u64 nc = cand;
        for (int i = 0; i < depth; i++) nc &= ~adj[cur[i]][v];
        if (__builtin_popcountll(nc) >= rem - 1) {
            cur[depth] = v;
            if (has_indep_dfs(m, adj, depth + 1, need, cur, nc)) return true;
        }
        if (__builtin_popcountll(cand) < rem) break;
    }
    return false;
}

bool has_indep_containing(int m, const u64 adj[64][64], int init_d, const int init_v[4], int need) {
    if (need <= init_d) return true;
    u64 all_mask = (m == 64) ? ~u64(0) : ((u64(1) << m) - 1);
    u64 cand = all_mask;
    int cur[16];
    for (int i = 0; i < init_d; i++) {
        cur[i] = init_v[i];
        cand &= ~bit(init_v[i]);
    }
    for (int i = 0; i < init_d; i++)
        for (int j = i + 1; j < init_d; j++)
            cand &= ~adj[init_v[i]][init_v[j]];
    return has_indep_dfs(m, adj, init_d, need, cur, cand);
}

// Direct exhaustive clique-by-clique verification in exact GMP for small (m, q)
void verify_exhaustive_cliques_gmp(int m, int q, const vector<array<int,3>>& forb_list,
                                   const map<array<int,3>, mpz_class>& y_map,
                                   mpz_class expected_slope_ord, mpz_class expected_int_ord) {
    vector<uint8_t> is_forb(m * m * m, 0);
    for (int i = 0; i < m; i++) is_forb[(i * m + i) * m + i] = 1;
    for (auto t : forb_list) {
        int p[3] = {t[0], t[1], t[2]};
        sort(p, p + 3);
        do { is_forb[(p[0] * m + p[1]) * m + p[2]] = 1; } while (next_permutation(p, p + 3));
    }

    // Recompute exact D over all pairs (a <= b)
    int D_max = 0;
    for (int a = 0; a < m; a++)
        for (int b = a; b < m; b++) {
            int cnt = 0;
            for (int c = 0; c < m; c++) if (is_forb[(a * m + b) * m + c]) cnt++;
            D_max = max(D_max, cnt);
        }

    // Compute exact slope_ord and intercept_ord over all allowed triples
    vector<array<int,3>> allowed;
    map<array<int,3>, int> t2id;
    mpz_class slope_ord = 0, rep_ord = 0;
    for (int a = 0; a < m; a++)
        for (int b = a; b < m; b++)
            for (int c = b; c < m; c++) {
                if (is_forb[(a * m + b) * m + c]) continue;
                array<int,3> t = {a, b, c};
                int mult = (a < b && b < c) ? 6 : 3;
                mpz_class yv = y_map.count(t) ? y_map.at(t) : mpz_class(0);
                slope_ord += mpz_class(mult) * yv;
                if (a == b || b == c) rep_ord += mpz_class(mult) * yv;
                t2id[t] = (int)allowed.size();
                allowed.push_back(t);
            }
    mpz_class int_ord = -rep_ord;
    assert(slope_ord == expected_slope_ord);
    assert(int_ord == expected_int_ord);
    assert(slope_ord < 0);
    assert(2 * slope_ord + int_ord < 0);

    // Exhaustively enumerate ALL allowed q-cliques (multisets with mult <= 2)
    vector<uint8_t> covered(allowed.size(), 0);
    long long n_cliques = 0;
    bool min_init = false;
    mpz_class min_dot = 0;
    int Q[16];

    function<void(int, int, int)> dfs = [&](int pos, int start_v, int prev_cnt) {
        if (pos == q) {
            n_cliques++;
            mpz_class dot = 0;
            for (int i = 0; i < q; i++)
                for (int j = i + 1; j < q; j++)
                    for (int k = j + 1; k < q; k++) {
                        array<int,3> t = {Q[i], Q[j], Q[k]};
                        covered[t2id.at(t)] = 1;
                        auto it = y_map.find(t);
                        if (it != y_map.end()) dot += it->second;
                    }
            assert(dot >= 0);
            if (!min_init || dot < min_dot) { min_dot = dot; min_init = true; }
            return;
        }
        for (int v = start_v; v < m; v++) {
            int ncnt = (pos > 0 && v == Q[pos - 1]) ? (prev_cnt + 1) : 1;
            if (ncnt > 2) continue;
            bool ok = true;
            for (int i = 0; i < pos && ok; i++)
                for (int j = i + 1; j < pos; j++)
                    if (is_forb[(Q[i] * m + Q[j]) * m + v]) { ok = false; break; }
            if (!ok) continue;
            Q[pos] = v;
            dfs(pos + 1, v, ncnt);
        }
    };
    dfs(0, 0, 0);

    int n_cov = 0;
    for (auto x : covered) n_cov += x;
    assert(n_cov == (int)allowed.size());
    cout << "    [EXHAUSTIVE GMP CLIQUE CHECK] D=" << D_max << " allowed_rows=" << allowed.size()
         << " covered=" << n_cov << "/" << allowed.size() << " cliques=" << n_cliques
         << " min(c.y)=" << min_dot << " slope=" << slope_ord << " int=" << int_ord << " -> PASS\n";
}

int main(int argc, char **argv) {
    string path = argc > 1 ? argv[1] : "data/record_witnesses_q4_to_q12.json";
    ifstream ifs(path);
    assert(ifs.good());
    string content((istreambuf_iterator<char>(ifs)), istreambuf_iterator<char>());
    JParser parser{content, 0};
    JVal root = parser.parse();
    assert(root.type == JVal::ARR && root.arr.size() == 9);

    cout << "=== EXACT C++/GMP INDEPENDENT VERIFICATION OF ALL 9 RECORD WITNESSES (q = 4..12) ===\n";
    for (const auto &rec : root.arr) {
        int q = (int)rec["q"].num;
        string kind = rec["kind"].str;
        string fam = rec["family"].str;
        int m = (int)rec["base_size"].num;
        int D = (int)rec["D"].num;
        int lb_num = (int)rec["lower_bound_num"].num;
        int lb_den = (int)rec["lower_bound_den"].num;
        mpz_class slope_exp((long)rec["slope_ord"].num);
        mpz_class int_exp((long)rec["intercept_ord"].num);

        int g = std::gcd(m - D, m);
        assert((m - D) / g == lb_num && m / g == lb_den);

        cout << "Verifying q=" << q << " (" << fam << "): m=" << m << ", D=" << D
             << " -> delta_2*(K_" << q << "^(3)) >= " << lb_num << "/" << lb_den << "\n";

        if (kind == "full_lp_dual") {
            vector<array<int,3>> forb;
            for (const auto &t : rec["missing_triples"].arr)
                forb.push_back({(int)t[0].num, (int)t[1].num, (int)t[2].num});
            map<array<int,3>, mpz_class> y_map;
            for (const auto &kv : rec["dual_by_row"].arr) {
                array<int,3> t = {(int)kv[0][0].num, (int)kv[0][1].num, (int)kv[0][2].num};
                sort(t.begin(), t.end());
                y_map[t] = mpz_class((long)kv[1].num);
            }
            verify_exhaustive_cliques_gmp(m, q, forb, y_map, slope_exp, int_exp);
        } else {
            assert(kind == "disjoint_union_8type_dual");
            int m0 = (int)rec["m0"].num;
            int t = (int)rec["t_isolated"].num;
            int alpha0 = (int)rec["alpha0"].num;
            assert(m == m0 + t && m0 <= 64);

            u64 adj[64][64]; memset(adj, 0, sizeof(adj));
            int codeg[64][64]; memset(codeg, 0, sizeof(codeg));
            set<array<int,3>> B0_set;
            vector<array<int,3>> B0_vec;
            for (const auto &tr : rec["base_triples_B0"].arr) {
                int a = (int)tr[0].num, b = (int)tr[1].num, c = (int)tr[2].num;
                assert(0 <= a && a < b && b < c && c < m0);
                array<int,3> arr = {a, b, c};
                assert(B0_set.insert(arr).second);
                B0_vec.push_back(arr);
                adj[a][b] |= bit(c); adj[b][a] |= bit(c);
                adj[a][c] |= bit(b); adj[c][a] |= bit(b);
                adj[b][c] |= bit(a); adj[c][b] |= bit(a);
                codeg[a][b]++; codeg[b][a]++;
                codeg[a][c]++; codeg[c][a]++;
                codeg[b][c]++; codeg[c][b]++;
            }
            int maxD = 1;
            for (int a = 0; a < m0; a++)
                for (int b = a + 1; b < m0; b++)
                    maxD = max(maxD, codeg[a][b]);
            assert(maxD == D);

            int cur_v[16];
            u64 all_mask = (m0 == 64) ? ~u64(0) : ((u64(1) << m0) - 1);
            bool has_larger = has_indep_dfs(m0, adj, 0, alpha0 + 1, cur_v, all_mask);
            assert(!has_larger);

            int need_in = max(0, (q - 2 * t + 1) / 2);
            for (int a = 0; a < m0; a++) {
                for (int b = a + 1; b < m0; b++) {
                    int init2[4] = {a, b, 0, 0};
                    assert(has_indep_containing(m0, adj, 2, init2, max(2, need_in)));
                    for (int c = b + 1; c < m0; c++) {
                        if (adj[a][b] & bit(c)) continue;
                        int init3[4] = {a, b, c, 0};
                        assert(has_indep_containing(m0, adj, 3, init3, max(3, need_in)));
                    }
                }
            }
            assert(2 * alpha0 + 2 * t >= q);
            assert(has_indep_dfs(m0, adj, 0, max(1, (q - 2 * t + 1) / 2), cur_v, all_mask));

            mpz_class y8[8];
            for (int i = 0; i < 8; i++) y8[i] = mpz_class((long)rec["y8"][i].num);
            int n_profiles = 0;
            bool min_init = false;
            mpz_class min_prof_dot = 0;
            for (int k_in = 0; k_in <= q; k_in++) {
                int k_ext = q - k_in;
                for (int r2_in = 0; r2_in <= k_in / 2; r2_in++) {
                    if (k_in - r2_in > min(m0, alpha0)) continue;
                    for (int r2_ext = 0; r2_ext <= k_ext / 2; r2_ext++) {
                        if (k_ext - r2_ext > t) continue;
                        long c_in_rep   = (k_in >= 3) ? (long)r2_in * (k_in - 2) : 0;
                        long c_in_dist  = (k_in >= 3) ? (nCk(k_in, 3) - c_in_rep) : 0;
                        long c_cross21  = (nCk(k_in, 2) - r2_in) * k_ext;
                        long c_cross21r = (long)r2_in * k_ext;
                        long c_cross12  = (long)k_in * (nCk(k_ext, 2) - r2_ext);
                        long c_cross12r = (long)k_in * r2_ext;
                        long c_ext_rep  = (k_ext >= 3) ? (long)r2_ext * (k_ext - 2) : 0;
                        long c_ext_dist = (k_ext >= 3) ? (nCk(k_ext, 3) - c_ext_rep) : 0;
                        assert(c_in_dist + c_in_rep + c_cross21 + c_cross21r + c_cross12 + c_cross12r + c_ext_dist + c_ext_rep == nCk(q, 3));
                        mpz_class dot = y8[0]*c_in_dist + y8[1]*c_in_rep + y8[2]*c_cross21 + y8[3]*c_cross21r
                                      + y8[4]*c_cross12 + y8[5]*c_cross12r + y8[6]*c_ext_dist + y8[7]*c_ext_rep;
                        assert(dot >= 0);
                        if (!min_init || dot < min_prof_dot) { min_prof_dot = dot; min_init = true; }
                        n_profiles++;
                    }
                }
            }

            mpz_class b_ord_s3[8] = {
                mpz_class(6) * (nCk(m0, 3) - (long)B0_vec.size()),
                mpz_class(3) * m0 * (m0 - 1),
                mpz_class(6) * nCk(m0, 2) * t,
                mpz_class(3) * m0 * t,
                mpz_class(6) * m0 * nCk(t, 2),
                mpz_class(3) * m0 * t,
                mpz_class(6) * nCk(t, 3),
                mpz_class(3) * t * (t - 1)
            };
            int is_rep[8] = {0, 1, 0, 1, 0, 1, 0, 1};
            mpz_class slope_ord = 0, rep_ord = 0;
            for (int i = 0; i < 8; i++) {
                slope_ord += b_ord_s3[i] * y8[i];
                if (is_rep[i]) rep_ord += b_ord_s3[i] * y8[i];
            }
            mpz_class int_ord = -rep_ord;
            assert(slope_ord == slope_exp);
            assert(int_ord == int_exp);
            assert(slope_ord < 0);
            assert(2 * slope_ord + int_ord < 0);
            for (long s : {2L, 3L, 10L, 1000000L}) {
                mpz_class val = mpz_class(s) * mpz_class(s) * (mpz_class(s) * slope_ord + int_ord);
                assert(val < 0);
            }

            cout << "    [EXACT GMP 8-TYPE PROOF] |B0|=" << B0_vec.size() << " maxD=" << maxD
                 << " alpha(B0)<=" << alpha0 << " (exhaustive: 0 indep " << (alpha0+1) << "-sets)"
                 << " all_edges_covered=YES profiles=" << n_profiles
                 << " min(prof.y)=" << min_prof_dot << " slope=" << slope_ord << " int=" << int_ord << " (all s>=2 < 0) -> PASS\n";

            if (q <= 7) {
                map<array<int,3>, mpz_class> y_map;
                for (int a = 0; a < m; a++)
                    for (int b = a; b < m; b++)
                        for (int c = b; c < m; c++) {
                            if (a == b && b == c) continue;
                            array<int,3> tr = {a, b, c};
                            if (B0_set.count(tr)) continue;
                            int n_in = (a < m0) + (b < m0) + (c < m0);
                            bool rep = (a == b || b == c);
                            int tp = (n_in == 3) ? (rep ? 1 : 0)
                                   : (n_in == 2) ? (rep ? 3 : 2)
                                   : (n_in == 1) ? (rep ? 5 : 4)
                                                 : (rep ? 7 : 6);
                            y_map[tr] = y8[tp];
                        }
                verify_exhaustive_cliques_gmp(m, q, B0_vec, y_map, slope_exp, int_exp);
            }
        }
    }
    cout << "ALL 9 RECORD WITNESSES (q = 4..12) INDEPENDENTLY CERTIFIED BY EXACT C++/GMP VERIFIER!\n";
    return 0;
}
