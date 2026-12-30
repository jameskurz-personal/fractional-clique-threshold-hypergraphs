# The Logarithmic Codegree Threshold for Fractional Clique Decompositions of Dense Hypergraphs

**Author:** James Kurz ([james.kurz@gmail.com](mailto:james.kurz@gmail.com), ORCID [`0009-0005-1784-7675`](https://orcid.org/0009-0005-1784-7675)), Independent Researcher.

How dense must a large $r$-uniform hypergraph be so that its edges can be covered evenly by a nonnegative weighting of its $q$-cliques? Earlier upper bounds on the minimum $(r-1)$-degree threshold $\delta_{r-1}^*(K_q^{(r)})$ reached $1 - \Omega_r(q^{-(r-1+\varepsilon)})$ (Delcourt, Lesgourgues, and Postle, 2025) and the polynomial exponent $1 - \kappa_r / q^{r-1}$ (Kurz, Dec 29, 2026, Zenodo:25760524 / Hexagon:2612.11358v1), leaving a logarithmic gap above the known $K_q^{(r)}$-free blow-up obstruction (Glock, Kühn, Lo, and Osthus; Kostochka, Mubayi, and Verstraëte; Lo and Zhao). This paper closes that logarithmic gap for every fixed uniformity $r \ge 3$.

## Main Results

1. **Sharp asymptotic order for every fixed $r \ge 3$ (Theorem 1.1).** For every fixed integer $r \ge 3$, there exist constants $0 < c_r < C_r$ and an integer $q_0(r)$ such that for all $q \ge q_0(r)$,
   $$1 - C_r \frac{\log q}{q^{r-1}} \;\le\; \delta_{r-1}^*(K_q^{(r)}) \;\le\; 1 - c_r \frac{\log q}{q^{r-1}}.$$
   Every simple $r$-graph on $n \ge n_0(r, q)$ vertices ($n \ge q^{10}$ for $r = 3$ with $c_3 = 10^{-34}$; $n \ge q^{12r}$ for $r \ge 4$) with maximum missing $(r-1)$-degree at most $c_r n \log(q)/q^{r-1}$ admits a fractional $K_q^{(r)}$-decomposition.

2. **Near-perfect integral $K_q^{(r)}$-packings and Glock–Kühn–Osthus constraint (Corollaries 1.2 and 1.3).** Combining Theorem 1.1 with Rödl, Schacht, Siggers, and Tokushige (2007), every $n$-vertex $r$-graph with $\delta_{r-1}(G) \ge (1 - c_r \log q / q^{r-1})n$ contains edge-disjoint copies of $K_q^{(r)}$ covering all but $o(n^r)$ edges, and this logarithmic order is sharp. Together with Lo and Zhao (2018), the thresholds for one copy, a near-perfect integral packing, and a fractional decomposition all share deficit $\Theta_r(\log q / q^{r-1})$. If the exact integral decomposition threshold satisfies $1 - \delta_{r-1}(K_q^{(r)}) = O_r(q^{-(r-1)})$, then $\delta_{r-1}(K_q^{(r)}) > \delta_{r-1}^*(K_q^{(r)})$ for large $q$; in particular, Conjectures 4.4 and 4.5 of Glock, Kühn, and Osthus (`arXiv:2008.00926v3`) cannot both hold.

3. **Seed-free approximate decompositions (Theorem 1.5).** For every fixed $r \ge 3$ and $q \ge q_0(r)$, at missing codegree $c_r n \log(q)/q^{r-1}$ there is a probability law on $q$-cliques covering every present $r$-edge with probability $(1 + O_r(q^{-4/5})) \binom{q}{r} / |E(G)|$. For $r \ge 4$, the sampler requires no bad-vertex seeding; for $r = 3$, the two-variable drift inequality tightens at $a = r - 2 = 1$ and requires bad-vertex seeding.

4. **Certified blow-up dual lower bounds for $r = 3$, $4 \le q \le 12$ (Theorem 1.6).** We recover the $3/4$ lower bound for $K_4^{(3)}$ (which also follows via a link lift of Graham's 1970 graph triangle obstruction; cf. Delcourt, Henderson, Lesgourgues, and Postle, `arXiv:2508.20819v2`) via a balanced blow-up with 100% allowed-edge coverage, and establish explicit GMP- and Lean-certified rational lower bounds for $5 \le q \le 12$ (`6/7` through `24/25`, the strongest explicit values we found as of December 2026) via disjoint-union extra-vertex amplification ($B_0 \sqcup E_t$) and 8-class profile Farkas duality, valid for every finite balanced part size $s \ge 2$:

   | $q$ | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
   |---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
   | $\delta_2^*(K_q^{(3)}) \ge$ | $3/4$ | $6/7$ | $10/11$ | $12/13$ | $15/16$ | $17/18$ | $19/20$ | $22/23$ | $24/25$ |

   In Section 6.3 (Proposition 6.2), the same framework with Rule-B amplification ($4$-uniform blow-ups forbidding $(4)$, $(2,2)$, and a $D = 1$ base $B_0$) gives five GMP-, Python-, and Lean-certified lower bounds for $r = 4$, valid for all $s \ge 3$ with 100% allowed-$4$-edge coverage (bringing the total to 14 Lean 4 kernel-verified explicit lower-bound records across $r = 3$ and $r = 4$):

   | $q$ | 5 | 6 | 7 | 8 | 9 |
   |---:|---:|---:|---:|---:|---:|
   | $\delta_3^*(K_q^{(4)}) \ge$ | $9/10$ | $13/14$ | $23/24$ | $37/38$ | $45/46$ |

## Scope

- **Fractional versus integral decompositions.** Theorem 1.1 closes the logarithmic gap for the *fractional* threshold $\delta_{r-1}^*(K_q^{(r)})$. Current exact-transfer methods for divisible integral $K_q^{(r)}$-decompositions via iterative absorption (Henderson and Postle, 2025, Theorem 1.6) contain a separate $1 - c_r/\binom{q}{r-1}$ term and do not automatically transfer the logarithmic gain to integral designs. Compare Glock, Kühn, and Osthus (`arXiv:2008.00926v3`, Conjectures 4.4 and 4.5) on integral order and equality with the fractional threshold.
- **Asymptotic threshold $q_0(r)$.** No attempt is made to optimize $c_r$ or $q_0(r)$; in the $r = 3$ proof, $L = q^{10^{-10}}$ dominates $\log^2 q$ only for very large $q$.

## Repository Layout

- `paper/paper.tex`, `paper/paper.pdf`: Complete 29-page self-contained manuscript (CC BY 4.0).
- `scripts/diagrams_v2.py`: Deterministic checker for 1,826 local records of the $r = 3$ proof (1,167 weak time orders, 557 integral peeling certificates, and 102 comparison/algebraic checks).
- `scripts/verify_r4.py`: Deterministic checker (Python 3.10+) for $r \ge 4$ exponent margins ($4 \le r \le 100$), 300,876 connected quartic patterns, 1,024 bad-graph seed identities, marginal lifts ($3 \le r \le 6$), Boolean fourth moments, and small-host prefix recursions.
- `scripts/verify_witnesses_exact.py`, `scripts/verify_r4_witnesses_exact.py`: Pure-Python, zero-dependency exact integer verifiers for all nine $r = 3$ witnesses ($4 \le q \le 12$, $< 0.1$ s) and all five $r = 4$ Rule-B witnesses ($5 \le q \le 9$, $< 0.2$ s), including exhaustive clique-by-clique checks for $r = 3$ ($4 \le q \le 7$) and $r = 4$ ($q = 5, 6$).
- `scripts/verify_witnesses_gmp.cpp`, `scripts/verify_r4_witnesses_gmp.cpp`: Standalone zero-shared-code C++/GMP exact verifiers for the same $r = 3$ and $r = 4$ witnesses.
- `data/record_witnesses_q4_to_q12.json`, `data/record_r4_witnesses.json`, `data/verify_witnesses_gmp.txt`, `data/verify_r4_witnesses_gmp.txt`: Complete base edge lists, dual vectors, and exact C++/GMP verification receipts for $r = 3$ ($4 \le q \le 12$) and $r = 4$ ($5 \le q \le 9$).
- `lean/`: Companion Lean 4.37.0 formalization (`FractionalCliqueThreshold`, Mathlib `v4.37.0`; 6 `.lean` files, 2,402 lines, 96 audited declarations in `Audit.lean`, zero `sorry`, zero `native_decide`, standard axioms only) verifying the hypergraph Farkas duality theorem, all 14 explicit blow-up dual lower-bound certificates ($r = 3$, $4 \le q \le 12$ in `CertifiedWitnesses.lean` and $r = 4$, $5 \le q \le 9$ plus exact $D = 1$ triple codegree for `SQS(8)`, `MaxPack(12)`, `SQS(20)`, and `SQS(32)` in `CertifiedWitnessesR4.lean`), the exact reciprocal residual and correction weight identities, $q$-subset resampling mass preservation, the hypercontractivity fourth-moment step, and the $L^1$–$L^2$–$L^4$ Hölder positive-part bound $1/(2 \cdot 3^r)$.
- `verify_all.sh`: One-command reproducibility script.

## Quick Verification

Run all deterministic Python checks (requires Python 3.10+):

```bash
./verify_all.sh --python-only
```

To also compile and run the standalone C++/GMP witness verifier and build and kernel-check the Lean 4.37.0 companion formalization:

```bash
./verify_all.sh
```

## About

The proofs, case analyses, and adversarial cross-checks in this repository were developed with AI assistance and checked against independent deterministic verifiers. This manuscript has not undergone external peer review, and the author has not line-checked every step by hand. Finite scripts and Lean modules check the local inequalities, algebraic identities, and explicit lower-bound certificates; the asymptotic proofs rest on the mathematical arguments in `paper/paper.pdf`.

- Code, scripts, data, and Lean 4 formalization: [MIT License](LICENSE).
- Manuscript (`paper/paper.tex`, `paper/paper.pdf`): [CC BY 4.0](paper/LICENSE.md).
