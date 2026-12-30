# The Logarithmic Codegree Threshold for Fractional Clique Decompositions of Dense Hypergraphs

**James Kurz** · Independent Researcher · [james.kurz@gmail.com](mailto:james.kurz@gmail.com) · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)

Earlier bounds on weighted clique covers of dense higher-order networks identified the right power of the clique size in how many multi-way connections can be missing, yet left a logarithmic gap above the known structural barrier. We close that logarithmic gap for every fixed hypergraph uniformity, matching the true asymptotic order up to a constant factor. Along the way, we show that two longstanding conjectures of Glock, Kühn, and Osthus cannot both hold, and certify fourteen explicit rational lower-bound records in both Lean 4.37.0 and standalone C++/GMP.

[Read the paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Lean 4 formalization](lean/) · [Exact verifiers](scripts/) · [Companion clique-factor reductions](https://github.com/jameskurz-personal/hypergraph-hajnal-szemeredi-reductions)

## Main results

1. **Sharp logarithmic order for every fixed $r \ge 3$ (Theorem 1.1).** There exist constants $0 < c_r < C_r$ and $q_0(r)$ such that for all $q \ge q_0(r)$,
   $$1 - C_r \frac{\log q}{q^{r-1}} \;\le\; \delta_{r-1}^*(K_q^{(r)}) \;\le\; 1 - c_r \frac{\log q}{q^{r-1}}.$$
   Every simple $r$-graph on $n \ge n_0(r, q)$ vertices ($n \ge q^{10}$ for $r = 3$ with $c_3 = 10^{-34}$; $n \ge q^{12r}$ for $r \ge 4$) whose missing $(r-1)$-degree is at most $c_r n \log(q)/q^{r-1}$ admits a fractional $K_q^{(r)}$-decomposition.
2. **Near-perfect integral packings and the Glock–Kühn–Osthus constraint (Corollaries 1.2 and 1.3).** Combined with Rödl–Schacht–Siggers–Tokushige (2007) and Lo–Zhao (2018), three thresholds (finding one copy of $K_q^{(r)}$, packing edge-disjoint copies covering all but $o(n^r)$ edges, and finding a fractional decomposition) all share the exact deficit order $\Theta_r(\log q / q^{r-1})$. Consequently, Conjectures 4.4 and 4.5 of Glock, Kühn, and Osthus (`arXiv:2008.00926v3`) cannot both hold: if the exact integral decomposition threshold sits at $1 - O_r(q^{-(r-1)})$, it must strictly exceed the fractional threshold for large $q$.
3. **Approximate uniform samplers (Theorem 1.5).** At missing codegree $c_r n \log(q)/q^{r-1}$, there is a probability distribution on $q$-cliques covering every edge with probability $(1 + O_r(q^{-4/5})) \binom{q}{r}/|E(G)|$, seed-free for all $r \ge 4$ (requiring bad-vertex seeding at $r = 3$).
4. **Fourteen Lean- and GMP-certified rational lower bounds (Theorem 1.6 & Proposition 6.2).** Using balanced blow-up constructions and exact Farkas duality, we recover $3/4$ for $K_4^{(3)}$ and certify thirteen new explicit lower bounds for $r = 3$ ($5 \le q \le 12$, valid for all part sizes $s \ge 2$) and $r = 4$ ($5 \le q \le 9$, valid for all $s \ge 3$):

| Uniformity $r$ | Certified lower bounds on $\delta_{r-1}^*(K_q^{(r)})$ |
| :--- | :--- |
| $r = 3$ ($q = 4, \dots, 12$) | $3/4,\; 6/7,\; 10/11,\; 12/13,\; 15/16,\; 17/18,\; 19/20,\; 22/23,\; 24/25$ |
| $r = 4$ ($q = 5, \dots, 9$) | $9/10,\; 13/14,\; 23/24,\; 37/38,\; 45/46$ |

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
- `lean/`: Companion Lean 4.37.0 formalization (`FractionalCliqueThreshold`, Mathlib `v4.37.0`; 6 `.lean` files, 2,402 lines, 96 checked declarations in `Audit.lean`, zero `sorry`, zero `native_decide`, standard axioms only) verifying the hypergraph Farkas duality theorem, all 14 explicit blow-up dual lower-bound certificates ($r = 3$, $4 \le q \le 12$ in `CertifiedWitnesses.lean` and $r = 4$, $5 \le q \le 9$ plus exact $D = 1$ triple codegree for `SQS(8)`, `MaxPack(12)`, `SQS(20)`, and `SQS(32)` in `CertifiedWitnessesR4.lean`), the exact reciprocal residual and correction weight identities, $q$-subset resampling mass preservation, the hypercontractivity fourth-moment step, and the $L^1$–$L^2$–$L^4$ Hölder positive-part bound $1/(2 \cdot 3^r)$.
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

## Program Context

Closing the $\log q$ factor in $\delta_{r-1}^*(K_q^{(r)})$ for every fixed uniformity $r \ge 3$ links two parts of **Program IV (Absorbers, Fractional Decompositions & Hypergraph Factors)** ([`program-design-thresholds`](https://github.com/jameskurz-personal?tab=repositories&q=topic:program-design-thresholds)): it sharpens the $r - 1$ codegree exponent from [`hypergraph-fractional-clique-decompositions`](https://github.com/jameskurz-personal/hypergraph-fractional-clique-decompositions) and supplies the fractional bound fed into [`hypergraph-hajnal-szemeredi-reductions`](https://github.com/jameskurz-personal/hypergraph-hajnal-szemeredi-reductions) for spanning clique factors and equitable colorings.

Other repositories in Program IV cover clique absorbers ([`clique-absorber-density`](https://github.com/jameskurz-personal/clique-absorber-density), [`absorber-density-barriers`](https://github.com/jameskurz-personal/absorber-density-barriers)), partite pair-marginal extension ([`pair-marginal-extension-partite-cliques`](https://github.com/jameskurz-personal/pair-marginal-extension-partite-cliques)), graph decompositions ([`fractional-clique-decompositions-graphs`](https://github.com/jameskurz-personal/fractional-clique-decompositions-graphs)), and random hypergraph decompositions ([`random-hypergraph-decompositions`](https://github.com/jameskurz-personal/random-hypergraph-decompositions)). See [`jameskurz-personal`](https://github.com/jameskurz-personal/jameskurz-personal) for all six programs.

## About

The proofs, case analyses, and adversarial cross-checks in this repository were developed with AI assistance and checked against independent deterministic verifiers. This manuscript has not undergone external peer review, and the author has not line-checked every step by hand. Finite scripts and Lean modules check the local inequalities, algebraic identities, and explicit lower-bound certificates; the asymptotic proofs rest on the mathematical arguments in `paper/paper.pdf`.

- Code, scripts, data, and Lean 4 formalization: [MIT License](LICENSE).
- Manuscript (`paper/paper.tex`, `paper/paper.pdf`): [CC BY 4.0](paper/LICENSE.md). Citation metadata: [CITATION.cff](CITATION.cff).
- Archival records: [Zenodo Concept DOI 10.5281/zenodo.25776683](https://doi.org/10.5281/zenodo.25776683) and [Hexagon 2612.11926](https://hexagonmath.org/2612.11926).
