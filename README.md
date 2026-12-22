# Deterministic NC Algorithms for Weighted Unique Perfect Matching and Signed Minimum-Mean Alternating Cycles

Qian Peng and Peiwei Wu · December 23, 2026 · Release `v1.1.0`

Correspondence to Qian Peng at [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au).

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Standalone verifier](verify.py)

## Overview

We present deterministic logspace-uniform parallel algorithms ($\mathrm{NC}^2$ and $\mathrm{NC}^3$) for unpromised weighted unique perfect matching, signed minimum-mean alternating cycles, and closed first-gap matching counting on general undirected graphs with arbitrary polynomially bounded signed integer edge costs (within a fixed polynomial weight envelope $W = (n+2)^c$).

| Result | Statement | Complexity | Section |
|---|---|---|---|
| Theorem 1 | Decide whether a general graph with arbitrary polynomially bounded signed integer edge costs has a unique minimum-cost perfect matching (no matching supplied, no promise), and return it on yes instances. Immune to opposite-Pfaffian-sign cancellation. | Logspace-uniform $\mathrm{NC}^2$ | Sections 2–4 |
| Theorem 2 | Given $(G, w, M)$, decide whether an $M$-alternating cycle exists, compute the exact minimum mean $\mu = \min_C b(C)/d(C)$, shortest pair length $d$, exact count of shortest minimizers, and optimality / unique optimality of $M$; find one shortest minimum-mean simple cycle when one exists. | $\mathrm{NC}^2$ (decision, value, count, optimality); $\mathrm{NC}^3$ (search) | Sections 2–5 |
| Corollary 1 | Independent elementary algebraic $\mathrm{NC}^2$ proof for unpromised unweighted unique perfect matching ($\mathrm{UniquePM}$; Lovász / Kozen–Vazirani–Vazirani problem, Nguyễn Conjecture 4.7) and $\mathrm{MLL}+\mathrm{Mix}$ proof-net correctness ($\mathrm{MixCorr}$). | Logspace-uniform $\mathrm{NC}^2$ | Section 4 |
| Theorem 3 | Certify uniqueness of the minimum matching $M$ (cost $a_0$, gap $g$), emit $g=\infty$ and singleton count $1$ at $a_0$ if $M$ is sole, and for finite $g$ compute exact matching counts for all $k \in [a_0, a_0 + 2g)$, the exact count at the closed endpoint $k = a_0 + 2g$, and a witness matching of cost $a_0 + g$. | $\mathrm{NC}^2$ on $[a_0, a_0+2g)$; $\mathrm{NC}^3$ at $a_0+2g$ and search at $a_0+g$ | Sections 2–5 |

### Core algebraic engine

At any perfect matching $M$ with mate-permutation matrix $J$ and off-matching indeterminate matrix $A$, we solve $K = J - A + D$ for the unique formal diagonal matrix $D$ with $D(0)=0$ such that $(K^{-1})_{ii} = 0$. An odd-cut Schur complement argument proves that $L = -\frac{1}{2}\log(\det K / \det J)$ obeys every tight odd-cut inequality of Edmonds' perfect matching polytope ($v(\delta S) \ge 0$), places every monomial direction inside the matching tangent cone at $M$, and assigns exact unit coefficient $+1$ to every simple $M$-alternating cycle. Division-free Schulz–Newton iteration modulo $2^b$ ($b = 100(n+2)^3$) with quadratic inverse maintenance evaluates $F \bmod s^m$ and the integer-coefficient series $h L_h$ ($1 \le h \le n/2$) in logspace-uniform $\mathrm{NC}^2$.

### Positioning relative to prior work

In the *unweighted* setting, [Shevtsov (Zenodo 10.5281/zenodo.24951009)](https://doi.org/10.5281/zenodo.24951009) previously established unpromised unweighted $\mathrm{UniquePM} \in \mathrm{NC}^2$ (even for loopless multigraphs) and supplied-matching maximality testing in $\mathrm{NC}^2$ via path consistency and Tutte–Berge barriers (which also yields alternating-cycle existence and, via Nguyễn's local translation, $\mathrm{MixCorr} \in \mathrm{NC}^2$), while our companion paper [Peng and Wu (Zenodo 10.5281/zenodo.25542094), Theorem 2](https://doi.org/10.5281/zenodo.25542094) implies unweighted $\mathrm{UniquePM} \in \mathrm{NC}^3$ via positive-cost augmenting paths. For *bipartite* graphs, Hoang, Mahajan, and Thierauf (ICALP 2006) introduced weighted lowest-degree determinant / edge-deletion candidate extraction paired with a bipartite nonpositive alternating-cycle test.

The present work contributes: (i) unpromised *weighted* uniqueness in general graphs with arbitrary signed integer edge costs (immune to opposite-Pfaffian-sign cancellation) and signed minimum-mean alternating cycle algorithms ($\mu$, shortest length $d$, exact multiplicity, optimality/unique optimality in $\mathrm{NC}^2$, and witness search in $\mathrm{NC}^3$), (ii) an independent elementary algebraic $\mathrm{NC}^2$ proof of unweighted $\mathrm{UniquePM}$ and $\mathrm{MixCorr}$ without blossom-contraction isolation or bipartite matching oracles, and (iii) exact closed first-gap counting on $[a_0, a_0 + 2g]$ ($\mathrm{NC}^2$ on $[a_0, a_0+2g)$, $\mathrm{NC}^3$ at $a_0+2g$) and parallel witness search at $a_0 + g$ in $\mathrm{NC}^3$. Unrestricted polynomial-size $\mathrm{NC}$ maximum matching on general graphs and deterministic Exact Matching remain separate open problems.

## Reproducibility

Compile the manuscript with Tectonic:

```sh
tectonic -X compile main.tex
```

Run the standalone pure-Python verification suite (Python 3 standard library only, deterministic fixed seeds):

```sh
python3 -I -B -W error verify.py
```

### Verification summary

Suites 1–5 and the algebraic sub-tests of Suite 6 directly execute the modular $\mathrm{NC}^2$ constructions (using smaller sufficient modular widths $\max(64, 4n^2+20)$ and $\max(128, 12(n+2)^2)$ in bulk stress loops, supplemented by literal $b=100(n+2)^3$ runs), whereas Suites 6B–6E simulate the Section 5 tree decompositions and DPs on finite instances using oracle-enumerated gap families, sequential reachability, and recursive tree evaluation (no Boolean circuit generator or rake-compress schedule is implemented).

| Suite | Finite checks verified against exact brute-force oracles |
|---|---|
| Test 1 | Exact integer Catalan/Schröder bound $B_h \le n^h 2^{h-1} C_{h-1} \le (8n)^h$ ($h \le 20$, $n\in\{2,4,6,10,20\}$) and exact integer bit-length dominance of $b = 100(n+2)^3$ over $h L_h$, $\det$, and $2^m(m!)^{m+1}n!$ for all even $n \in [2, 200]$. |
| Test 2 | Schulz–Newton $\mathrm{NC}^2$ solver checking *both* full lifted $F \bmod s^m$ and $h L_h$ (plus intermediate invariants) on $60$ random signed weighted graphs ($n \in \{4,6,8,10\}$) and $2$ instances ($n\in\{4,6\}$) at the literal paper width $b=100(n+2)^3$; Jacobian inverse sign check $U(F)^{-1}=-(I-J(U(F)+J))^{-1}J$ on the $6$-vertex fixture and $10$ random graphs; and exact fixed-point division using the exact paper round count $K=\lceil\log_2(2b+4)\rceil$ across $7{,}973$ divisible inputs. |
| Test 3 | Multivariate odd-cut support ($v(\delta S) \ge 0$) and exact unit simple-cycle coefficient ($+1$) across $78$ nonempty graphs out of $80$ sampled graphs ($590$ nonzero monomials, $395$ simple alternating cycles). |
| Test 4 | Boundary cases ($n \in \{0,1,2,3,5\}$, empty edge set, $K_3 \cup K_3$ bridges, $K_5 \cup K_5$ bridge with $\det=1$); crafted opposite-Pfaffian-sign traps (`K4_trap1`, `K4_trap2`, `K4_all_tie`, `K4_neg_tie`, 13-edge 6-vertex `G6_trap`, `K33_trap`); exhaustive check of all $32{,}835$ simple labelled unweighted graphs on $n \in \{0,2,4,6\}$ ($8{,}264$ unique, $24{,}571$ non-unique, $57$ unweighted false-candidate traps caught; full modular pipeline for $n\le 4$, recursive exact Pfaffian candidate screening at $n=6$ paired with full Schulz–Newton certification on every valid candidate and modular determinant cross-checks on all $57$ traps and $50$ unique graphs); and $800$ random signed weighted graphs ($n \in \{4,6,8\}$, $13$ weighted Pfaffian traps caught). |
| Test 5 | Signed minimum-mean cycles and reweighting on $240$ adversarial signed graphs ($n \in \{6,8\}$, $37$ initialized from planted disjoint equal-mean negative-cycle pairs with random extra edges, $26$ with negative $L$-coefficients) plus the $26$-vertex Petersen subdivision via exact recurrences ($[s^{13}z^6]\sum_h h L_h = -104$, $[s^{13}z^6]Z = -8$, shifted minimum mean $(-9/5, 5)$ with count $1$). |
| Test 6 | **6A**: $2\times 2$ orientation minors ($435$ nonzero multivariate terms, $131$ unit-load `(graph, pair, edge)` observations; $549$ all-entries checks including zeros and the $6$-vertex retained-edge direct-flow check). **6B**: $6$-vertex projected-face support counterexample plus enumeration-assisted tight-cut simulation ($230$ balanced splits, $4$ nonempty simultaneous-contraction stages contracting $9$ residuals with $3$ multi-residual stages, $356$ terminal calls, $5$ overlapping maximal-shore pairs). **6C**: UPM inverse path counts, closures, and balanced interval trees ($80$ graphs / $188$ splits at threshold $6$; $12$ literal Lemma 5.4(2) deletion-based arrow/$W$ checks; $6$ graphs / $8$ splits at paper threshold $l\ge 16$ with duplicate off-edges). **6D**: $4$-vertex witness-recovery regression ($\sum c_e = 2g = 2$) plus $38$ signed graphs via enumeration-assisted recursive Boolean DP. **6E**: Independent DSU loop-link forest check across all $129$ balanced load-$\le 2$ multisets of $K_6\setminus M$ through degree $6$ ($12$ negative $Z$ coefficients); $10$ direct tests of the scaled modular $(m!)^{m+1} Z \bmod 2^b$ pipeline; and $126$ unique-minimum graphs via exact integer exponential recurrence and recursive integer-scaled DP ($62$ nonzero at $a_0 + 2g$, $115$ nonzero individual $p$-corrections, $0$ negative aggregate corrections). |

These tests validate finite instances up to $26$ vertices; asymptotic logspace-uniform circuit complexity and general-order validity rest on the analytic proofs in the manuscript. No machine-checked formalization is claimed in this release.

## Citation and license

See [CITATION.cff](CITATION.cff) and [.zenodo.json](.zenodo.json). Distributed under the [MIT license](LICENSE).
