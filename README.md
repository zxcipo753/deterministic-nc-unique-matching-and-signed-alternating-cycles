# Deterministic NC Algorithms for Weighted Unique Perfect Matching and Signed Minimum-Mean Alternating Cycles

Qian Peng and Peiwei Wu · December 23, 2026 · Release `v1.0.0`

Correspondence to Qian Peng at [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au).

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Standalone verifier](verify.py)

## Overview

We present deterministic logspace-uniform parallel algorithms ($\mathrm{NC}^2$ and $\mathrm{NC}^3$) for unpromised weighted unique perfect matching, signed minimum-mean alternating cycles, and closed first-gap matching counting on general undirected graphs with arbitrary polynomially bounded signed integer edge costs.

| Result | Statement | Complexity | Section |
|---|---|---|---|
| Theorem 1 | Decide whether a general graph with arbitrary polynomially bounded signed integer edge costs has a unique minimum-cost perfect matching (no matching supplied, no promise), and return it on yes instances. Immune to opposite-Pfaffian-sign cancellation. | Logspace-uniform $\mathrm{NC}^2$ | Sections 2–4 |
| Theorem 2 | Given $(G, w, M)$, decide whether an $M$-alternating cycle exists, compute the exact minimum mean $\mu = \min_C b(C)/d(C)$, shortest pair length $d$, exact count of shortest minimizers, and optimality / unique optimality of $M$; find one shortest minimum-mean simple cycle when one exists. | $\mathrm{NC}^2$ (decision, value, count, optimality); $\mathrm{NC}^3$ (search) | Sections 2–5 |
| Corollary 1 | Unpromised unweighted unique perfect matching ($\mathrm{UniquePM}$; Lovász / Kozen–Vazirani–Vazirani problem, Nguyễn Conjecture 4.7) and $\mathrm{MLL}+\mathrm{Mix}$ proof-net correctness ($\mathrm{MixCorr}$). | Logspace-uniform $\mathrm{NC}^2$ | Section 4 |
| Theorem 3 | Certify uniqueness of the minimum matching $M$ (cost $a_0$, gap $g$), compute exact matching counts for all costs $k \in [a_0, a_0 + 2g)$, exact count at the closed endpoint $k = a_0 + 2g$, and a witness matching of cost $a_0 + g$. | $\mathrm{NC}^2$ on $[a_0, a_0+2g)$; $\mathrm{NC}^3$ at $a_0+2g$ and search at $a_0+g$ | Sections 2–5 |

### Core algebraic engine

At any perfect matching $M$ with mate-permutation matrix $J$ and off-matching indeterminate matrix $A$, we solve $K = J - A + D$ for the unique formal diagonal matrix $D$ with $D(0)=0$ such that $(K^{-1})_{ii} = 0$. An odd-cut Schur complement argument proves that $L = -\frac{1}{2}\log(\det K / \det J)$ obeys every tight odd-cut inequality of Edmonds' perfect matching polytope ($v(\delta S) \ge 0$), places every monomial direction inside the matching tangent cone at $M$, and assigns exact unit coefficient $+1$ to every simple $M$-alternating cycle. Division-free Schulz–Newton iteration modulo $2^b$ ($b = 100(n+2)^3$) with quadratic inverse maintenance evaluates $F \bmod s^m$ and $h L_h$ in logspace-uniform $\mathrm{NC}^2$.

### Positioning relative to prior work

Unpromised *unweighted* $\mathrm{UniquePM} \in \mathrm{NC}^3$ already follows from our companion paper [Peng and Wu, *General perfect matching in quasi-$\mathrm{NC}^2$*, Theorem 2](https://doi.org/10.5281/zenodo.25542094) via parallel deletion of each edge of a determinant candidate followed by unit-cost positive augmentation testing. The present work contributes: (i) unpromised *weighted* uniqueness and signed minimum-mean alternating cycle algorithms for arbitrary signed integer edge costs (not implied by positive-cost augmentation), (ii) a direct elementary algebraic proof sharpening unweighted $\mathrm{UniquePM}$ and $\mathrm{MixCorr}$ to logspace-uniform $\mathrm{NC}^2$ without blossom-contraction isolation or bipartite matching oracles, and (iii) exact parallel closed first-gap counting on $[a_0, a_0 + 2g]$ and parallel witness search at $a_0 + g$ in $\mathrm{NC}^3$. Unrestricted polynomial-size $\mathrm{NC}$ maximum matching on general graphs and deterministic Exact Matching remain separate open problems.

## Reproducibility

Compile the manuscript with Tectonic:

```sh
tectonic -X compile main.tex
```

Run the standalone pure-Python verification suite (Python 3 standard library only, deterministic seeds, `< 15 s`):

```sh
python3 -I -B -W error verify.py
```

### Verification summary

| Suite | Finite checks verified against exact brute-force oracles |
|---|---|
| Test 1 | Catalan/Schröder bound $B_h \le n^h 2^{h-1} C_{h-1} \le (8n)^h$ ($h \le 20$) and $b = 100(n+2)^3$ bit-length dominance for even $n \in [2, 200]$. |
| Test 2 | Division-free Schulz–Newton $\mathrm{NC}^2$ solver modulo $2^b$ (all intermediate inverse and zero-diagonal invariants checked) on $60$ random signed weighted graphs ($n \in \{4,6,8,10\}$) and exact fixed-point Newton–Schulz division. |
| Test 3 | Multivariate odd-cut support ($v(\delta S) \ge 0$) and exact unit simple-cycle coefficient ($+1$) across $80$ graphs ($590$ nonzero monomials, $395$ simple alternating cycles). |
| Test 4 | Boundary cases ($n \in \{0,1,2,3,5\}$, empty edge set, $K_3 \cup K_3$ bridges, $K_5 \cup K_5$ bridge with $\det=1$); crafted opposite-Pfaffian-sign traps (`K4_trap1`, `K4_trap2`, `K4_all_tie`, `K4_neg_tie`, `K6_trap`, `K33_trap`); exhaustive check of all $32{,}835$ simple labelled unweighted graphs on $n \in \{0,2,4,6\}$ ($8{,}264$ unique, $24{,}571$ non-unique, $57$ false-candidate traps caught); and $800$ random signed weighted graphs ($n \in \{4,6,8\}$, $13$ weighted Pfaffian traps caught). |
| Test 5 | Signed minimum-mean cycles and reweighting on $240$ adversarial signed graphs ($n \in \{6,8\}$, $37$ disjoint equal-mean negative-cycle traps, $26$ graphs with negative $L$-coefficients) plus the $26$-vertex Petersen subdivision ($[s^{13}z^6]\sum_h h L_h = -104$, $[s^{13}z^6]Z = -8$, shifted minimum mean $(-9/5, 5)$ with count $1$). |
| Test 6 | $2\times 2$ orientation minors ($435$ monomials, $131$ simple cycles); recursive parallel tight-cut decomposition ($230$ balanced splits, $360$ simultaneous contractions, $5$ overlapping-shore cases); UPM inverse path counts, blossom closures, and balanced interval trees ($80$ graphs, $188$ balanced splits); end-to-end parallel shortest minimum-mean cycle search ($38$ signed graphs); and closed endpoint counting at $a_0 + 2g$ via integer-scaled tree DP ($126$ unique-minimum graphs, $62$ nonzero at $a_0 + 2g$, $115$ active corrections). |

These tests validate finite instances up to $26$ vertices; asymptotic logspace-uniform circuit complexity and general-order validity rest on the analytic proofs in the manuscript. No machine-checked formalization is claimed in this release.

## Citation and license

See [CITATION.cff](CITATION.cff) and [.zenodo.json](.zenodo.json). Distributed under the [MIT license](LICENSE).
