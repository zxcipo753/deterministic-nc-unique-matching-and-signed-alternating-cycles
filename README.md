# Testing and Finding Unique Minimum-Cost Perfect Matchings in Deterministic NC²

Qian Peng and Peiwei Wu  
December 23, 2026; expanded December 25, 2026

[Paper](main.pdf) · [LaTeX source](main.tex) · [Finite verification](verify.py) · [License](LICENSE)

Correspondence to Qian Peng at [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au).

## Results

The input is a simple undirected graph with signed integer edge costs of polynomially bounded magnitude. All circuit bounds are deterministic, bounded fan-in and logspace-uniform. They do not cover arbitrary binary weights.

| Input and output | Depth class | Location |
| --- | --- | --- |
| Test uniqueness of the minimum-cost perfect matching and return it on yes instances, without a promise | NC² | Theorem 1, Sections 2–4 |
| For a supplied perfect matching, test for an alternating cycle and, if present, compute its minimum mean cost change, shortest minimizing pair length and multiplicity at that length | NC² for these outputs, NC³ for one shortest minimizer | Theorem 2, Sections 2–5 |
| For a unique optimum of cost a₀ and finite gap g, count matchings of every cost from a₀ through a₀ + 2g | NC² below the endpoint, NC³ at the endpoint and for search at a₀ + g | Theorem 3, Section 5 |
| List all optima, or all matchings up to a cutoff, if their number is between one and a prescribed polynomial bound B | NC² | Theorem 4, Section 6 |

An empty target family and an overflow both give the same failure symbol. For a successful list, let a be its largest cost and q the least unlisted cost. If the list is exhaustive, the output records infinity. Otherwise counts extend through 2q − a, with NC² below the endpoint and NC³ at it. One matching at q can be recovered in NC³. These counts and this search may specify a second polynomially bounded additive statistic, such as the number of red edges. There is no promise on the size of the layer at q. The results do not give search at an arbitrary target cost.

## Reproduction

Run in this directory with Tectonic and Python 3.8 or newer. The verifier uses only the standard library, fixed seeds and exact integer or rational arithmetic. Keep assertions enabled.

```sh
tectonic -X compile main.tex
python3 -I -B -W error verify.py
```

The source includes the figure and bibliography. Tectonic may need to populate its standard package cache on first use.

## What is checked

* The script checks coefficient bounds, fixed-point division, simultaneous inverse lifting against the degree recurrence, and multivariate support against tight odd cuts. Bulk computations use smaller sufficient widths. Selected series runs also use the stated cubic width.
* The uniqueness tests include all simple labelled graphs of even order through six. At six vertices the exhaustive screen uses recursive Pfaffians. It certifies valid candidates by the series and cross-checks a subset with the modular determinant. Separate signed examples test cancellation, the shortest-mean rule and reweighting.
* The tree tests use enumerated gap families, sequential reachability, and recursive evaluation. The forest sum is compared with the multivariate exponential on balanced multisets of load at most two through degree six on six vertices. The scaled modular endpoint identity is also tested on examples with a nonzero correction. On two disjoint four-cycles the unfiltered count is three and the true count is one. This case is checked both at the smaller width and at the stated width. Separate labelled projections test cancelling signs, a two-edge cycle in a quotient, and disjoint contractions. The general tree simulation aggregates parallel capacities and reconstructs the flow from enumerated matchings.
* The list tests check the first-difference partition on every nonempty subset of the perfect matchings of the complete six-vertex graph. They deliberately omit entries in four-vertex examples. Small signed instances use determinant parities for hash bands and the signed cycle test for certification. For tagged counts, the two exponents are packed injectively into one integer. The original primary cost alone determines the gap families. The witness and correction simulations use those enumerated families.

These are finite checks. No uniform circuit generator or parallel contraction scheduler is executed. A separate Lean 4 development covers parts of the single-optimum mathematics and some nonuniform circuit primitives. Section 7 describes the boundary. In particular, the list and secondary-statistic results are analytic and are not included in that formalization.
