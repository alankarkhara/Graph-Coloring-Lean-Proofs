# RC4 formal scope and trust boundary

The versioned Zenodo record [10.5281/zenodo.25368518](https://doi.org/10.5281/zenodo.25368518) records nine numbered results with Lean 4.12.0 counterparts. The [17-row claim map](claims.tsv) names the audited declarations; the same nine statements are retained in draft 8. The mapping and statement correspondence require mathematical review: the verifier does not translate natural language to logic.

| Numbered result | Formal counterpart / main entry points |
| --- | --- |
| Theorem 1 | Chain construction, geometry, cuts, rank, widths, coloring work and pinning bounds: `Paper.theoremOne`, `Paper.pin`, `Layout.deficit`, `Layout.width35`, `Cost.linearTime` |
| Proposition 2 | Two-position feasibility, reconstruction and polynomial charged work under the cycle-span hypothesis: `Two.proposition`, `Two.fromPrimal`, `Fast.verified`, `Cost.polynomialTime` |
| Lemma 3 | Internal block geometry, cuts and rank: `BlockGeometry.connected`, `BlockGeometry.girth`, `Sharp.block`, `Basis.blockDimension` |
| Lemma 4 | Assembled order, degree, girth and rank: `Layout.order`, `Layout.neighbors`, `Layout.noTri`, `Layout.noQuad`, `Layout.hasPentagon`, `Basis.dimension` |
| Lemma 5 | Small cuts in the chain: `Layout.cutCount`, `Layout.isolates` |
| Lemma 6 | Exterior contexts and three marks: `Chain.three`, `Chain.allContexts`, `Layout.agrees`, `Layout.genuine` |
| Corollary 7 | Distinct full signatures: `Layout.fullVectors` |
| Theorem 8 | Linked four-regular graph family, cut geometry, rank, width, pinning, inventories, multiplicity and labeled coloring: `Grid.theoremEight` and the seven rows in the claim map |
| Theorem 9 | Reduction confluence, explicit deletion schedule, reconstruction, adjacency-only coloring and charged operation bound: `Red.theoremNine`, `Red.explicitNine`, `Red.adjacencyColor` and the three rows in the claim map |

## Model and algorithm assumptions

- Results 1–7: see [RC3/SCOPE.md](RC3/SCOPE.md) for the graph model, traversals, finite enumerations, cycle space modulo three, exact census, and indexed operation model. Proposition 2 assumes complete incidence input, dense indexing, and the pentagon span hypothesis.
- Theorem 8: the constructed linked graphs have positive integer parameter t, b = 6t² + 8t + 2 blocks and n = 198t² + 240t + 53 vertices. The graph is connected, simple and four-regular, with girth five, 2n edges and the stated cut classification. The signed pentagon rank is n + 1; the formal basis need not be the ordered basis chosen in prose. The width bound is pathwidth ≥ treewidth ≥ 6t in the explicit rooted-decomposition model. Pins are viable via a starting proper coloring; minima range over distinct pins from a complete inventory. The lower bounds on wide supports, deficit and signatures use r = max(b − k, 0), u = max(t² − k, 0): 11r + u, 16r + 3u and 5^(r + u). Labeled coloring has a checked 33n charged-operation bound using a fixed table for 729 exterior words.
- Theorem 9: symmetric, loop-free, duplicate-free adjacency lists of length ≤ 4; correctness for the linked graph family, not all four-regular graphs. The family encoding establishes membership; the scan/reconstruction uses adjacency only. Candidate enumeration is bounded by a radius-three ball and reverse reconstruction by at most 24 vertices per step. The charged bound is n × (85^24 + 6 + 1 + 3^24) under constant-time indexed operations. The functional list specification may take longer in literal execution. This is not a measured runtime, compiler-performance guarantee or lower bound on unrestricted three-coloring algorithms.

## Dependency inventory

| Proof root | Audited theorem entries (including generated declarations) | With native evaluation |
| --- | ---: | ---: |
| RC3 | 649 | 99 |
| NewProofs | 1,077 | 130 |
| Total | 1,726 | 229 |

The archived audits report no dependency on `sorryAx` or project-specific logical axioms. Allowed transitive dependencies are `propext`, `Classical.choice`, `Quot.sound`, and `Lean.ofReduceBool`. The last depends on native evaluation/compiler trust, so this is not kernel-only verification. A fresh Lean replay recomputes these inventories; metadata mode only inspects the recorded ones. Counts include generated declarations and are not a percentage of prose coverage.

The proof-only replay includes both Lean roots, the RC3 finite checks, regenerated certificate comparisons, saved report export, and the claim index. It excludes manuscript identity/TeX-transcription comparisons, typesetting, original companion ZIP replay, optimized Python runtime experiments and external computations. The archived logs document the original build, including checks not included here. It establishes neither novelty nor peer review, and does not resolve general residual graphs or P vs NP.
