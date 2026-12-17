# Proof coverage for version 0.1.0-rc.1

## Encoded chain theorem

The main entry point is Chain.graphBound in Geometry.lean. For b ≥ 2, it proves that a viable list of five-vertex tests has length at least ⌈(48 + 30(b−2) + 12)/60⌉ when every designated witness has at most two supported marks. The integer expression in Lean uses floor division after adding 71 to the order. Each test can be any predicate of five vertex colors, which includes prescribing an exceptional edge. Viability supplies a single coloring respecting all tests. The conclusion requires no assumption of a pin-count inequality or a successful replacement coloring.

Chain.GoodChain represents a sequence of block assignments. It checks the internal edges, allowed colors, path words and six matching inequalities. Only block indices below b and labels within the appropriate block are graph vertices. The encoding uses total functions with unused coordinates. Chain.SimpleFive uses a supergraph allowing arbitrary intra-block steps and the specified matched crossings. It requires vertices two steps apart to be different. Every actual pentagon satisfies these conditions. Locality is proved from the crossing permutation. Chain.mark returns the list of minority indices. Distinct singleton lists witness distinct positions.

Chain.manyWide counts the designated witnesses with at least three possible marks in the two-block predicate model. Chain.untouched uses a coloring realizing the predicates, freezes the exterior, and constructs three replacements. Chain.colorable proves existence for every chain length by prefix induction. The abstract sum bound Pinning.deficit is separately proved from incidence and support hypotheses.

## Computational trust and limits

The Boolean theorems use native_decide and depend on Lean.ofReduceBool. Chain.graphBound and the existence proof transitively depend on native evaluation. The checker evaluates all three roles over ordered pairs of 96 words, including unused exterior words at the ends. This covers the 9,408 distinct contexts. The underlying Boundary file stores three witnesses per normalized context. The printed axiom reports identify trust dependencies. No placeholder proofs or project-specific axioms are used.

Structure checks explicit finite data for two blocks. The connection of those Boolean results to conventional graph definitions, the correspondence between the different encodings and the printed graph, the full graph rank and cut assembly, the affine algorithm, the pathwidth and complexity arguments, and the multiplicity corollary remain mathematical arguments in the manuscript. This release is a partial formalization of the paper. See claims.csv for statement-level mapping. Exact counts are reproduced by Python and are separate from proof checking.

## Multiplicity

Chain.multiplicity constructs a family of at least 3^max(0,b−2k) solutions with distinct witness signatures on the unhit blocks. This strengthens the alternating-block estimate from the first manuscript draft. The induction fixes one more witness at each step. The next recoloring respects that extra constraint because it changes only another block. No independence of adjacent blocks is assumed.
