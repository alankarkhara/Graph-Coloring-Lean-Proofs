# Formal scope

Mask feasibility, minimum repair, sharp three-color counts, squared cycles and the specified branching rule. The supplementary general counting formula and software implementation are outside the formal claims.

## III • Masks v11

|No.|Subject|Status|Lean declaration or remaining step|
|---|---|---|---|
|1|Feasibility and existence|Full|MasksFull.criterion and MasksFull.existsMask.|
|2|Minimum repair, bound and equality|Full|MasksFull.same and MasksFull.radius. The minimum is attained and both directions of the unrounded equality condition are proved.|
|3|Counting and uniqueness|Full|Count.counting proves the bound and equality condition. Count.sharp gives attainment on balanced complete tripartite graphs. Count.bridge identifies feasibility with MasksFull.Accept.|
|4|Maximum cuts, repair and counting on squared cycles|Full|Cycle.squared combines maximum cut score, exact repair radius, common successful score and the successful mask count for positive multiples of twelve.|
|5|Exact merge count|Full|Merge.init and Merge.termination establish existence. Merge.triangle and Merge.solve prove the quotient, exact merge count and single-node condition under arbitrary legal orders. This does not certify a software implementation.|
|6|Exponential search family|Full|Hard.exponential proves the graph properties and injects 3^(k−1) indices into distinct visited states under the mathematical branching rule. The proof covers the forced prefix and does not certify Python.|
|7|Fixed-partition radius and first strict gap|Full|Radius.fee and Radius.radius give the exact Hamming cost and fixed radius. Radius.small rules out a strict gap through order six. Radius.chi7, Radius.legal and Radius.seven verify the seven-vertex graph and both radii.|

MasksFull uses Option Bool for three colors. The common color is none. The code counts mismatches over a list of vertices. The result holds for any list, in particular a complete enumeration with each vertex listed once. Equality means three times the minimum equals the length. It does not mean equality after rounding down.

## Paper III, Theorem 6

Hard.lean contains the explicit 15-row core and a finite contradiction with three colors. Chain.lean uses one core and two four-element sides for each of n+1 pieces. Raw identifiers enumerate the graph from zero. Search.lean uses separate order keys, allowing gaps after the designated vertices. Sorting by these keys gives the labeling in the proof. The first edge is certified by first and keys. The diamond lemma excludes preprocessing. The predicate U is equated with availability of every color by allThree. The regularity witnesses provide four-entry rows. The winner lemma compares filtered row lengths for any such rows. The induction reach visits every assignment of the first d additional pins for d at most n. The theorem many distinguishes them at depth n. The semantics count guaranteed visits only, without modeling the work below the forced prefix. The unsatisfiability premise of the step rule is proved from the core. It justifies exhaustive branching and is never a test performed by the solver.
