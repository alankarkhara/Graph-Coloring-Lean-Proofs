# RC3 formal scope (results 1–7 in RC4)

The seven numbered results have Lean counterparts. The proof follows the statements using the models below. Numerical proof certificates and Lean JSON export are retained; the private manuscript exporter and typesetting assets are not distributed.

## The graph, the bound and the minimum

The entry point Paper.theoremOne constructs a proof of Paper.GraphTheorem for each b ≥ 2. Vertices are pairs with a valid block and a valid local label. Edges are given by Layout.adj. Layout.exactEdges, noDups and direction identify a duplicate-free list with exactly one direction per edge. Layout.neighbors counts four distinct neighbors. Layout.order sums the block sizes. Reach gives connectivity. Girth is proved by a five-cycle witness and exclusion of triangles and squares. Layout.isolates uses the length of the actual list of crossing edges. Layout.width35 uses an injection into 36 slots and interval coverage.

Layout.equivalence proves that the proper vertex colorings and the block assignments agree. Layout.genuine proves uniqueness of the exceptional position. Layout.inventory constructs one traversal per unoriented edge set, beginning with the designated witnesses. Layout.support counts the supported singleton position lists. Paper.many proves the wide-cycle bound on pairwise distinct edge sets. Layout.deficit uses the resulting complete inventory. Paper.pin proves existence and minimality for this fixed choice of traversals and bounds the minimum. Paper.prescription identifies the five-color predicate with the specified position. Layout.fullVectors separates solutions by equality on all pentagons.

## Cycle space and local blocks

Basis.cycleSpace represents an edge vector by its linear pairing with antisymmetric integer weights, interpreted modulo three. Its value modulo three depends only on edge coordinates modulo three and vanishes on gradients. This is the boundary-zero condition. The representation permits different lifts of the same residue vector. Linear.span permits zero, positive and negative coefficients and checks equality modulo three on every antisymmetric test weighting. Linear.independent uses a separating weight for the first row against the remaining rows, recursively.

Basis.dimension constructs a list of 30b−11 genuine pentagons, proves this independence condition, and expresses every cycle-space element in the span. Basis.blockDimension proves ranks 22 and 25. The tree and successive pentagon completion construction is used in the manuscript. The generators print sources which Lean checks. BlockGeometry verifies internal connectivity and girth. Sharp.block classifies every small internal cut by exhaustive search with a proved pruning rule.

## Algorithms and their inputs

Chain.algorithm proves correctness and one extension per block. Chain.output verifies the output block list in reverse order. Cost.linearTime charges a fixed cost per extension using the bounded block and word sizes. Use the materialized output list for a linear traversal.

Two.proposition uses complete finite edge and pentagon enumerations, valid traversals, injectively numbered variables and the primal cycle-span hypothesis. Two.fromPrimal derives integration. Two.listed compares differences around each traversal directly. Fast.verified supplies a solver returning a coloring or certifying infeasibility. Fast.run stores evaluated rows and component changes explicitly. The original Binary.solve and Two.color are functional specifications. Tests.lean checks feasible and inconsistent lists and valid edge colors on four sample chains. Application.solveChain derives integration for a chain when the incidence input has the canonical edge orientation and includes the selected basis traversals. The general proposition has no such orientation restriction.

Cost.polynomialTime bounds the charged operations in Cost.measured and Cost.timed. The parameters are the variable index range, number of list records, edges and vertices. Use dense indexing, one variable per edge and two per list. The cost model charges indexed row operations, probes, updates and output visits. Fast.run has the same returned value. This is an abstract operation bound. Lean does not certify compiler optimizations, physical runtime or memory use.

Recognition.decideIso treats connected input with a duplicate-free vertex enumeration of the right size. It enumerates all assignments of 30 labels to target vertices, retaining pairs that can extend consistently through a local three-block check. A locally surjective map to a connected graph of equal order is bijective. Recognition.budget bounds candidate comparisons by b times the fourth power of the number of labelings, with at most n^30 labelings.

## Exact enumeration in RC3

Census.certified equates the computed report with a literal list. Rows 1–2 are the internal block data. Rows 3–5 are the normalized context counts and two attained minima for each role. Row 6 records both coloring counts, the two word counts and the number of raw contexts. Row 7 gives the five-block example, followed by the four rows of lower bounds. The rank columns use the dimension formulas justified separately by Basis.blockDimension and Basis.dimension. They are not a second matrix calculation.

Census.exactPath and Census.exhaustive prove soundness and completeness of a branching search with a pruning predicate. Census.noRepeats proves uniqueness. Census.colors_iff and Census.cuts_iff specialize it to proper labelings and small cuts. Assignments are padded by zeros outside the block. Census.index proves that the branching order covers exactly the valid labels. Census.cutSurjective and Census.preserved normalize arbitrary cuts by fixing vertex zero. Census.cutInjective uses connectivity to exclude a second assignment with the same crossing edges.

Census.canonical describes exactly the ordered five-tuples retained by the neighbor search. Census.exactlyOne proves a sum of ten indicators is one for distinct labels. The five-block order uses 30 times the block index plus the local label. Census.keyInj verifies injectivity and Census.fiveSpec relates enumeration to Layout.adj. Census.saneBlocks and Census.distinctFive check that the actual lists have no repetitions.

Census.allWords, normalWords, contextSpec and uniqueWords describe the word sets. Census.everyContext proves that the optimized filtering computes a tally for every normalized pair. Census.positions proves that duplicate removal counts exactly the set of marks. Census.minima proves the universal lower bounds together with individual witnesses attaining them. The two minima need not share a witness. The unnormalized three-position guarantee follows separately from Chain.three.

## Trust boundary

Trust.lean imports all 62 proof and data modules. It collects transitive axiom dependencies of every theorem declaration, including generated ones. It rejects logical axioms declared by the project and any dependencies outside propext, Classical.choice, Quot.sound and Lean.ofReduceBool. Lean generates unsafe compiler helpers. They are excluded from the logical declaration check and cannot appear as unapproved theorem dependencies. Native evaluation is trusted for the large finite certificates. The program does not attempt kernel-only evaluation of these certificates.

Print.lean and Trust.lean are the remaining two Lean files. The Lean equality payloadChecked binds the first part of the export to the computed report. The graph literals in the rest of the export come from Boundary. The act of printing JSON, Python typesetting, visual rendering and interpreting natural language are external. The archived full package separately checked manuscript transcription. That manuscript-dependent check is not part of the public proof-only replay. The formal claims concern this graph family, with the assumptions above. They do not settle P versus NP.
