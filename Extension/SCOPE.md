# Formal scope

Finite degree regimes, regular bipartite graph construction, simultaneous proportional repair, girth obstructions and additive costs for independent deletions. The alternative probabilistic argument and the conversion into asymptotic notation remain analytical.

## I • Extension v18

|No.|Subject|Status|Lean declaration or remaining step|
|---|---|---|---|
|1|Three degree regimes and proportional repair|Full|Regimes.below and Regimes.logarithmic establish the first two finite regimes. Completion.everyEven gives simultaneous proportional repair for all sufficiently large even orders. Completion.linear gives the finite linear bounds.|
|2|Small safe region|Full|Tally.smallRegion proves the safe-set bound using the integer radius inequality. No decomposition is assumed.|
|3|Girth obstruction|Full|Cubic.girthBound proves the lower bound for every nonempty safe set using High. Cubic.obstruction supplies a blocking coloring. See the encoding below.|
|4|Low-degree and adjacent degree-two obstructions|Full|Obstacle.low and Obstacle.pair prove the two alternatives for arbitrary q ≥ 3. Supply asks only for q+1 distinct neighbors of the designated vertices. Few and Twin encode the internal degree limits.|
|5|Partial coloring extension|Full|Partial.extension proves the equivalence, including both directions of the obstruction test.|
|6|Regular local cost|Full|Regular.scope uses Regular.localCost and Locality.additive. A frame labels the q+1 neighbors by one extra point and one point per color.|
|7|General additive cost|Full|FiniteCost.exactCost constructs local minima and proves attainment and the injection lower bound via Locality.reduction, exclusive and additive.|

A support injects into Fin q exactly when it has at most q vertices. Partial.Block asserts that a common neighbor sees every color on that support. Acyclicity of length four is encoded as uniqueness of the common neighbor of two distinct vertices. Symmetry and a bipartition are explicit. The formal relation language allows arbitrary predicates that depend only on their scopes. Minimality is proved by giving a representation on an index type and an injection from that type into every competing index type. The finite sum is the cardinality of a dependent sum of finite index types. The proof works on actual neighborhoods rather than transporting them to named sets of equal size. No separate numerical evaluation of the tight-hypergraph parameter is claimed for arbitrary degrees.

## Paper I, Lemma 3 • Encoding and proof

**Definition.** Growth builds a nonempty connected vertex set by adjoining one fresh neighbor at a time. Lists store the newest vertex first. High excludes two neighbors of an outside vertex in a connected order of length less than g−1.

**Analytical equivalence.** In a simple undirected graph, a violation of High gives two distinct neighbors joined inside the order. A shortest path there has at most the order length minus one edges. Closing it through the outside vertex gives a cycle shorter than g. Conversely, removing a vertex from any such cycle gives a path whose successive vertices form a forbidden growth order. This translation from conventional girth is outside the Lean check. Regularity supplies the local surjections in labels by numbering each neighborhood.

**Machine-verified.** The boundary is independent and each farther vertex has at most one boundary neighbor. The local obstruction Stops checks only edges incident with the chosen set. At a singleton it is equivalent to seeing every color. The induction adds a vertex, permutes its neighborhood colors to reserve the previous label for its parent, and forces that vertex to take the reserved color. The construction uses no prescribed tree shape. A maximal growth order inside an arbitrary nonempty set has all its exterior neighbors outside that set. Restriction therefore preserves the obstruction once a proper exterior coloring exists.


### Proof for four or more colors

**Machine-verified theorem.** Critical.fourLists assumes a finite simple undirected graph of maximum degree at most q, q ≥ 4, High E g, and a connected order T with |T| + 3 < g. It allows arbitrary boundary labels. Critical.fourObstruction adds neighborhood surjections, so all degrees equal q. For each nonempty S with |S| + 3 < g it produces a proper exterior coloring without a global extension. Neither connectedness of the ambient graph nor a supplied global coloring is required. For a colorable graph this gives the stated lower bound on the minimum size of a nonempty universally extendible region.

**Proof guide.** Choose a minimal uncolorable set D among the far vertices. It is connected. Leave any x in D uncolored while coloring the rest of D and respecting the fixed rim. Every color must occur on a neighbor in D or on the rim. Otherwise x could be colored. The degree cap forces each color to occur exactly once. Moving a neighbor's color to x therefore leaves a valid coloring with a new hole at that neighbor.

Suppose two neighbors a and b of x are joined by a route whose interior avoids x and all its neighbors. Triangle exclusion ensures there is an interior vertex. Move the hole from x through a along the route, then through b back to x. The new color of b is the old color of a. All other neighbors apart from a and b keep their colors. Thus a receives the old color of b. In particular the first interior vertex after a originally had the color of b.

There cannot also be such a route from a to a third neighbor d. If both routes use the same connected interior component, starting at the same first interior vertex forces b and d to have the same color. Otherwise the first exchange leaves the interior of the second route unchanged. Traversing the second route from d forces its first interior vertex to have the color of a both before and after the exchange, a contradiction. Critical.linked extends this argument to walks passing through other neighbors. Consequently at most two neighbors lie in any one component of D minus x.

Choose x last in a connected growth order of D. Deleting x leaves all remaining vertices connected. At most two neighbors belong to D and at most one lies on the rim. This contradicts coverage of four colors. With three colors equality can occur, so the contradiction ends here. No originality claim is made for this proof.

### Cubic case and combined theorem

**Machine-verified.** Cubic.endSet chooses a nonempty region with at most one exterior attachment vertex inside a minimal obstruction. Every member is a noncut vertex. Cubic.step gives a neighbor other than any specified vertex. Cubic.fourPath uses the exclusion of triangles and squares to find four consecutive noncut vertices. Each has a rim contact. Critical.exchange permits the two internal neighbors of a noncut vertex to exchange colors while that vertex is uncolored. This forces adjacent vertices of the path to see the same forbidden color by Cubic.equalColor.

For a connected order with last added vertex v, every adjacent pair along the path has a contact adjacent to v. Otherwise both contacts meet the shorter order. Adjoin both contacts to it and apply rim independence to the adjacent pair. For a singleton every contact already meets v. Cubic.freshLabels gives distinct colors on the neighbors of v. All contacts adjacent to v must therefore be the same vertex. To meet all three path edges this vertex must touch two path vertices one or two steps apart, producing a triangle or square. Cubic.cubicLists excludes the obstruction. It requires local injectivity at v, unlike the arbitrary-label result for q ≥ 4.

Cubic.girthBound applies to every list representing a safe set. Choose a duplicate-free enumeration to read length as cardinality. The minimum over nonempty safe sets inherits the bound. No graph connectivity or preexisting coloring is needed for this implication. The above-degree regime still lacks a complete formal proof.

## Paper I, Lemma 2 • Expansion and the local hypothesis

**Definitions.** Use a duplicate-free exhaustive list vs for the graph. The proof counts occurrences, so this convention identifies counts with cardinalities. A ball starts at its root and each step adjoins every neighbor of its current vertices. The integer condition Radius is n(q²)^R ≤ (q²+1)^R. The ceiling of the logarithm in the manuscript satisfies this condition by monotonicity of exponentiation. The real logarithm translation is analytical.

**Machine-verified.** For a bridge, cycle, smaller clique or full clique, let k be the order minus one, d twice the edge count and p the number of vertices charged to the packing budget. Full cliques charge all vertices, as do cycles for q = 3. The charge inequality qd ≤ q(q−1)k + (q−1)p is additive. In Decomposed each part records the child endpoints of its tree edges, its degrees and its charged vertices. The supplied degrees must add to each internal degree. A charged vertex costs at least q−1 incident edges. The total charge at a vertex is at most one because 2(q−1) > q. Tree children have capacity one each, excluding the root. Expansion.account derives the global counts from these local conditions. The certificate requires only an upper bound on the number of tree children.

Expansion.splitEdges and capacity bound the edges across the cut from both sides. Expansion.grow proves strict growth. Expansion.escapes proves that some ball before R fails the numerical conditions for every symmetric loopless q-regular adjacency on the enumeration with q ≥ 3 and root included. It needs no local decomposition hypothesis. Expansion.radiusLarge gives R ≥ q for n > q.

**Intermediate theorem.** Expansion.smallSafe assumes a local alternative. The final proof instead uses Expansion.escapes directly and derives the necessary decomposition under the contradiction hypothesis.

**Analytical link.** Each fundamental cycle consists of a tree path and one additional edge. Its vertices induce a connected subtree of the breadth-first tree. The union of two intersecting subtrees is connected. Thus every retained piece contains exactly its order minus one tree edges, even after clique merges. At termination, pieces are edge-disjoint and uncovered edges are tree edges. Orienting tree edges away from the root produces the child counts directly. See the formal partition results below.

## Paper I, Lemma 2 • Structural partition

**Machine-verified safety criterion.** Pieces.safe applies to any nonempty induced region in a finite simple graph of maximum degree at most q. Suppose the region is connected and stays connected upon deletion of each vertex. If it is incomplete and some vertex has at least three neighbors in the region, every proper exterior q-coloring extends. This is a sufficient condition. No converse is claimed. The result does not require a preexisting q-coloring.

Pieces.coreOfFailure reduces an extension failure to a critical list assignment on the entire region. The boundary is fixed. Critical.closed prevents a minimal failed subset from having a neighbor elsewhere in the region. The triangle exchange and the interior route argument force a clique in the presence of a triangle. In its absence the matching argument bounds the internal degree by two. This proof uses the same hole moves as Lemma 3. Critical.Core now requires disjointness from the rim. Lemma 3 supplies the additional far-vertex condition wherever it is needed.

**Machine-verified partition.** Pieces.Setup includes the assumption that no safe set of size at most 4R+2 exists. It also supplies the degree cap, a proper q-coloring, q ≤ R and a symmetric auxiliary relation H. Pieces.Candidate describes a region inside the ball that meets the connectivity requirements, has minimum internal degree at least two, is H-connected and can be listed in at most 2R+1 positions. Pieces.enlarge gives maximal candidates. Pieces.merge treats two distinct candidates sharing at least two vertices. Their union is a clique or safe. A clique can be listed in at most q positions by Pieces.cliqueShort. Thus two distinct maximal candidates share at most one vertex.

Pieces.splitPieces additionally assumes that every edge outside H in the ball belongs to a candidate. It proves that every nonempty maximal candidate is complete or has maximum degree at most two, and every ball edge either lies in exactly one maximal candidate or is an uncovered H-edge. Even cycles may be retained. The counting bound applies to them as well.

## Paper I, Lemma 2 • Complete proof in integer form

**Machine-verified theorem.** Tally.smallRegion starts with a nonempty finite simple graph represented by a duplicate-free exhaustive vertex list, symmetric loopless adjacency, degree q everywhere, q ≥ 3, one proper q-coloring and a chosen vertex. For any natural R satisfying n(q²)^R ≤ (q²+1)^R, it returns an existential proof of a nonempty safe list of length at most 4R+2. The graph need not be connected. Repeated entries in the witness cannot increase the cardinality of its underlying set beyond its length. The proof is classical and does not implement a search algorithm.

Breadth.build chooses a parent at the preceding distance for every nonroot vertex. Breadth.climb constructs root paths. Breadth.simplifyTrip removes repetitions from a route through the root. Breadth.seeds proves that closing the resulting path with a non-tree edge yields a candidate on at most 2r+1 vertices. Breadth.top shows that all vertices of a connected piece except its highest vertex are children of tree edges in the piece.

Under the contradiction hypothesis, Tally.owner assigns every edge to a maximal candidate or an uncovered tree edge. Tally.poolUnique proves uniqueness. Tally.enumerate lists the owners without repetition. Tally.fit checks their degree, child and packing counts. Tally.decompose sums the counts, and Expansion.account contradicts Expansion.escapes at the first selected radius of failure. No spanning tree, partition or counting certificate is required from the caller.

**Analytical translation.** For q ≥ 3 the base 1+1/q² exceeds one. Setting R to the ceiling of log base 1+1/q² of n gives (1+1/q²)^R ≥ n. Multiplication by (q²)^R gives the exact integer hypothesis. Real logarithms are outside the Lean development.

## Paper I, Theorem 1 • Degree at most the palette size

**Machine-verified finite results.** Regimes.below supplies a connected bipartite example when q ≥ 3, d < q and N ≥ 2d+1. In every graph of degree d under these hypotheses, each singleton is safe. This establishes the witnesses and the universal bound for the constant regime.

Switch.regular works on an enumerated vertex set partitioned into equal sides. It proves existence by maximizing the sum of degrees. Balance forces a deficit on each side if either side is deficient. A vertex outside the two radius-k balls is saturated. The edge replacement preserves the bipartition and the absence of short alternate paths and increases the total degree by two. Switch.high translates the alternate-path condition to the girth predicate.

Examples.construction gives a connected, simple, bipartite, q-regular, q-colorable graph with girth at least k on at most 2m vertices for q,k ≥ 3 and m > (q+1)^k. GraphWitness includes a proof that every nonempty safe set has at least k−3 vertices. Existence uses classical choice. The proof does not compute the adjacency matrix.

Regimes.logarithmic applies for every N ≥ 2((q+1)^5+1). It selects k ≥ 5 with
2((q+1)^k+1) ≤ N < 2((q+1)^(k+1)+1).
The lower example is connected and bipartite. Every eligible graph on at most N vertices admits a safe list of length at most (16q³+2)(k−3). Its set of entries has at most this many vertices. The upper implication needs only a nonempty graph and does not assume connectivity.

**Analytical translation.** The finite lower and upper statements give bounds for the maximum of the minimum safe-set sizes. The integer bracket makes k−3 comparable to log N for fixed q as N grows. Lean does not define the extremal function or use real logarithms here. The original double-cover construction is retained separately. Neither construction is presented as a new girth record.

## Paper I, Theorem 1 • Deterministic proportional repair

**Machine-verified.** Repair.uniform applies to a finite simple bipartite d-regular graph of girth at least eight with 3 ≤ q < d. Vertices are listed exactly once. For a fixed threshold t assume that each set A of at most t vertices spans at most 11|A|/10 edges. Lean counts ordered edges, so the hypothesis is 5 arcs(A,A) ≤ 11|A|. For each such A there is a proper exterior coloring c. Every full proper coloring f differs from c at a set of retained vertices of size at least |A| divided by 12V, where V = 1 + d sum_{i=0}^6 (d−1)^i. Lean uses the exact inequality |A| ≤ 12V times the number of changes. All safe sets have size greater than t. No common coloring across different deleted sets is required.

**Proof guide.** Repair.density counts distinct centers. These are vertices of internal degree at most one and vertices of internal degree two with a degree-two neighbor. The remaining degree-two vertices are independent. With s deleted vertices, e internal edges, h centers and b remaining degree-two vertices, we have 2b ≤ e and 3s ≤ 2e + 3h + b. Substitution of 10e ≤ 11s yields s ≤ 12h. This removes the multiplicity factor d+1 used in v15.

Repair.moore counts successive layers. Repair.pack covers all centers by radius-seven balls about a maximal separated family. Repair.lowPatch and Obstacle.pairPatch produce proper exterior assignments equal to a common bipartite coloring beyond radius three. Repair.overlap and Repair.assemble prove that combining them introduces no edge conflict, and each selected center forces a separate retained change. Repair.cycleTests derives the required four- and six-cycle exclusions from the girth predicate. Repair.proportional also applies to just one sparse set without uniform sparsity.

## Paper I, Theorem 1 • Joining components

Splice.changes preserves the exact degree, bipartition and girth under a remote exchange. Splice.swapDelta counts the change in directed internal edges. Splice.preserve proves that 10e(S)+10 ≤ 11|S| for every nonempty set up to the cutoff survives a cross-component exchange. Splice.connect maximizes a reachable set and uses a noncut vertex to enlarge it if necessary. Splice.connectedRepair combines this with Repair.uniform at girth ten. The input graph may be disconnected.

Splice.decay verifies the last power comparison given n^r b ≤ (36d)^s (12ds)^r M, s ≤ 20r and 12d(72d)^20 s ≤ n with positive d,n. It does not derive the counting hypothesis.

## Paper I, Theorem 1 • Exact-order existence

For 3 ≤ q < d and even n ≥ 16(d+1)^10, Completion.everyEven supplies one connected bipartite d-regular graph of order n and girth at least ten. With D = 12d(72d)^20, every nonempty set of size at most floor(n/D) satisfies the internal edge bound with one unit of slack. The witness includes a full coloring, the exterior repair guarantee and the strict lower bound on every safe list. Completion.linear chooses the largest even n ≤ N. For N ≥ 16(d+1)^10 + 1 it gives N ≤ D times every safe-list length in that example. A full vertex list gives the matching order upper bound for any nonempty colorable graph of order at most N.

Forest.family enumerates the full finite graph family. Forest.small handles sets of fewer than ten vertices. Exchange.recurrence uses ordered internal edges, a remote second edge and inverse recovery. Completion.cover takes a union bound over possible subsets and selects a maximizing set for the last tail level. Tail.fewerPairs and Selection.extract yield the required graph. Splice.connect preserves sparsity, and Repair.uniform then applies. See Sparse/README.md for the exact counting conventions. The alternative configuration-model proof remains analytical.
