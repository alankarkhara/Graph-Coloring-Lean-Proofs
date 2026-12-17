# Formal scope

Tree and cycle widths, minimal obstructions, extremal recurrences and the four-color digit formula. Integer comparisons formalize the growth bounds. The conversion to real exponents remains analytical.

## II • Projection v20

|No.|Subject|Status|Lean declaration or remaining step|
|---|---|---|---|
|1|Tree width|Full|Census.exactTree proves the exact threshold and both special cases. Census.generalWidth also proves the arbitrary-port characterization.|
|2|Cycle width|Full|Ring.exactCycle proves both thresholds for every palette of size at least three. Ring.simple and Ring.completedCycle verify simplicity, connectedness, regularity and the exact width of the replicated projection.|
|3|List size equals degree|Full|Minimal.degree builds an injection and surjection with the same map between neighbors and list elements. It derives Branch.listDegree hypotheses from deletion colorings.|
|4|Forbidden rows on paths|Full|Rows.lower injects Fin ((d+1)*d^n) into the forbidden products for d=q−1 and n=k−2. Ordinary forbidden rows are a special case.|
|5|Obstruction generating polynomial|Full|EnumTree.polynomial proves every coefficient for any enumeration of admissible subtrees and any valid roots. EnumTree.allCoefficients constructs the enumeration and roots. EnumTree.meaning identifies partial words with minimal nonextendible assignments.|
|6|Transfer of the extremum|Full|Census.extremalTransfer proves existence, the upper bound and attainment with original ports. Census.arbitraryBudget treats every integer W at least q.|
|7|Capped recurrence|Full|Extremal.correspondence equates numerical records with rooted trees. Extremal.recurrence proves both maxima with attainment in the recursive tree encoding.|
|8|Power-law exponent|Full|Asymptotic.orderCuts, obstructionCuts and exponential prove the sharp bound and growth rates in integer form. The conversion via rational density to the real logarithm notation is analytical.|
|9|Center recurrence and all maximizers|Full|Extremal.allTrees and assemble characterize optimal centers. Branch necessity and sufficiency follow from branchMax and reconstruct. The encoding distinguishes child slots and permits duplicate descriptions.|
|10|Four-color tree formula|Full|Slots.equivalence identifies attainable orders above one. Slots.fourExact proves the digit identity and sharp obstruction length for every integer width budget W ≥ 4. Slots.fourBudget specializes to W = 2K + 2.|
|11|Binary interval inequalities|Full|Digits.interval uses Digits.sumEq and Digital.binary and Digital.reverse. The second inequality is multiplied by two.|

Minimal.Forest excludes paths between distinct neighbors avoiding their common vertex. The proof only requires a forest. Deleting any vertex must restore colorability. Colors are values in a type and a list is its membership predicate. Digits.ones recursively strips the low bit. Digits.total is the integer sum of the powers of two indexed by these counts. The formal interval proof establishes the stated inequalities, not the broader real-weight auxiliary claim in the analytical proof.

## Paper II, Theorem 7

Host is an inductive type of rooted trees. Only child positions 0 through b are used. The functions size, Take and Inside ignore all other positions. The empty tree pads missing children. A whole tree is a branch with a distinguished leaf restored. Its singleton case is the empty branch plus that leaf. This representation uses the usual recursive definition of trees. It does not include a conversion from arbitrary adjacency matrices or an isomorphism checker.

The proof of glue bounds every attached selection by comparing its omitted slot with a smallest slot and realizes equality by omitting the latter. The forward direction of correspondence swaps a minimum into position zero and proves the sum unchanged. The other positions are interchangeable. The reverse direction assembles independent child witnesses. Theorem recurrence gives an optimal table and a maximizing index for every positive cap. The proof of half separately splits a selection through a root into two attached selections sharing that root.

## Paper II, Theorems 9 and 10

Pivot.lean encodes a tree cut as two rooted branches. Cut requires feasibility on each side and a bound on the sum of their attached sizes. View expresses the same test by every possible omitted child slot. The proof of pivot preserves the sum of the orders and the cut constraints. Walk records successive rotations. The center theorem descends structurally into a heavy branch. The converse recover follows nonempty children to a terminal vertex and restores a distinguished leaf. The theorem exactCenter gives equality of attainable orders for these representations.

Splits.lean constructs the unrestricted optimum from the capped recurrence using centerCap. Increasing an attached size by one allows at least one extra vertex. Tight uses an unordered array with two distinct equal minimum positions. Omitting either gives the required sum. Sorting the other entries has no effect. Wins compares the objective with every such array. Ideal tests equality with the unrestricted optimum at each child. The branchMax and reconstruct results apply at each nonempty branch. The empty branch is the base case.

Center.lean proves the upper bound for every legal center, an attaining tight tuple, a walk from every maximizer to the specified form and the converse assembly rule. Selecting child slots and traversing the tree are the encoding of the classification up to isomorphism. There is no formal claim that these representations are unique.

FourTree.lean reduces the three-slot and four-slot cases to the numerical optimizations in Digital and Digits. The theorem fourTree quantifies over every positive K, gives an attained maximum, selects the dyadic scale and verifies the integer identity. It makes no assertion about port assignments. The link to port assignments is proved in Decode.lean.

## Paper II, Theorem 6

Transfer.lean counts members of a vertex predicate on an exhaustive list without duplicates. It uses Width.Tree and Width.Conn. The starting set B is connected, contained in F, and has internal degree at most q−1. The maximum-cardinality enlargement contains B and respects the upper limits. If a vertex has an omitted neighbor in F, a free slot would permit an additional vertex because a second attachment would create a cycle. Thus the upper limit is attained there. This implies the lower limit also at zero ports. The proof works for q ≥ 2 and does not require a degree cap on F. The transferCap result assumes a size bound on every nonempty connected set satisfying both inequalities. Census.reduce derives that hypothesis from width. Census.extremalTransfer completes the coloring extremum.

## Paper II, adjacency representation

Census.lean through TransferResult.lean use duplicate-free exhaustive lists of vertices, colors and ports. A port is named and has exactly one location. The width statement quantifies over every arity r and every relation description using scopes that inject into Fin r. The predicate Original requires strictly positive port counts and the degree-plus-ports identity. This implies the host degree bound. A Route is a simple path with named endpoints and a number of edges. Reversal and extension by a vertex outside the path are its constructors. Diameter is maximum simple path length in a tree.

Span.lean counts ordered internal edges by adding one vertex and exactly two oriented edges at each step. Realize.lean constructs critical lists by growing the subtree and then realizes their complements on the available ports. PrimeWord.lean equates partial extendibility with existence of an accepted completion. Minimality makes each fixed coordinate essential and distinct on the extracted core. The converse construction initially leaves degree-q vertices unconstrained. Requiring a complete word there would incorrectly exclude an admissible partial obstruction.

Induced.lean transports connectedness, order and degree to a subtype and constructs the required original port counts. Extremum.lean bounds tree orders by finite ball volumes, obtains an attained maximum and proves both directions of transfer. Sharp expresses universal domination and a matching minimal obstruction rather than separately naming a maximum per instance. Existence of an attaining obstruction handles the convention that an empty family has score zero. TransferResult.lean combines these statements with the integer budget conversion.

## Paper II, Theorem 8

General.lean and Bridge.lean prove the two directions of the order correspondence for arbitrary branching parameter b. Asymptotic.matching handles the singleton in the maximum comparison. Growth.lean supplies complete trees and their exact caps. Power.lean gives an integer interpolation proof that uses neither floating-point logarithms nor an assumed real convexity inequality.

Write c = b + 1. Under b x y means that x^d ≤ b^t implies y^d ≤ c^t for every natural d and t. For x ≥ 1 this is equivalent to y ≤ x^(log_b c), by rational separation whenever y is positive. At K = 1, Under alone would allow y = 1 when x = 0. The singleton result is separately verified by Asymptotic.singleton. Sandwich uses two comparisons with an explicit multiplicative constant. The three-color proof bounds the sharp obstruction length by constant multiples of 2^(floor(W/2)).

Full denotes the equivalent integer statement. The elementary translation using real logarithms and density of rationals is explained in the article and is outside the Lean build. The original real convexity argument has an alternative formal proof. No claim is made that every printed derivation, unnumbered claim or external reference is formalized.

## Paper II, Theorem 5

An Amount witness is a duplicate-free exhaustive list of exactly the stated length. The polynomial is interpreted through all its natural-number coefficients. The proofs use the finite universes and simple tree hypotheses of the manuscript. No restrictions on the port counts are imposed. Theorem statements are in the namespace EnumTree.

* Enumerate.lean proves counting by disjoint families and the connected hull lemma. Any critical vertex outside a connected set containing the fixed coordinates would have a full list. The last such vertex in a connected growth order has at most one earlier neighbor, contradicting its required degree.
* ListCount.lean proves an alternative to the edge-label argument. Leaf insertion and deletion are inverse on critical lists, normalized to full lists outside the subtree. The product runs over the ambient vertex list. Exterior vertices have at most one neighbor in the connected subtree and contribute one.
* PortCount.lean counts injective assignments to named ports by adding one missing color at a time. A port with no recorded pair is unfixed.
* Polynomial.lean proves both directions of the representation, uniqueness, multiplicity and the sum. The falling factorial uses successive multiplication. The theorem fallingFactorial checks the factorial identity with the denominator cleared. The formula allows a positive port count at an internal vertex of degree q.
* experiments/polynomial_check.py reuses the exhaustive bitset checker in Next/primes.py. It compares direct enumeration with the formula. This is a finite regression test, separate from Lean's universal theorem.

## Paper II, Theorem 2

The hidden vertices are Fin n with consecutive and wraparound adjacency. Finite palettes and named ports have duplicate-free exhaustive universes. Each vertex has q−1 ports. The threshold concerns exact descriptions by constraints on the visible coordinates alone. Ring.exactCycle is an equivalence for every natural arity bound k.

* Ring.lean uses inclusion-minimal partial obstructions. Except for an adjacent conflict, at most one saturated vertex has a successor carrying a fixed port. Ring.glue proves this by combining two repairs on complementary arcs. Ring.tri treats the triangle separately.
* RingLower.lean realizes lists by full words and bounds the number of fixed positions in any rejecting inspection. The alternating prefix and the final two labels admit a repair at every vertex. Swapping endpoint choices forces one extra inspection.
* Triangle.lean proves the two independent lower bounds on the triangle. Replica.lean defines the completed graph on copies indexed by a side and a palette element. It verifies the full projection, including visible edges between opposite sides. Degree is the length of a duplicate-free exhaustive neighbor list. The substitution uses an injective color shift with no fixed point.
* The completion result here concerns cycle width. It does not certify the manuscript's additional statement about the number of forbidden rows in other families.
