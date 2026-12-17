# Extension v18, Theorem 1

Run `sh Sparse/check.sh` at the repository root with Lean 4.12.0. The full verification command and the Extension and lean targets run this check too. The script builds dependencies in a fresh directory and imports Completion at trust level zero. AuditSparse prints the witness, hypotheses and axiom dependencies.

* Forest constructs the finite family on two equal sides, counts possible subsets and proves the small-set forest estimate by cutting an edge.
* Exchange counts ordered choices in both directions. Level i uses 2i ≤ directed internal arcs + 1. This covers all violating sets at i = s + floor(s/10) without using an edge parity lemma. Each accepted move deletes two internal arcs. Its inverse is determined by the ordered endpoints. The bound uses 16s ≤ n, implied by the cutoff.
* Tail proves the factorial and geometric estimates. Selection extracts one family member avoiding all violations. Completion.cover takes a single set maximizing the terminal tail for each size and uses that same set throughout the recurrence. No uniformity in the side balance of the set is assumed.
* Completion.everyEven constructs a connected regular bipartite graph of the requested even order. Completion.linear uses the largest even order at most N and the whole-vertex upper bound.

The finite result supplies explicit integer inequalities. The asymptotic notation and the alternative configuration-model argument remain in the manuscript.
