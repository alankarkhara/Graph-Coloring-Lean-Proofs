# Graph-Coloring Lean Proofs

Proof companions for four papers by **Alankar S. S. Khara**, Natural Philosophy Research Centre, British Columbia, Canada. The first three directories preserve RC17. Pentagon is a separate 0.1.0-rc.1 package. Use the versioned Zenodo DOI to cite the corresponding archive.

| Paper | Proof archive DOI | Claim-to-proof map | Formal scope |
| --- | --- | --- | --- |
| Universal Extension of Vertex Colorings in Regular Graphs | [10.5281/zenodo.25312478](https://doi.org/10.5281/zenodo.25312478) | [7 numbered results](Extension/claims.csv) | [Extension](Extension/SCOPE.md) |
| Projection Arity and Minimal Obstructions in Tree and Cycle Colorings | [10.5281/zenodo.25312541](https://doi.org/10.5281/zenodo.25312541) | [11 numbered results](Projection/claims.csv) | [Projection](Projection/SCOPE.md) |
| How Many Two-Color Lists Preserve a Three-Coloring? | [10.5281/zenodo.25312543](https://doi.org/10.5281/zenodo.25312543) | [7 numbered results](Masks/claims.csv) | [Masks](Masks/SCOPE.md) |
| Linear pinning requirements for pentagons in four-regular graphs | [10.5281/zenodo.25335573](https://doi.org/10.5281/zenodo.25335573) | [Claim map](Pentagon/claims.csv) | [Pentagon](Pentagon/SCOPE.md) |

[Archive provenance and checksums](ARCHIVES.md).

The first three packages’ 25 results have formal counterparts under the stated encodings. The scope notes distinguish checked statements from analytical translations, supplementary claims, and software behavior not covered by the proofs. The DOIs identify software artifacts, not journal articles.

## What the four papers study

**Extension.** When can a partial coloring be extended after changing only a selected region of a regular graph? The formal package covers three finite degree regimes, a safe-region bound, girth and low-degree obstructions, a partial-coloring extension criterion, and exact additive costs in the stated scope language. It also includes a separate sparse-graph proof build. The translation from the encoded girth condition to conventional graph girth and the alternative probabilistic argument are analytical.

**Projection.** What constraints on the boundary of a deleted tree or cycle are needed to describe the colorings that extend? The package checks exact width thresholds, minimal obstructions, forbidden rows, the counting polynomial, extremal recurrences and a four-color digit formula. Its growth-bound statements are checked in integer form; the conversion to real logarithms and the correspondence between the recursive encoding and an arbitrary adjacency-matrix representation are outside the Lean check.

**Masks.** How many assignments of two-color lists preserve a proper three-coloring, and how much repair can a failed mask require? The package covers feasibility, exact repair, sharp counting and equality, squared cycles, merge termination, a lower bound for the specified search rule, and the first strict fixed-partition repair gap. The finite experiments are separate from the Lean proofs and do not certify the Python solver.

**Pentagon.** How many exceptional edges must be prescribed to leave at most two supported positions on every pentagon? The package proves the lower bound for arbitrary chain lengths in the encoded model. It also proves a stronger multiplicity bound, checks finite witnesses and reconstructs colorings. The full graph interpretation and remaining analytical results are detailed in [SCOPE.md](Pentagon/SCOPE.md).

## How to inspect a result

1. Find its numbered statement in the paper's `claims.csv`. The map names the corresponding Lean declarations.
2. Read the accompanying `SCOPE.md` for hypotheses, encodings and analytical links.
3. Read the named declaration in its Lean source file. For Pentagon, start at `Chain.graphBound` in `Geometry.lean` and consult `verification.txt`. For RC17 the original `formal.log` records the reference build; the package's `StatementCheck.lean` checks selected statement signatures.
4. Run the package verifier to check the copy under review rather than relying on the stored log alone.

Each RC17 package is self-contained: the proof sources sit in its inner named directory, and `experiments/` holds finite checks and their reference outputs. The repo-level material adds navigation and a CI matrix but does not change the three archived packages.

## Reproduce the checks

On Linux, use Lean **4.12.0**, Python **3.12**, GNU grep and a POSIX shell. If using elan, install the pinned toolchain once:

```sh
elan toolchain install leanprover/lean4:v4.12.0
```

From the repository root:

```sh
for package in Extension Projection Masks Pentagon; do
  (cd "$package" && sh verify.sh all) || exit 1
done
```

Each verifier checks package hashes, rebuilds the Lean files in a fresh directory, compares the output with the recorded proof log, and reruns the finite checks. Use `sh verify.sh lean` or `sh verify.sh finite` from a paper's directory for a narrower run. The RC17 CI matrix covers the first three packages. Pentagon includes a separate local verification log.

For the related read-once Boolean-tree proofs, see the [separate proof repository](https://github.com/alankarkhara/Boolean-Tree-Detectability-Proofs).

## Citation and attribution

Cite the paper and the software artifact separately when using both. Use the corresponding Zenodo DOI above for the proof files and consult the package's `CITATION.cff` for author and version metadata. The combined review copy does not assign a new DOI or change the archived snapshots.

Alankar S. S. Khara developed the mathematical framework and problem formulations. OpenAI's ChatGPT assisted with proof development, implementation, testing, and editing. A successful build checks the encoded propositions; it does not establish novelty, peer review, equivalence to unformalized manuscript passages, or correctness of software not covered by the formal statements.
