# Graph-Coloring Lean Proofs

Proof companions for four papers by **Alankar S. S. Khara**, Natural Philosophy Research Centre, British Columbia, Canada. The first three directories preserve RC17. Pentagon RC4 (0.1.0-rc.4) is the current proof-only companion; the original RC1 package is preserved unchanged in its earlier location. Use the versioned Zenodo DOI to cite the corresponding archive.

| Paper | Proof archive DOI | Claim-to-proof map | Formal scope |
| --- | --- | --- | --- |
| Universal Extension of Vertex Colorings in Regular Graphs | [10.5281/zenodo.25312478](https://doi.org/10.5281/zenodo.25312478) | [7 numbered results](Extension/claims.csv) | [Extension](Extension/SCOPE.md) |
| Projection Arity and Minimal Obstructions in Tree and Cycle Colorings | [10.5281/zenodo.25312541](https://doi.org/10.5281/zenodo.25312541) | [11 numbered results](Projection/claims.csv) | [Projection](Projection/SCOPE.md) |
| How Many Two-Color Lists Preserve a Three-Coloring? | [10.5281/zenodo.25312543](https://doi.org/10.5281/zenodo.25312543) | [7 numbered results](Masks/claims.csv) | [Masks](Masks/SCOPE.md) |
| Linear pinning requirements for pentagons in four-regular graphs | [10.5281/zenodo.25368518 (RC4)](https://doi.org/10.5281/zenodo.25368518) | [9 numbered results](Pentagon/RC4/claims.tsv) | [Pentagon RC4](Pentagon/RC4/SCOPE.md) |

[Archive provenance and checksums](ARCHIVES.md). [Pentagon RC1 (historical)](Pentagon/README.md) remains available with its [original DOI](https://doi.org/10.5281/zenodo.25335573) and [partial claim map](Pentagon/claims.csv). The RC4 DOI names the original Zenodo software release, whose archive files are restricted; the repository distributes its proof-only subset, not private manuscripts.

The first three packages’ 25 results and Pentagon RC4’s nine numbered results have formal counterparts under their respective stated encodings. RC4 retains results 1–7 from its RC3 proof root and adds results 8–9 in NewProofs. Its archived dependency audit covers 1,726 theorem entries, including generated entries; 229 depend on native evaluation. These counts do not measure prose coverage. The scope notes distinguish checked statements from analytical translations, supplementary claims, and software behavior not covered by the proofs. The DOIs identify software artifacts, not journal articles.

## What the four papers study

**Extension.** When can a partial coloring be extended after changing only a selected region of a regular graph? The formal package covers three finite degree regimes, a safe-region bound, girth and low-degree obstructions, a partial-coloring extension criterion, and exact additive costs in the stated scope language. It also includes a separate sparse-graph proof build. The translation from the encoded girth condition to conventional graph girth and the alternative probabilistic argument are analytical.

**Projection.** What constraints on the boundary of a deleted tree or cycle are needed to describe the colorings that extend? The package checks exact width thresholds, minimal obstructions, forbidden rows, the counting polynomial, extremal recurrences and a four-color digit formula. Its growth-bound statements are checked in integer form; the conversion to real logarithms and the correspondence between the recursive encoding and an arbitrary adjacency-matrix representation are outside the Lean check.

**Masks.** How many assignments of two-color lists preserve a proper three-coloring, and how much repair can a failed mask require? The package covers feasibility, exact repair, sharp counting and equality, squared cycles, merge termination, a lower bound for the specified search rule, and the first strict fixed-partition repair gap. The finite experiments are separate from the Lean proofs and do not certify the Python solver.

**Pentagon.** How many exceptional edges must be prescribed to leave at most two supported positions on every pentagon? RC4 checks chain geometry and pinning bounds, two-position feasibility, exact cuts, rank and counts, plus the linked graph family and an explicit adjacency-only coloring reduction with reconstruction. See the [RC4 README](Pentagon/RC4/README.md), [claim map](Pentagon/RC4/claims.tsv) and [formal scope](Pentagon/RC4/SCOPE.md) for the precise hypotheses, operation counts and trust limits. These are family-specific results, not a general polynomial-time three-coloring algorithm or a resolution of P vs NP.

## How to inspect a result

1. Find its numbered statement in the RC17 package's `claims.csv` or Pentagon RC4's `claims.tsv`. The map names the corresponding Lean declarations.
2. Read the accompanying `SCOPE.md` for hypotheses, encodings and analytical links.
3. Read the named declaration in its Lean source file. For Pentagon RC4, use `RC3/Paper.lean` for the chain, `NewProofs/Theorem8.lean` for the linked construction and `NewProofs/Verified9.lean` plus `NewProofs/Replay9.lean` for the reduction. Consult the archived logs under `Pentagon/RC4/logs/`. For RC17 the original `formal.log` records the reference build; the package's `StatementCheck.lean` checks selected statement signatures.
4. Run the package verifier to check the copy under review rather than relying on the stored log alone.

Each RC17 package is self-contained: the proof sources sit in its inner named directory, and `experiments/` holds finite checks and their reference outputs. The repo-level material adds navigation and a CI matrix but does not change the three archived packages.

## Reproduce the checks

On Linux, use Lean **4.12.0**, Python **3.12**, GNU grep and a POSIX shell. If using elan, install the pinned toolchain once:

```sh
elan toolchain install leanprover/lean4:v4.12.0
```

From the repository root:

```sh
for package in Extension Projection Masks; do
  (cd "$package" && sh verify.sh all) || exit 1
done
sh Pentagon/RC4/verify.sh all
```

Each verifier checks package hashes, rebuilds the Lean files in fresh directories, and reruns included checks. RC4 recomputes the two dependency inventories and the RC3 numerical export, checks the claim index, and runs included finite checks. The RC4 public verifier deliberately omits the original private manuscript comparisons and review ZIP experiments. Use `sh verify.sh lean` or `sh verify.sh finite` from a package directory for a narrower run, or `sh Pentagon/RC4/verify.sh metadata` for an inventory/integrity-only check. CI covers all three RC17 packages and the RC4 proof-only suite. For historical RC1, use `sh Pentagon/verify.sh all` separately.

For the related read-once Boolean-tree proofs, see the [separate proof repository](https://github.com/alankarkhara/Boolean-Tree-Detectability-Proofs).

## Citation and attribution

Cite the paper and the software artifact separately when using both. Use the corresponding Zenodo DOI above for the proof files and consult the package's `CITATION.cff` for author and version metadata. The combined review copy does not assign a new DOI or change the archived snapshots.

Alankar S. S. Khara developed the mathematical framework and problem formulations. OpenAI's ChatGPT assisted with proof development, implementation, testing, and editing. A successful build checks the encoded propositions; it does not establish novelty, peer review, equivalence to unformalized manuscript passages, or correctness of software not covered by the formal statements.
