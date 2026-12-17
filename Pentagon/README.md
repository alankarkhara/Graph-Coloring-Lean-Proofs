# Linear pinning requirements for pentagons in four-regular graphs

Alankar S. S. Khara · Natural Philosophy Research Centre, British Columbia, Canada

Software companion 0.1.0-rc.1 · [Zenodo archive](https://doi.org/10.5281/zenodo.25335573) · [Claim map](claims.csv) · [Formal scope](SCOPE.md)

In a proper three-coloring of a pentagon there is a unique edge whose color difference has the minority sign. Suppose one fixes some exceptional edges so that every pentagon has at most two remaining positions among all compatible colorings. How many prescriptions are needed?

The construction has two end blocks of order 24 and b−2 interior blocks of order 30. At least ⌈b/2⌉ pins are needed, although a coloring can be built by extending one block at a time. This is a bound on a specific way of restricting solution sets. It gives no lower bound on general three-coloring algorithms.

## Reproduce

Use Lean 4.12.0 with its bundled standard library, Python 3.10 or newer, a POSIX shell, sha256sum and cmp. No Mathlib or external Python packages are needed. Install leanprover/lean4:v4.12.0 before going offline if using elan. Run from the extracted Pentagon directory with assertions enabled.

```sh
sh verify.sh lean
sh verify.sh finite
sh verify.sh
```

The full command runs both groups. It checks file hashes, builds fresh Lean modules in a temporary directory, executes the two Python implementations and compares regenerated certificate sources byte for byte. The Contexts module checks all boundary words and may take several minutes. The reference output is in verification.txt. The initial run generated that log before the SHA-256 manifest was created. Multiplicity was checked separately against the same clean build and is now included in the script.

## Review path

1. Start at [Chain.graphBound](Geometry.lean). The theorem bounds any viable list of local predicates satisfying the two-position target at designated pentagons.
2. [Pentagon.lean](Pentagon.lean) converts five-vertex predicates to constraints on two block indices. [Chain.lean](Chain.lean) proves the replacement and pin-count arguments and constructs colorings of arbitrary length.
3. [Contexts.lean](Contexts.lean) derives the full set of exterior checks from concrete witnesses in [Boundary.lean](Boundary.lean). The corresponding .tail files for Boundary and Structure are readable checker templates, omitting large literals.
4. Inspect the abstract double count in [Counting.lean](Counting.lean) and the rank, local geometry and cut data in [Structure.lean](Structure.lean).

To print a 138-vertex example and its coloring, run python3 chain_certificate.py 5 --edges. The audit uses a separate implementation with the same adjacency lists. It checks 9,408 unnormalized exterior cases.

## Attribution

Alankar S. S. Khara proposed the research question and the framework relating local restrictions to changes of representation. OpenAI's ChatGPT assisted with construction, derivations, implementation, verification, and editing. The archive contains software and proof sources. The DOI refers to this package only.

## Further result

[Multiplicity.lean](Multiplicity.lean) proves an exponential lower bound on the number of distinct witness vectors left by viable pins. The argument fixes one mark at a time while allowing a later block's choices to depend on earlier changes. See Chain.multiplicity for the exact formulation.
