# Pentagon — RC4 proof-only companion

**Version 0.1.0-rc.4** · [Zenodo software DOI](https://doi.org/10.5281/zenodo.25368518) · [Citation](CITATION.cff) · [Claim map](claims.tsv) · [Formal scope](SCOPE.md) · [Provenance](PROVENANCE.md)

Alankar S. S. Khara · Natural Philosophy Research Centre, British Columbia, Canada

This public proof-only distribution of RC4 supplies Lean counterparts for all nine numbered results of *Linear pinning requirements for pentagons in four-regular graphs*. The nine statements are unchanged between manuscript versions 7 and 8. Results 1–7 use the RC3 proof root; results 8–9 use NewProofs. The DOI identifies the original archived software release, not a new DOI for this filtered distribution. The complete archive's files are restricted; the private manuscripts and review attachments are not included here.

Start with the 17-row [claim map](claims.tsv), then the [scope](SCOPE.md). For results 1–7, see [Paper.lean](RC3/Paper.lean), [Proposition.lean](RC3/Proposition.lean) and the [detailed RC3 map](RC3/claims.csv). For Theorem 8 start at [Theorem8.lean](NewProofs/Theorem8.lean); for Theorem 9 see [Verified9.lean](NewProofs/Verified9.lean), [Plan9.lean](NewProofs/Plan9.lean) and [Replay9.lean](NewProofs/Replay9.lean).

## Verify

Use Lean 4.12.0 with its bundled standard library, Python 3.10+ (assertions enabled), a POSIX shell, GNU sha256sum and cmp. No Mathlib or third-party Python packages are required. Install the pinned toolchain if using elan:

```sh
elan toolchain install leanprover/lean4:v4.12.0
```

From the repository root:

```sh
sh Pentagon/RC4/verify.sh all
```

Or use `sh Pentagon/RC4/verify.sh metadata` (hashes and saved claim/inventory consistency, no Lean), `sh Pentagon/RC4/verify.sh lean` (fresh builds and dependency audit), or `sh Pentagon/RC4/verify.sh finite` (RC3 independent finite checks and certificate regeneration, no Lean). Every mode checks the public manifest and the claim index. The Lean build uses separate temporary directories and compares recomputed axiom inventories and the RC3 numerical export against their reference files. A nonzero exit signals failure. Reference [RC3](logs/rc3.txt) and [NewProofs](logs/newproofs.txt) build logs are from the original archived release; they are not a substitute for replay.

The full archived package performs additional private manuscript comparisons and companion experiments. Those are deliberately outside this public verifier. See [SCOPE.md](SCOPE.md) for the exact trust assumptions and limits.

## Earlier version

[RC1](../README.md) and its [software DOI](https://doi.org/10.5281/zenodo.25335573) remain unchanged for historical reproducibility. That older package does not have the same coverage as RC4.

## Attribution

Alankar S. S. Khara developed the research question and framework. OpenAI's ChatGPT assisted with construction, derivations, implementation, verification and editing. Cite the software version and the paper separately. A successful proof build establishes the encoded statements under their hypotheses, not peer review, novelty, or a proof of P versus NP.
