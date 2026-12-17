# Lean proofs for Universal extension of vertex colorings in regular graphs

Alankar S. S. Khara · Natural Philosophy Research Centre, British Columbia, Canada

Version 0.1.0-rc.17 accompanies Extension v18. The 7 numbered results have formal counterparts under the encodings in SCOPE.md. See claims.csv for the declaration map.

Finite degree regimes, regular bipartite graph construction, simultaneous proportional repair, girth obstructions and additive costs for independent deletions. The alternative probabilistic argument and the conversion into asymptotic notation remain analytical.

## Reproduction

Use Linux, Lean 4.12.0 with its bundled standard library, Python 3.12, GNU grep and a POSIX shell. With elan installed, run `elan toolchain install leanprover/lean4:v4.12.0` once. From this directory run `sh verify.sh`. Use `sh verify.sh lean` for proof checking or `sh verify.sh finite` for computational comparisons. No network access is needed after installing the toolchain. Checksums cover every distributed file except SHA256SUMS. The formal build uses fresh directories and compares the output with the reference log. Shared example scripts also exercise related coloring problems.

## Interpretation

A passing build verifies the Lean statements. Review the hypotheses and their correspondence to the manuscript separately. The experiments cover finite instances. Khara developed the mathematical framework and problem formulations. OpenAI’s ChatGPT assisted with proof development, implementation, testing and editing.
