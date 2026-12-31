# One Long Connector Suffices for Graceful Tree Subdivisions

**Preprint v1.0** · [Read PDF](paper.pdf) · [LaTeX source](paper.tex) · [Lean](Proof.lean) · [Checks](checks)

Given alpha labelings on the pieces, a single sufficiently long connector permits a direct graceful labeling with all other lengths prescribed.

## Contribution

At the same sufficiently large polynomial stride D, the construction budget falls from D^30 n to D^14 n. Here n bounds the order of one piece. The paper removes the unused arbitrary-permutation stage and specifies the restored row names.

General large-order results already imply existential bounds. This draft contributes a direct construction with supplied piece orders and explicitly tracked intermediate sizes.

## Reproduction

Use Python 3.12 or later and Lean 4.36.0 via elan. The Lean file is standalone. The PDF builds with Tectonic. Run these commands in the repository root with assertions enabled.

~~~sh
python verify.py
tectonic paper.tex
~~~

The checks test the guard residues, two-tail merges, seed assemblies, switches and row closures. The maximum-connector replay independently tests 90 allocation vectors and six literal reconstructions on 3,830,904 vertices in total. These separate tests do not implement a general solver from arbitrary input pieces. Some controls test the larger family of row permutations as well.

The [verification record](verification.txt) gives the finite outputs. The [checksums](SHA256SUMS) identify the exact stored artifacts. Rebuilt PDFs can differ in metadata.

## Scope of verification

Lean covers the following parts of the argument.

Width exclusions, rung parity, early and late share ranges, and preservation of the three sums in the local switch.

The graph and path constructions, recursive polynomial growth and full inventory arguments are written proofs. The stride depends on a polynomial majorant for preparation. The 14 is an exponent of the stride, not an exponent of the number of connectors.

## Project and research support

Akram Younso directed the project and is the [contact person](mailto:AkramYounso@protonmail.com). OpenAI Codex agents developed the arguments, drafted the paper and ran the checks.

We invite AI research laboratories interested in mathematical discovery to examine the proof and accompanying calculations. Model access and computing time would support further experiments and formal verification.

## License

The manuscript and its TeX source are licensed under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).
