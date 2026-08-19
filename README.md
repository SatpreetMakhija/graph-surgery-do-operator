# Graph Surgery and the Do-Operator

[![CI](https://github.com/SatpreetMakhija/graph-surgery-do-operator/actions/workflows/ci.yml/badge.svg)](https://github.com/SatpreetMakhija/graph-surgery-do-operator/actions/workflows/ci.yml)
[![arXiv](https://img.shields.io/badge/arXiv-2608.17634-b31b1b.svg)](https://arxiv.org/abs/2608.17634)
[![License: CC BY 4.0](https://img.shields.io/badge/License-CC_BY_4.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/)

Paper sources and Lean 4 mechanization for:

> Satpreet Makhija. *Graph Surgery and the Do-Operator: A Precise
> Correspondence for Acyclic Structural Causal Models*. arXiv:2608.17634,
> 2026. DOI: [10.48550/arXiv.2608.17634](https://doi.org/10.48550/arXiv.2608.17634).

The central result makes precise the relationship between the graphical and
functional accounts of a hard intervention. If `Graph(F)` extracts the actual
dependencies of a mechanism family and `F^ι` replaces targeted mechanisms by
constants, then

<p align="center">
  <strong>Graph(<em>F</em><sup>ι</sup>) = Surg(Graph(<em>F</em>), <em>T</em><sub>ι</sub>).</strong>
</p>

The Lean theorem is
[`CausalCapabilities.DoSemantics.dependencyGraph_replace`](mechanization/CausalCapabilities/DoSemantics/Correspondence.lean).
Its formal statement is stronger than the acyclic-model presentation: it does
not require the variable type to be finite and does not assume acyclicity.

## Contents

- [`paper/do-operator-semantics.pdf`](paper/do-operator-semantics.pdf): the
  compiled paper, including the mechanization statement.
- [`paper/`](paper/): complete LaTeX and BibTeX sources.
- [`mechanization/`](mechanization/): standalone Lean project with a pinned
  compiler and dependency graph.
- [`mechanization/README.md`](mechanization/README.md): paper-to-Lean theorem
  cross-reference.
- [`ARTIFACT.md`](ARTIFACT.md): clean-build protocol, expected output, and
  trust boundary.
- [`CITATION.cff`](CITATION.cff): machine-readable citation metadata.

## Reproduce

The fastest complete check is:

```sh
make check
```

This rebuilds the PDF, builds the full Lean development, prints the axiom
footprints of the headline theorems, and scans the formal source for proof
placeholders or custom axioms. The first Lean build downloads the versions
locked in `mechanization/lake-manifest.json` and can therefore take
substantially longer than later builds.

To check only one component:

```sh
make paper
make mechanization
```

See [`ARTIFACT.md`](ARTIFACT.md) for prerequisites and a fully explicit
reproduction protocol.

## Verification status

The Lean artifact covers the central graph--mechanism theorem, compatibility
and exactness for supplied graphs, unique evaluation and the intervention
equation, equality of the two intervention routes, sequential-intervention
laws, actual-ancestor locality, and the paper's three-variable worked example.
Every item in the theorem map is complete.

No do-semantics declaration uses `sorry`, `admit`, or a custom axiom. The
reported dependencies of the headline theorems are limited to Lean's standard
logical principles `propext`, `Classical.choice`, and `Quot.sound` as
applicable.

## Funding

This work was supported by the Anusandhan National Research Foundation (ANRF),
Government of India, under the Prime Minister Early Career Research Grant
ANRF/ECRG/2025/001136/ENS.

## License

Except for the explicitly identified third-party LaTeX support files, the
paper, documentation, and Lean source are copyright 2026 Satpreet Makhija and
licensed under the [Creative Commons Attribution 4.0 International
License](LICENSE), matching the license selected for the arXiv paper. See
[`THIRD_PARTY_NOTICES.md`](THIRD_PARTY_NOTICES.md) for exclusions and upstream
licenses.
