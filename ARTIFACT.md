# Artifact evaluation and reproduction guide

## Scope

This repository is a self-contained source artifact for *Graph Surgery and the
Do-Operator*. It contains exactly two research outputs: the paper and the Lean
4 mechanization of its principal results. No experimental datasets or
unpublished auxiliary projects are required.

## Prerequisites

For the Lean development:

- Git;
- `elan`, which selects the version in `mechanization/lean-toolchain`;
- Lake, supplied by the selected Lean toolchain; and
- network access for the first dependency fetch.

For the paper:

- a TeX Live distribution with `latexmk`, BibTeX, TikZ/PGF, `mathtools`,
  `amssymb`, and `hyperref`;
- POSIX `make` and `grep`.

The repository vendors the LNCS class and bibliography style used to render the
paper. Their provenance and licensing status are recorded in
`THIRD_PARTY_NOTICES.md`.

## Complete check

From the repository root, run:

```sh
make check
```

Success requires both component checks to finish. The final Lean line is:

```text
Do-semantics Lean build and trust audit passed.
```

The paper check requires a successful PDF build with no unresolved references,
LaTeX/package warnings, or overfull boxes in the final log.

## Lean-only protocol

```sh
cd mechanization
lake build CausalCapabilities.DoSemantics
lake env lean DoSemanticsAudit.lean
./check.sh
```

`lake-manifest.json` locks every transitive dependency. The direct CausalForge
dependency is pinned by commit hash in `lakefile.toml`; Mathlib and the other
transitive revisions are fixed by the manifest.

The audit has three layers:

1. the Lean kernel checks every declaration imported by
   `CausalCapabilities.DoSemantics`;
2. `DoSemanticsAudit.lean` prints the axiom footprint of each headline theorem;
3. `check.sh` rejects `sorry`, `admit`, or a custom `axiom` declaration in the
   do-semantics source.

The expected standard axiom footprint consists only of `propext`,
`Classical.choice`, and `Quot.sound`, depending on the theorem.

## Paper-only protocol

```sh
cd paper
make check
```

The resulting file is `paper/do-operator-semantics.pdf`. To create an arXiv
source bundle, run `make arxiv`; the tarball is written below `paper/output/`
and is intentionally not tracked. The bundle places a clean snapshot of this
Lean project under `anc/lean-mechanization/`, so arXiv preserves the code as
version-specific ancillary material without treating it as a TeX input.

## Clean rebuild

To remove generated build products while preserving the checked-in reference
PDF:

```sh
make clean
```

For a genuinely fresh Lean dependency fetch, also remove
`mechanization/.lake/` or perform the check in a fresh clone. This directory is
ignored by Git and is never part of the artifact.

## Repository hygiene

The public tree intentionally excludes `.lake/`, LaTeX auxiliary files,
arXiv tarballs, editor state, `.DS_Store`, and all files from the parent research
repository that are unrelated to this paper. Continuous integration repeats the
Lean and paper checks on every push and pull request.
