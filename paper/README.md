# Paper

This directory contains the source and compiled repository version of:

> Satpreet Makhija. *Graph Surgery and the Do-Operator: A Precise
> Correspondence for Acyclic Structural Causal Models*. arXiv:2608.17634,
> 2026.

The checked-in PDF includes the Lean mechanization statement and repository
link. These additions postdate arXiv v1 and are intended for the next arXiv
version.

Build and check the PDF with:

```sh
make check
```

The output is `do-operator-semantics.pdf`. The check fails on unresolved
references, LaTeX/package warnings, or overfull boxes in the final LaTeX log.

Build an arXiv upload archive with:

```sh
make arxiv
```

The source archive is written under `output/arxiv/`. It contains the five
paper-processing files at its root and a clean, dependency-pinned snapshot of
the Lean project under `anc/lean-mechanization/`, following arXiv's ancillary
file convention. Build products, downloaded dependencies, Git metadata, and
the compiled PDF are excluded. Both paper figures are drawn directly in TikZ;
there are no external figure assets.
