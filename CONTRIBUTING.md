# Contributing

Corrections, portability improvements, and proof simplifications are welcome.
Please open an issue before proposing a change that alters a mathematical
statement or the paper's notation.

Before submitting a pull request, run:

```sh
make check
```

Lean changes must remain free of `sorry`, `admit`, and custom axioms. New or
renamed results that correspond to paper statements should also update the
theorem map in `mechanization/README.md` and the audit declarations in
`mechanization/DoSemanticsAudit.lean`.

Paper changes should leave the final LaTeX log free of unresolved references,
warnings, and overfull boxes. Do not commit LaTeX intermediates or `.lake/`
contents.
