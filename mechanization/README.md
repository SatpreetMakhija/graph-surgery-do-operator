# Lean mechanization

This directory is a standalone Lean 4 project for the principal results in
*Graph Surgery and the Do-Operator*. The modules are ordered by scientific
priority: the representation-independent headline theorem comes first;
causal-model, evaluation, composition, and locality layers follow.

## Paper-to-Lean theorem map

| Paper result | Lean declaration | Source | Status |
| --- | --- | --- | --- |
| Lemma 1: only parents matter | `Model.only_parents_matter` | [`Evaluation.lean`](CausalCapabilities/DoSemantics/Evaluation.lean) | Verified |
| Lemma 2: unique evaluation | `Model.unique_evaluation` | [`Evaluation.lean`](CausalCapabilities/DoSemantics/Evaluation.lean) | Verified |
| Theorem 1: graph--mechanism correspondence | `dependencyGraph_replace` | [`Correspondence.lean`](CausalCapabilities/DoSemantics/Correspondence.lean) | Verified |
| Corollary 1: supplied-graph condition | `Model.dependencyGraph_replace_eq_intervene_iff` | [`Model.lean`](CausalCapabilities/DoSemantics/Model.lean) | Verified |
| Uniform agreement iff exact | `Model.all_interventions_agree_iff_exact` | [`Model.lean`](CausalCapabilities/DoSemantics/Model.lean) | Verified |
| Corollary 2: equality of runs | `Model.intervene_run_eq_exactify` | [`ExactRoute.lean`](CausalCapabilities/DoSemantics/ExactRoute.lean) | Verified |
| Corollary 2: model equality when exact | `Model.intervene_eq_exactify_of_exact` | [`ExactRoute.lean`](CausalCapabilities/DoSemantics/ExactRoute.lean) | Verified |
| Corollary 3: intervention equation | `Model.intervention_equation` | [`Evaluation.lean`](CausalCapabilities/DoSemantics/Evaluation.lean) | Verified |
| Theorem 2: sequential interventions | `Model.intervene_intervene` | [`Composition.lean`](CausalCapabilities/DoSemantics/Composition.lean) | Verified |
| Empty/idempotent/commuting laws | `Model.intervene_empty`, `Model.intervene_idem`, `Model.intervene_comm_of_disjoint` | [`Composition.lean`](CausalCapabilities/DoSemantics/Composition.lean) | Verified |
| Theorem 3: actual-ancestor locality | `Model.intervention_locality` | [`Locality.lean`](CausalCapabilities/DoSemantics/Locality.lean) | Verified |
| Corollary 5: discard outside targets | `Model.intervene_restrictTo_actualAncestralSet` | [`Locality.lean`](CausalCapabilities/DoSemantics/Locality.lean) | Verified |
| Three-variable `do(B = 7)` example | `Examples.doBSeven_run` | [`Examples.lean`](CausalCapabilities/DoSemantics/Examples.lean) | Verified |

The cancellation paragraph following the locality corollary is an explanatory
counterexample, not a principal theorem, and is not included as a separate Lean
declaration.

## Build and audit

From this directory:

```sh
./check.sh
```

Equivalent explicit commands are:

```sh
lake build CausalCapabilities.DoSemantics
lake env lean DoSemanticsAudit.lean
```

The compiler version is fixed by `lean-toolchain`. Direct and transitive
dependencies are fixed by `lakefile.toml` and `lake-manifest.json`.

`DoSemanticsAudit.lean` prints the axiom footprint of each headline theorem.
The check script also rejects `sorry`, `admit`, and custom axiom declarations
in the do-semantics source. The resulting footprints use only Lean's standard
logical axioms (`propext`, `Classical.choice`, and `Quot.sound`) as applicable.

## Source structure

- `Basic.lean`: worlds, mechanisms, interventions, actual dependencies, and
  graph surgery.
- `Correspondence.lean`: the central commuting theorem, independent of
  finiteness and acyclicity.
- `Model.lean`: compatible/exact models and the supplied-graph theorem.
- `Composition.lean`: override algebra and sequential interventions.
- `Evaluation.lean`: topological evaluation, uniqueness, and the intervention
  equation.
- `ExactRoute.lean`: agreement of supplied-graph and exact-graph routes.
- `Locality.lean`: actual-ancestor locality and restriction.
- `Examples.lean`: the paper's concrete three-variable calculation.
