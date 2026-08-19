import CausalCapabilities.DoSemantics.Locality
import CausalCapabilities.DoSemantics.Examples

/-!
# Mechanization of graph surgery and the do-operator

The modules are intentionally dependency-ordered by scientific priority:

1. `Correspondence`: the headline graph--mechanism theorem.
2. `Model`: compatibility, exactness, and agreement with a supplied DAG.
3. `Composition`: sequential intervention algebra.

Later modules extend this trusted core with evaluation and ancestor locality.
-/
