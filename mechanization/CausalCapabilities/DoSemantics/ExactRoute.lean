import CausalCapabilities.DoSemantics.Evaluation

/-!
# The exact dependency-graph route

Replacing mechanisms and then bundling their actual dependency graph gives an
exact model.  It has the same run as the surgically modified supplied model;
when the starting model is exact, the two intervened models are equal.
-/

set_option autoImplicit false

namespace CausalCapabilities.DoSemantics

open Causalean

universe uV uValue uExogenous

variable {V : Type uV} [DecidableEq V] [Fintype V]
variable {Value : V → Type uValue}
variable {Exogenous : Type uExogenous}

namespace Model

/-- Bundle a model's actual dependency relation as a DAG.  Acyclicity follows
because compatibility embeds every actual edge in the supplied DAG. -/
noncomputable def actualDAG (M : Model Value Exogenous) : Causalean.DAG V where
  edge := dependencyGraph M.mechanisms
  decEdge := Classical.decRel _
  acyclic := by
    intro v cycle
    apply M.graph.acyclic v
    have lift : ∀ {a b},
        Relation.TransGen (dependencyGraph M.mechanisms) a b →
          Relation.TransGen M.graph.edge a b := by
      intro a b path
      induction path with
      | single h => exact Relation.TransGen.single (M.compatible _ _ h)
      | tail _ h ih => exact ih.tail (M.compatible _ _ h)
    exact lift cycle

/-- Equip a mechanism family with its actual dependency DAG. -/
noncomputable def exactify (M : Model Value Exogenous) : Model Value Exogenous where
  graph := M.actualDAG
  mechanisms := M.mechanisms
  compatible := by
    intro w v h
    exact h

/-- `exactify` is exact by construction. -/
theorem exactify_exact (M : Model Value Exogenous) : M.exactify.Exact := by
  intro w v
  rfl

/-- The supplied-graph route and exact-dependency-graph route always induce the
same run because they carry the same replaced mechanisms. -/
theorem intervene_run_eq_exactify (M : Model Value Exogenous)
    [∀ v, Nonempty (Value v)]
    (ι : Intervention Value) (u : Exogenous) :
    (M.intervene ι).run u = (M.intervene ι).exactify.run u := by
  apply run_eq_of_mechanisms_eq
  rfl

/-- If the starting model is exact, surgery on its supplied graph equals the
exact graph extracted after mechanism replacement; hence the complete models,
not merely their runs, are equal. -/
theorem intervene_eq_exactify_of_exact (M : Model Value Exogenous)
    (hExact : M.Exact) (ι : Intervention Value) :
    M.intervene ι = (M.intervene ι).exactify := by
  apply Model.ext
  · apply CausalCapabilities.DAG.ext_edge
    intro w v
    have hRelations :=
      M.dependencyGraph_replace_eq_intervene_of_exact hExact ι
    exact Iff.of_eq (congrFun (congrFun hRelations w) v).symm
  · rfl

end Model

end CausalCapabilities.DoSemantics
