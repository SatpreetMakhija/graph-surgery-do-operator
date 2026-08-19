import CausalCapabilities.DoSemantics.Basic

/-!
# Graph--mechanism correspondence

This file proves the central theorem of "Graph Surgery and the Do-Operator":
replacing targeted mechanisms by constants and then extracting actual
dependencies gives exactly the graph obtained by extracting dependencies first
and deleting arrows into the intervention targets.
-/

set_option autoImplicit false

namespace CausalCapabilities.DoSemantics

universe uV uValue uExogenous

variable {V : Type uV}
variable {Value : V → Type uValue}
variable {Exogenous : Type uExogenous}

/-- Coordinate form of the graph--mechanism correspondence. -/
theorem dependsOn_replace_iff
    (F : MechanismFamily Value Exogenous) (ι : Intervention Value) (w v : V) :
    DependsOn (replace F ι) w v ↔ DependsOn F w v ∧ ¬ι.Targets v := by
  cases hι : ι v with
  | none =>
      simp [DependsOn, replace, Intervention.Targets, hι]
  | some value =>
      simp [DependsOn, replace, Intervention.Targets, hι]

/-- **Graph--mechanism correspondence.** Constant mechanism replacement
commutes with dependency extraction and graph surgery. -/
theorem dependencyGraph_replace
    (F : MechanismFamily Value Exogenous) (ι : Intervention Value) :
    dependencyGraph (replace F ι) =
      surgery (dependencyGraph F) ι.Targets := by
  funext w v
  apply propext
  exact dependsOn_replace_iff F ι w v

end CausalCapabilities.DoSemantics
