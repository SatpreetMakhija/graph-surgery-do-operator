import Mathlib.Data.Fintype.Basic

/-!
# Semantic ingredients for hard interventions

This file gives the representation-independent substrate for the paper
"Graph Surgery and the Do-Operator".  Endogenous variables may have different
value types.  A mechanism receives an exogenous state and a complete world;
its actual endogenous dependencies are then extracted extensionally.

No acyclicity assumption is made here.  The graph--mechanism correspondence is
valid for arbitrary mechanism families; acyclicity is needed only later, when
causal models and their unique runs are introduced.
-/

set_option autoImplicit false

namespace CausalCapabilities.DoSemantics

universe uV uValue uExogenous

variable {V : Type uV}

/-- A complete, type-correct assignment of values to endogenous variables. -/
abbrev World (Value : V → Type uValue) := (v : V) → Value v

/-- A family of structural mechanisms with a common world domain. -/
abbrev MechanismFamily (Value : V → Type uValue) (Exogenous : Type uExogenous) :=
  (v : V) → Exogenous → World Value → Value v

/-- Two worlds agree away from the possibly exceptional coordinate `w`. -/
def AgreeExcept {Value : V → Type uValue} (w : V)
    (x y : World Value) : Prop :=
  ∀ z, z ≠ w → x z = y z

/-- The mechanism at `v` actually depends on `w` when changing only `w` can
change the mechanism's output, for some exogenous state and pair of worlds. -/
def DependsOn {Value : V → Type uValue} {Exogenous : Type uExogenous}
    (F : MechanismFamily Value Exogenous) (w v : V) : Prop :=
  ∃ u x y, AgreeExcept w x y ∧ F v u x ≠ F v u y

/-- The actual dependency graph extracted from a mechanism family.  It is an
edge relation rather than a bundled DAG because an arbitrary family may be
cyclic. -/
def dependencyGraph {Value : V → Type uValue} {Exogenous : Type uExogenous}
    (F : MechanismFamily Value Exogenous) : V → V → Prop :=
  DependsOn F

/-- A type-respecting partial assignment of intervention values. -/
abbrev Intervention (Value : V → Type uValue) := (v : V) → Option (Value v)

namespace Intervention

/-- `ι` targets `v` exactly when it supplies a value there. -/
def Targets {Value : V → Type uValue} (ι : Intervention Value) (v : V) : Prop :=
  ∃ value, ι v = some value

/-- The finite target set corresponding to a dependent partial assignment. -/
noncomputable def targetSet [Fintype V] {Value : V → Type uValue}
    (ι : Intervention Value) : Finset V := by
  classical
  exact Finset.univ.filter ι.Targets

@[simp] theorem mem_targetSet [Fintype V] {Value : V → Type uValue}
    (ι : Intervention Value) (v : V) :
    v ∈ ι.targetSet ↔ ι.Targets v := by
  classical
  simp [targetSet]

end Intervention

/-- Replace every targeted mechanism by the corresponding constant mechanism. -/
def replace {Value : V → Type uValue} {Exogenous : Type uExogenous}
    (F : MechanismFamily Value Exogenous) (ι : Intervention Value) :
    MechanismFamily Value Exogenous :=
  fun v u x =>
    match ι v with
    | some value => value
    | none => F v u x

/-- Delete precisely the arrows entering vertices in `targets`. -/
def surgery (edge : V → V → Prop) (targets : V → Prop) : V → V → Prop :=
  fun w v => edge w v ∧ ¬targets v

end CausalCapabilities.DoSemantics
