import CausalCapabilities.DoSemantics.Model

/-!
# Sequential hard interventions

Sequential interventions combine by taking the union of their target sets and
retaining the value supplied by the later intervention at every overlap.
-/

set_option autoImplicit false

namespace CausalCapabilities.DoSemantics

universe uV uValue uExogenous

variable {V : Type uV}
variable {Value : V → Type uValue}
variable {Exogenous : Type uExogenous}

namespace Intervention

/-- Combine two sequential interventions.  `later` wins wherever both are
defined. -/
def override (first later : Intervention Value) : Intervention Value :=
  fun v =>
    match later v with
    | some value => some value
    | none => first v

@[simp] theorem override_apply_some (first later : Intervention Value) (v : V)
    (value : Value v) (h : later v = some value) :
    (first.override later) v = some value := by
  simp [override, h]

@[simp] theorem override_apply_none (first later : Intervention Value) (v : V)
    (h : later v = none) :
    (first.override later) v = first v := by
  simp [override, h]

theorem targets_override_iff (first later : Intervention Value) (v : V) :
    (first.override later).Targets v ↔ first.Targets v ∨ later.Targets v := by
  cases hLater : later v with
  | none => simp [Targets, override, hLater]
  | some value => simp [Targets, override, hLater]

@[simp] theorem targetSet_override [DecidableEq V] [Fintype V]
    (first later : Intervention Value) :
    (first.override later).targetSet = first.targetSet ∪ later.targetSet := by
  classical
  ext v
  simp [targets_override_iff]

@[simp] theorem empty_override (ι : Intervention Value) :
    (Model.emptyIntervention (Value := Value)).override ι = ι := by
  funext v
  cases hι : ι v <;> simp [override, Model.emptyIntervention, hι]

@[simp] theorem override_empty (ι : Intervention Value) :
    ι.override (Model.emptyIntervention (Value := Value)) = ι := by
  rfl

@[simp] theorem override_self (ι : Intervention Value) : ι.override ι = ι := by
  funext v
  cases hι : ι v <;> simp [override, hι]

/-- Interventions with disjoint targets combine in either order. -/
theorem override_comm_of_disjoint (first later : Intervention Value)
    [DecidableEq V] [Fintype V]
    (hDisjoint : Disjoint first.targetSet later.targetSet) :
    first.override later = later.override first := by
  funext v
  cases hFirst : first v with
  | none =>
      cases hLater : later v <;> simp [override, hFirst, hLater]
  | some firstValue =>
      have hFirstTarget : first.Targets v := ⟨firstValue, hFirst⟩
      have hLaterNotTarget : ¬later.Targets v := by
        intro hLaterTarget
        exact Finset.disjoint_left.mp hDisjoint
          ((first.mem_targetSet v).2 hFirstTarget)
          ((later.mem_targetSet v).2 hLaterTarget)
      cases hLater : later v with
      | none => simp [override, hFirst, hLater]
      | some laterValue =>
          exact False.elim (hLaterNotTarget ⟨laterValue, hLater⟩)

end Intervention

/-- Replacing mechanisms sequentially is the same as one replacement in which
the later intervention wins. -/
theorem replace_replace (F : MechanismFamily Value Exogenous)
    (first later : Intervention Value) :
    replace (replace F first) later = replace F (first.override later) := by
  funext v u x
  cases hLater : later v with
  | some value => simp [replace, Intervention.override, hLater]
  | none =>
      cases hFirst : first v <;>
        simp [replace, Intervention.override, hLater, hFirst]

namespace Model

variable [DecidableEq V] [Fintype V]

/-- **Sequential interventions.** Two successive interventions equal one
intervention with the union of targets and the later value at overlaps. -/
theorem intervene_intervene (M : Model Value Exogenous)
    (first later : Intervention Value) :
    (M.intervene first).intervene later = M.intervene (first.override later) := by
  apply Model.ext
  · simp only [intervene, Intervention.targetSet_override]
    exact CausalCapabilities.DAG.intervene_union
      M.graph first.targetSet later.targetSet
  · exact replace_replace M.mechanisms first later

/-- The empty intervention does nothing. -/
@[simp] theorem intervene_empty (M : Model Value Exogenous) :
    M.intervene (emptyIntervention (Value := Value)) = M := by
  apply Model.ext
  · simp [intervene]
  · funext v u x
    simp [intervene, replace, emptyIntervention]

/-- Repeating an intervention has no further effect. -/
@[simp] theorem intervene_idem (M : Model Value Exogenous)
    (ι : Intervention Value) :
    (M.intervene ι).intervene ι = M.intervene ι := by
  rw [intervene_intervene, Intervention.override_self]

/-- Interventions with disjoint target sets may be applied in either order. -/
theorem intervene_comm_of_disjoint (M : Model Value Exogenous)
    (first later : Intervention Value)
    (hDisjoint : Disjoint first.targetSet later.targetSet) :
    (M.intervene first).intervene later =
      (M.intervene later).intervene first := by
  rw [intervene_intervene, intervene_intervene,
    Intervention.override_comm_of_disjoint first later hDisjoint]

/-- At every target of the later intervention, sequential replacement installs
the later constant value. -/
theorem later_value_wins (M : Model Value Exogenous)
    (first later : Intervention Value) (v : V) (value : Value v)
    (h : later v = some value) (u : Exogenous) (x : World Value) :
    ((M.intervene first).intervene later).mechanisms v u x = value := by
  simp [intervene, replace, h]

end Model

end CausalCapabilities.DoSemantics
