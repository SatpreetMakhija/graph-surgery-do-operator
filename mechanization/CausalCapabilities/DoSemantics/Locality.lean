import CausalCapabilities.DoSemantics.ExactRoute

/-!
# Dependence on actual ancestors

An outcome depends only on intervention values imposed inside its ancestral set
in the actual dependency graph.  The result is stated as pointwise agreement on
an outcome finset, the dependent-type-safe form of equality of restrictions.
-/

set_option autoImplicit false

namespace CausalCapabilities.DoSemantics

open Causalean

universe uV uValue uExogenous

variable {V : Type uV} [DecidableEq V]
variable {Value : V → Type uValue}
variable {Exogenous : Type uExogenous}

namespace World

/-- Two worlds agree on every coordinate in `S`. -/
def AgreeOn (x y : World Value) (S : Finset V) : Prop :=
  ∀ v, v ∈ S → x v = y v

end World

namespace Intervention

/-- Two interventions agree on every variable in `S`, including agreement on
whether each variable is targeted. -/
def AgreeOn (ι κ : Intervention Value) (S : Finset V) : Prop :=
  ∀ v, v ∈ S → ι v = κ v

/-- Discard every intervention target outside `S`. -/
def restrictTo (ι : Intervention Value) (S : Finset V) : Intervention Value :=
  fun v => if v ∈ S then ι v else none

theorem agreeOn_restrictTo (ι : Intervention Value) (S : Finset V) :
    ι.AgreeOn (ι.restrictTo S) S := by
  intro v hv
  simp [restrictTo, hv]

end Intervention

namespace Model

variable [Fintype V]

/-- The outcome set together with all of its ancestors in the actual dependency
graph. -/
noncomputable def actualAncestralSet (M : Model Value Exogenous)
    (outcomes : Finset V) : Finset V :=
  M.actualDAG.ancestralSet outcomes

theorem mem_actualAncestralSet_of_mem (M : Model Value Exogenous)
    (outcomes : Finset V) {v : V} (hv : v ∈ outcomes) :
    v ∈ M.actualAncestralSet outcomes := by
  simp [actualAncestralSet, Causalean.DAG.ancestralSet, hv]

/-- Actual ancestral sets are closed under taking actual parents. -/
theorem actual_parent_mem_actualAncestralSet (M : Model Value Exogenous)
    (outcomes : Finset V) {w v : V}
    (hEdge : M.actualDAG.edge w v)
    (hv : v ∈ M.actualAncestralSet outcomes) :
    w ∈ M.actualAncestralSet outcomes := by
  simp only [actualAncestralSet, Causalean.DAG.ancestralSet,
    Causalean.DAG.ancestorsSet, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and] at hv ⊢
  rcases hv with hvOutcome | ⟨o, ho, hvo⟩
  · exact Or.inr ⟨v, hvOutcome, Causalean.DAG.isAncestor.edge hEdge⟩
  · exact Or.inr ⟨o, ho,
      M.actualDAG.isAncestor_trans
        (Causalean.DAG.isAncestor.edge hEdge) hvo⟩

variable [∀ v, Nonempty (Value v)]

/-- **Dependence on ancestors.** Interventions agreeing on the actual ancestral
set of the outcomes induce runs agreeing on those outcomes. -/
theorem intervention_locality (M : Model Value Exogenous)
    (outcomes : Finset V) (ι κ : Intervention Value)
    (hAgree : ι.AgreeOn κ (M.actualAncestralSet outcomes))
    (u : Exogenous) :
    World.AgreeOn ((M.intervene ι).run u) ((M.intervene κ).run u) outcomes := by
  intro outcome hOutcome
  have hOutcomeAnc : outcome ∈ M.actualAncestralSet outcomes :=
    M.mem_actualAncestralSet_of_mem outcomes hOutcome
  revert hOutcomeAnc
  apply (measure fun v => M.actualDAG.topoOrder v).wf.induction outcome
  intro v ih hvAnc
  have hIntervention : ι v = κ v := hAgree v hvAnc
  cases hι : ι v with
  | some value =>
      have hκ : κ v = some value := by
        rw [← hIntervention]
        exact hι
      calc
        (M.intervene ι).run u v = value := by
          rw [(M.intervene ι).run_equation]
          simp [intervene, replace, hι]
        _ = (M.intervene κ).run u v := by
          rw [(M.intervene κ).run_equation]
          simp [intervene, replace, hκ]
  | none =>
      have hκ : κ v = none := by
        rw [← hIntervention]
        exact hι
      calc
        (M.intervene ι).run u v =
            M.mechanisms v u ((M.intervene ι).run u) := by
          rw [(M.intervene ι).run_equation]
          simp [intervene, replace, hι]
        _ = M.mechanisms v u ((M.intervene κ).run u) := by
          apply M.exactify.only_parents_matter v u
          intro parent hParent
          apply ih parent (M.actualDAG.topoOrder_lt parent v hParent)
          exact M.actual_parent_mem_actualAncestralSet outcomes hParent hvAnc
        _ = (M.intervene κ).run u v := by
          rw [(M.intervene κ).run_equation]
          simp [intervene, replace, hκ]

/-- Discarding intervention targets outside the actual ancestors of the outcome
set does not change the outcome. -/
theorem intervene_restrictTo_actualAncestralSet (M : Model Value Exogenous)
    (outcomes : Finset V) (ι : Intervention Value) (u : Exogenous) :
    World.AgreeOn ((M.intervene ι).run u)
      ((M.intervene (ι.restrictTo (M.actualAncestralSet outcomes))).run u)
      outcomes := by
  apply M.intervention_locality outcomes
  exact ι.agreeOn_restrictTo (M.actualAncestralSet outcomes)

/-- An intervention with no target among the actual ancestors of the outcomes
cannot change those outcomes. -/
theorem intervene_outside_actualAncestors (M : Model Value Exogenous)
    (outcomes : Finset V) (ι : Intervention Value)
    (hOutside : ∀ v, v ∈ M.actualAncestralSet outcomes → ¬ι.Targets v)
    (u : Exogenous) :
    World.AgreeOn ((M.intervene ι).run u) (M.run u) outcomes := by
  have hAgree : ι.AgreeOn (emptyIntervention (Value := Value))
      (M.actualAncestralSet outcomes) := by
    intro v hv
    have hNotTarget := hOutside v hv
    cases hι : ι v with
    | none => rfl
    | some value => exact False.elim (hNotTarget ⟨value, hι⟩)
  have hLocal := M.intervention_locality outcomes ι
    (emptyIntervention (Value := Value)) hAgree u
  simpa using hLocal

end Model

end CausalCapabilities.DoSemantics
