import CausalCapabilities.DoSemantics.Composition

/-!
# Acyclic evaluation of structural mechanisms

This file proves that compatibility makes every mechanism depend only on its
supplied parents, then constructs and characterizes the unique world satisfying
the structural equations.
-/

set_option autoImplicit false

namespace CausalCapabilities.DoSemantics

open Causalean

universe uV uValue uExogenous

variable {V : Type uV} [DecidableEq V]
variable {Value : V → Type uValue}
variable {Exogenous : Type uExogenous}

namespace World

/-- Replace the coordinates in `changed` by their values in `y`. -/
def patch (x y : World Value) (changed : Finset V) : World Value :=
  fun v => if v ∈ changed then y v else x v

@[simp] theorem patch_empty (x y : World Value) : patch x y ∅ = x := by
  funext v
  simp [patch]

@[simp] theorem patch_univ [Fintype V] (x y : World Value) :
    patch x y Finset.univ = y := by
  funext v
  simp [patch]

/-- Adding `w` to the patched coordinates changes at most coordinate `w`. -/
theorem agreeExcept_patch_insert (x y : World Value) (changed : Finset V)
    (w : V) :
    AgreeExcept w (patch x y changed) (patch x y (insert w changed)) := by
  intro z hzw
  simp [patch, hzw]

/-- If `x` and `y` already agree at `w`, adding `w` to the patch changes
nothing. -/
theorem patch_insert_of_eq (x y : World Value) (changed : Finset V)
    (w : V) (hw : x w = y w) :
    patch x y (insert w changed) = patch x y changed := by
  funext z
  by_cases hzw : z = w
  · subst z
    simp [patch, hw]
  · simp [patch, hzw]

end World

/-- Finite coordinate telescoping: if every coordinate at which `x` and `y`
differ is not an actual dependency of the mechanism at `v`, then that mechanism
has the same value on both worlds. -/
theorem mechanism_eq_of_no_changed_dependency
    [Fintype V]
    (F : MechanismFamily Value Exogenous) (u : Exogenous) (v : V)
    (x y : World Value)
    (hNoDependency : ∀ w, x w ≠ y w → ¬DependsOn F w v) :
    F v u x = F v u y := by
  have hPatch : ∀ changed : Finset V,
      F v u x = F v u (World.patch x y changed) := by
    intro changed
    induction changed using Finset.induction with
    | empty => simp
    | @insert w changed hw ih =>
        calc
          F v u x = F v u (World.patch x y changed) := ih
          _ = F v u (World.patch x y (insert w changed)) := by
            by_cases hxy : x w = y w
            · rw [World.patch_insert_of_eq x y changed w hxy]
            · apply Classical.byContradiction
              intro hDifferent
              exact (hNoDependency w hxy)
                ⟨u, World.patch x y changed,
                  World.patch x y (insert w changed),
                  World.agreeExcept_patch_insert x y changed w,
                  hDifferent⟩
  simpa using hPatch Finset.univ

namespace Model

variable [Fintype V]

/-- **Only parents matter.** Compatibility implies that a mechanism's value is
fixed by the values at its supplied parents. -/
theorem only_parents_matter (M : Model Value Exogenous) (v : V)
    (u : Exogenous) (x y : World Value)
    (hParents : ∀ w, M.graph.edge w v → x w = y w) :
    M.mechanisms v u x = M.mechanisms v u y := by
  apply mechanism_eq_of_no_changed_dependency M.mechanisms u v x y
  intro w hDifferent hDepends
  exact hDifferent (hParents w (M.compatible w v hDepends))

variable [∀ v, Nonempty (Value v)]

/-- A world satisfies all structural equations of `M` at exogenous state `u`. -/
def Satisfies (M : Model Value Exogenous) (u : Exogenous)
    (x : World Value) : Prop :=
  ∀ v, x v = M.mechanisms v u x

/-- An arbitrary type-correct world, used only to fill coordinates that occur
after the node currently being evaluated.  Parent sufficiency makes those
temporary values semantically irrelevant. -/
noncomputable def defaultWorld : World Value :=
  fun v => Classical.choice (inferInstance : Nonempty (Value v))

/-- Evaluate a model recursively along the canonical topological rank of its
supplied DAG. -/
noncomputable def runCandidate (M : Model Value Exogenous)
    (u : Exogenous) : World Value :=
  WellFounded.fix (measure fun v => M.graph.topoOrder v).wf
    (fun v previous =>
      M.mechanisms v u fun w =>
        if h : M.graph.topoOrder w < M.graph.topoOrder v then
          previous w h
        else
          defaultWorld w)

/-- The recursively constructed world satisfies every structural equation. -/
theorem runCandidate_equation (M : Model Value Exogenous)
    (u : Exogenous) (v : V) :
    runCandidate M u v = M.mechanisms v u (runCandidate M u) := by
  rw [runCandidate, WellFounded.fix_eq]
  apply M.only_parents_matter v u
  intro w hEdge
  have hEarlier : M.graph.topoOrder w < M.graph.topoOrder v :=
    M.graph.topoOrder_lt w v hEdge
  simp only [hEarlier, dite_true]

/-- The candidate world satisfies all structural equations. -/
theorem runCandidate_satisfies (M : Model Value Exogenous) (u : Exogenous) :
    M.Satisfies u (runCandidate M u) :=
  M.runCandidate_equation u

/-- Any solution of the structural equations equals the recursively constructed
candidate. -/
theorem solution_eq_runCandidate (M : Model Value Exogenous)
    (u : Exogenous) (x : World Value) (hx : M.Satisfies u x) :
    x = runCandidate M u := by
  funext v
  apply (measure fun w => M.graph.topoOrder w).wf.induction v
  intro current ih
  calc
    x current = M.mechanisms current u x := hx current
    _ = M.mechanisms current u (runCandidate M u) := by
      apply M.only_parents_matter current u
      intro parent hEdge
      exact ih parent (M.graph.topoOrder_lt parent current hEdge)
    _ = runCandidate M u current :=
      (M.runCandidate_equation u current).symm

/-- The unique run generated by an acyclic causal model. -/
noncomputable def run (M : Model Value Exogenous) (u : Exogenous) : World Value :=
  runCandidate M u

/-- **Unique evaluation.** Every model and exogenous state determine exactly
one world satisfying all structural equations. -/
theorem unique_evaluation (M : Model Value Exogenous) (u : Exogenous) :
    ∃! x : World Value, M.Satisfies u x := by
  refine ⟨M.run u, ?_, ?_⟩
  · exact M.runCandidate_satisfies u
  · intro x hx
    exact M.solution_eq_runCandidate u x hx

/-- Characterization of the run by the structural equations. -/
theorem eq_run_iff_satisfies (M : Model Value Exogenous)
    (u : Exogenous) (x : World Value) :
    x = M.run u ↔ M.Satisfies u x := by
  constructor
  · intro h
    subst x
    exact M.runCandidate_satisfies u
  · exact M.solution_eq_runCandidate u x

@[simp] theorem run_equation (M : Model Value Exogenous)
    (u : Exogenous) (v : V) :
    M.run u v = M.mechanisms v u (M.run u) :=
  M.runCandidate_equation u v

/-- Models with the same mechanism family have the same run, regardless of
which compatible supplied DAG they carry. -/
theorem run_eq_of_mechanisms_eq {M N : Model Value Exogenous}
    (hMechanisms : M.mechanisms = N.mechanisms) (u : Exogenous) :
    M.run u = N.run u := by
  apply N.solution_eq_runCandidate u (M.run u)
  intro v
  rw [← hMechanisms]
  exact M.run_equation u v

/-- The equations that characterize an intervened outcome directly in terms of
the original mechanisms and imposed values. -/
def SatisfiesIntervention (M : Model Value Exogenous)
    (ι : Intervention Value) (u : Exogenous) (x : World Value) : Prop :=
  ∀ v,
    match ι v with
    | some value => x v = value
    | none => x v = M.mechanisms v u x

/-- **Intervention equation.** A world is the intervened run exactly when it
satisfies the imposed constants at targets and the original equations
everywhere else. -/
theorem intervention_equation (M : Model Value Exogenous)
    (ι : Intervention Value) (u : Exogenous) (x : World Value) :
    x = (M.intervene ι).run u ↔ M.SatisfiesIntervention ι u x := by
  rw [(M.intervene ι).eq_run_iff_satisfies u x]
  constructor
  · intro h v
    cases hι : ι v <;>
      simpa [Satisfies, SatisfiesIntervention, intervene, replace, hι] using h v
  · intro h v
    cases hι : ι v <;>
      simpa [Satisfies, SatisfiesIntervention, intervene, replace, hι] using h v

end Model

end CausalCapabilities.DoSemantics
