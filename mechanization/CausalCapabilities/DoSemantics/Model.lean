import CausalCapabilities.DoSemantics.Correspondence
import CausalCapabilities.Intervention

/-!
# Compatible and exact causal models

This file relates the actual dependency graph extracted from mechanisms to a
DAG supplied as part of a causal model.  Its main theorem is the paper's exact
characterization of when the two post-intervention graphs agree.
-/

set_option autoImplicit false

namespace CausalCapabilities.DoSemantics

open Causalean

universe uV uValue uExogenous

variable {V : Type uV} [DecidableEq V] [Fintype V]
variable {Value : V → Type uValue}
variable {Exogenous : Type uExogenous}

/-- A deterministic acyclic structural causal model.  The supplied DAG may
contain arrows that its mechanisms do not actually use. -/
structure Model (Value : V → Type uValue) (Exogenous : Type uExogenous) where
  graph : Causalean.DAG V
  mechanisms : MechanismFamily Value Exogenous
  compatible : ∀ w v, dependencyGraph mechanisms w v → graph.edge w v

namespace Model

/-- Models are determined by their graph and mechanism fields; compatibility
proofs carry no additional data. -/
@[ext] theorem ext {M N : Model Value Exogenous}
    (hGraph : M.graph = N.graph)
    (hMechanisms : M.mechanisms = N.mechanisms) : M = N := by
  cases M with
  | mk graphM mechanismsM compatibleM =>
      cases N with
      | mk graphN mechanismsN compatibleN =>
          simp_all only

/-- A model is exact when its supplied arrows are precisely its actual
mechanism dependencies. -/
def Exact (M : Model Value Exogenous) : Prop :=
  ∀ w v, M.graph.edge w v ↔ dependencyGraph M.mechanisms w v

/-- Every extra supplied arrow enters a target of `ι`.  These are exactly the
extra arrows that graph surgery will remove. -/
def ExtraArrowsEnterTargets (M : Model Value Exogenous)
    (ι : Intervention Value) : Prop :=
  ∀ w v, M.graph.edge w v →
    ¬dependencyGraph M.mechanisms w v → ι.Targets v

/-- The empty intervention. -/
def emptyIntervention : Intervention Value := fun _ => none

omit [DecidableEq V] [Fintype V] in
@[simp] theorem emptyIntervention_not_targets (v : V) :
    ¬(emptyIntervention (Value := Value)).Targets v := by
  simp [emptyIntervention, Intervention.Targets]

omit [DecidableEq V] in
@[simp] theorem emptyIntervention_targetSet :
    (emptyIntervention (Value := Value)).targetSet = ∅ := by
  classical
  ext v
  simp

/-- Perform graph surgery and constant mechanism replacement together. -/
noncomputable def intervene (M : Model Value Exogenous)
    (ι : Intervention Value) : Model Value Exogenous where
  graph := CausalCapabilities.DAG.intervene M.graph ι.targetSet
  mechanisms := replace M.mechanisms ι
  compatible := by
    intro w v h
    have hParts := (dependsOn_replace_iff M.mechanisms ι w v).mp h
    apply (CausalCapabilities.DAG.intervene_edge M.graph ι.targetSet w v).2
    exact ⟨M.compatible w v hParts.1, by simpa using hParts.2⟩

/-- After intervention, the replaced mechanisms remain compatible with the
surgically modified supplied graph. -/
theorem dependencyGraph_replace_subgraph (M : Model Value Exogenous)
    (ι : Intervention Value) (w v : V) :
    dependencyGraph (replace M.mechanisms ι) w v →
      (CausalCapabilities.DAG.intervene M.graph ι.targetSet).edge w v :=
  (M.intervene ι).compatible w v

/-- Agreement with the supplied graph holds exactly when surgery removes every
supplied arrow that is absent from the actual dependency graph. -/
theorem dependencyGraph_replace_eq_intervene_iff
    (M : Model Value Exogenous) (ι : Intervention Value) :
    dependencyGraph (replace M.mechanisms ι) =
        (CausalCapabilities.DAG.intervene M.graph ι.targetSet).edge ↔
      M.ExtraArrowsEnterTargets ι := by
  constructor
  · intro hEq w v hG hNotDep
    by_contra hNotTarget
    have hSurvives :
        (CausalCapabilities.DAG.intervene M.graph ι.targetSet).edge w v := by
      apply (CausalCapabilities.DAG.intervene_edge M.graph ι.targetSet w v).2
      exact ⟨hG, by simpa using hNotTarget⟩
    have hReplaced : dependencyGraph (replace M.mechanisms ι) w v := by
      rw [hEq]
      exact hSurvives
    exact hNotDep ((dependsOn_replace_iff M.mechanisms ι w v).mp hReplaced).1
  · intro hExtra
    funext w v
    apply propext
    constructor
    · exact M.dependencyGraph_replace_subgraph ι w v
    · intro hSurgery
      have hParts :=
        (CausalCapabilities.DAG.intervene_edge M.graph ι.targetSet w v).mp hSurgery
      have hNotTarget : ¬ι.Targets v := by simpa using hParts.2
      have hDep : dependencyGraph M.mechanisms w v := by
        by_contra hNotDep
        exact hNotTarget (hExtra w v hParts.1 hNotDep)
      exact (dependsOn_replace_iff M.mechanisms ι w v).2 ⟨hDep, hNotTarget⟩

/-- Exact models agree with their actual dependency graph after every
intervention. -/
theorem dependencyGraph_replace_eq_intervene_of_exact
    (M : Model Value Exogenous) (hExact : M.Exact)
    (ι : Intervention Value) :
    dependencyGraph (replace M.mechanisms ι) =
      (CausalCapabilities.DAG.intervene M.graph ι.targetSet).edge := by
  apply (M.dependencyGraph_replace_eq_intervene_iff ι).2
  intro w v hG hNotDep
  exact False.elim (hNotDep ((hExact w v).mp hG))

/-- Uniform post-intervention agreement is equivalent to exactness of the
starting model. -/
theorem all_interventions_agree_iff_exact (M : Model Value Exogenous) :
    (∀ ι : Intervention Value,
      dependencyGraph (replace M.mechanisms ι) =
        (CausalCapabilities.DAG.intervene M.graph ι.targetSet).edge) ↔
      M.Exact := by
  constructor
  · intro hAll w v
    constructor
    · intro hG
      have hEq := hAll (emptyIntervention (Value := Value))
      have hEdge :
          (CausalCapabilities.DAG.intervene M.graph
            (emptyIntervention (Value := Value)).targetSet).edge w v := by
        simpa using hG
      have hDepEmpty :
          dependencyGraph
            (replace M.mechanisms (emptyIntervention (Value := Value))) w v := by
        rw [hEq]
        exact hEdge
      simpa [dependencyGraph, replace, emptyIntervention] using hDepEmpty
    · exact M.compatible w v
  · intro hExact ι
    exact M.dependencyGraph_replace_eq_intervene_of_exact hExact ι

end Model

end CausalCapabilities.DoSemantics
