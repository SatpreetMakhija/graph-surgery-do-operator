import Causalean.Graph.MarkovEquiv.Defs

/-!
# Hard intervention as graph surgery

This file defines a simultaneous hard intervention on a finite DAG by deleting every
edge whose target belongs to the intervention set.  It proves the scoped-effect algebra
used by the source calculus: repeated intervention is idempotent, interventions commute,
and nested scopes combine by set union.
-/

namespace CausalCapabilities

open Causalean

variable {V : Type*} [DecidableEq V] [Fintype V]

namespace DAG

/-- Delete every edge entering a vertex in `S`. -/
def intervene (G : Causalean.DAG V) (S : Finset V) : Causalean.DAG V where
  edge u v := G.edge u v ∧ v ∉ S
  decEdge := inferInstance
  acyclic := by
    intro v cycle
    have strip : ∀ {a b},
        Relation.TransGen (fun x y => G.edge x y ∧ y ∉ S) a b →
          Relation.TransGen G.edge a b := by
      intro a b path
      induction path with
      | single edge => exact Relation.TransGen.single edge.1
      | tail path edge ih => exact ih.tail edge.1
    exact G.acyclic v (strip cycle)

/-- The edge-survival equation for simultaneous hard intervention. -/
@[simp] theorem intervene_edge (G : Causalean.DAG V) (S : Finset V) (u v : V) :
    (intervene G S).edge u v ↔ G.edge u v ∧ v ∉ S :=
  Iff.rfl

/-- A DAG is determined by its edge relation. -/
theorem ext_edge {G H : Causalean.DAG V} (h : ∀ u v, G.edge u v ↔ H.edge u v) : G = H := by
  cases G with
  | mk edgeG decG acyclicG =>
    cases H with
    | mk edgeH decH acyclicH =>
      simp_all only
      have : edgeG = edgeH := by
        funext u v
        exact propext (h u v)
      subst edgeH
      have : decG = decH := Subsingleton.elim _ _
      subst decH
      rfl

/-- Intervening on no vertices is the identity. -/
@[simp] theorem intervene_empty (G : Causalean.DAG V) :
    intervene G ∅ = G := by
  apply ext_edge
  simp

/-- Repeating the same hard intervention has no additional effect. -/
@[simp] theorem intervene_idem (G : Causalean.DAG V) (S : Finset V) :
    intervene (intervene G S) S = intervene G S := by
  apply ext_edge
  simp

/-- Nested hard-intervention scopes combine by target union. -/
theorem intervene_union (G : Causalean.DAG V) (S T : Finset V) :
    intervene (intervene G S) T = intervene G (S ∪ T) := by
  apply ext_edge
  simp [and_assoc, and_left_comm, and_comm]

/-- Hard-intervention scopes commute. -/
theorem intervene_comm (G : Causalean.DAG V) (S T : Finset V) :
    intervene (intervene G S) T = intervene (intervene G T) S := by
  rw [intervene_union, intervene_union, Finset.union_comm]

/-- An intervention cannot create a new undirected adjacency. -/
theorem intervene_uAdj_imp (G : Causalean.DAG V) (S : Finset V) {u v : V}
    (h : (intervene G S).UAdj u v) : G.UAdj u v := by
  rcases h with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

/-- An adjacency survives exactly when its actual arrowhead is not targeted. -/
theorem intervene_uAdj_iff (G : Causalean.DAG V) (S : Finset V) {u v : V} :
    (intervene G S).UAdj u v ↔
      (G.edge u v ∧ v ∉ S) ∨ (G.edge v u ∧ u ∉ S) := by
  rfl

end DAG

end CausalCapabilities
