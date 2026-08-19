import CausalCapabilities.DoSemantics.Locality
import Mathlib

/-!
# Paper examples

This file instantiates the abstract development with the paper's chain
`A → B → C` and verifies the outcome of `do(B = 7)`.
-/

set_option autoImplicit false

namespace CausalCapabilities.DoSemantics.Examples

open Causalean

inductive ChainNode
  | A | B | C
  deriving DecidableEq, Fintype

open ChainNode

abbrev ChainValue : ChainNode → Type := fun _ => ℝ

def chainEdge : ChainNode → ChainNode → Prop
  | A, B => True
  | B, C => True
  | _, _ => False

instance : DecidableRel chainEdge := fun w v => by
  cases w <;> cases v <;> unfold chainEdge <;> infer_instance

def chainRank : ChainNode → ℕ
  | A => 0
  | B => 1
  | C => 2

def chainGraph : Causalean.DAG ChainNode where
  edge := chainEdge
  decEdge := inferInstance
  acyclic := Causalean.DAG.acyclic_of_topoOrder (τ := chainRank) (by
    intro w v h
    cases w <;> cases v <;> simp_all [chainEdge, chainRank])

def chainMechanisms : MechanismFamily ChainValue (ℝ × ℝ)
  | A, u, _ => u.1
  | B, u, x => x A + u.2
  | C, _, x => 2 * x B

def chainModel : Model ChainValue (ℝ × ℝ) where
  graph := chainGraph
  mechanisms := chainMechanisms
  compatible := by
    intro w v hDepends
    rcases hDepends with ⟨u, x, y, hAgree, hDifferent⟩
    cases w <;> cases v <;>
      simp_all [AgreeExcept,
        chainGraph, chainEdge, chainMechanisms]

def doBSeven : Intervention ChainValue
  | B => some 7
  | _ => none

def intervenedChainWorld (u : ℝ × ℝ) : World ChainValue
  | A => u.1
  | B => 7
  | C => 14

/-- The paper's worked intervention has the unique outcome
`(A, B, C) = (u_A, 7, 14)`. -/
theorem doBSeven_run (u : ℝ × ℝ) :
    (chainModel.intervene doBSeven).run u = intervenedChainWorld u := by
  symm
  apply (chainModel.intervention_equation doBSeven u
    (intervenedChainWorld u)).2
  intro v
  cases v <;>
    norm_num [Model.SatisfiesIntervention, doBSeven, chainModel,
      intervenedChainWorld, chainMechanisms]

end CausalCapabilities.DoSemantics.Examples
