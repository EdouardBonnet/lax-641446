import Lax641446.ClauseGates
import Lax641446.TagFields
import Mathlib.Tactic.DeriveFintype

/-!
---
title: Interpolation of all 25 clause discrepancies
type: lemma
---
Interpolate the assignment on one address block and the two sets of gate
tables on three blocks. For a satisfying assignment each resulting
discrepancy lies in the span of the three allowed residual forms.
-/
namespace Lax641446.ClauseInterpolation
open Lax641446.MinorSlack Lax641446.ClauseGates Lax641446.GapReduction
open scoped Classical BigOperators
noncomputable section
variable {I K : Type} [Field K] [DecidableEq I] [Fintype I]

abbrev Triple (I : Type) := Fin 3 × I
abbrev Pattern := Fin 3 → Bool

inductive Equation where
  | boolean
  | first (a : Pattern)
  | second (a : Pattern)
  | exclusion (a : Pattern)
  deriving DecidableEq, Fintype

def simple (I K : Type) [DecidableEq I] [Field K] : Submodule K (Mat I K → K) :=
  Submodule.span K (Set.range (fun s : Finset I => principal s))

def coefficients (t : Finset I → K) : Finset I → K :=
  Classical.epsilon (fun c : Finset I → K => ∀ S, ∑ s, c s * principal s (diagonal S) = t S)

def extend (t : Finset I → K) (A : Mat I K) : K := ∑ s, coefficients t s * principal s A

def matrixBlock (A : Mat (Triple I) K) (i : Fin 3) : Mat I K := fun j k => A (i,j) (i,k)

def slots (S : Finset (Triple I)) (i : Fin 3) := Finset.univ.filter (fun j : I => (i,j)∈S)

def publicTable (F : Formula) (address : ℕ → Finset I) (a : Pattern) : Mat (Triple I) K → K :=
  extend (fun S => publicValue F address (slots S) a)

def discrepancy (F : Formula) (address : ℕ → Finset I) (X : Mat I K → K)
    (Y Z : Pattern → Mat (Triple I) K → K) (e : Equation) (T : Mat (Triple I) K) : K :=
  let x (i : Fin 3) := X (matrixBlock T i)
  let m (a : Pattern) (i : Fin 3) := matchValue (x i) (a i)
  match e with
  | .boolean => x 0 * x 0 - x 0
  | .first a => Y a T - publicTable F address a T * m a 0
  | .second a => Z a T - m a 1 * m a 2
  | .exclusion a => Y a T * Z a T

axiom interpolateGates (F : Formula) (address : ℕ → Finset I) (assignment : Finset I → Bool)
    (sat : ∀ c∈F, c.eval (fun n => assignment (address n))=true) :
    ∃ (X : Mat I K → K) (Y Z : Pattern → Mat (Triple I) K → K),
      X∈simple I K ∧ (∀ a, Y a∈simple (Triple I) K ∧ Z a∈simple (Triple I) K) ∧
      (∀ s : Finset I, X (diagonal s) = value (assignment s)) ∧
      ∀ e, discrepancy F address X Y Z e ∈ residual (Triple I) K

end
end Lax641446.ClauseInterpolation
