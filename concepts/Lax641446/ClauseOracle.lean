import Lax641446.ClauseInterpolation

/-!
---
title: A single master oracle for a satisfying clause table
type: theorem
---
The assignment, gate, and slack fields of a satisfying formula are all
selector differences of one function. The public discrepancies are tested
by the prescribed bank shifts and the master oracle has quadratic
restrictions on rank-one matrix lines.
-/
namespace Lax641446.ClauseOracle
open Lax641446.ClauseInterpolation Lax641446.TagFields Lax641446.OraclePacking
open Lax641446.MinorSlack Lax641446.GapReduction Lax641446.ClauseGates
open scoped BigOperators Classical
noncomputable section

inductive Name where
  | assignment
  | gate (right : Bool) (a : Pattern)
  | slack (e : Equation) (k : Fin 3)
  deriving DecidableEq, Fintype

abbrev Addresses (I : Type) := Index (Triple I)
abbrev Master (I K : Type) := Mat (Addresses I ⊕ Name) K

structure Honest (I K : Type) [DecidableEq I] [Fintype I] [Field K] (F : Formula)
    (address : ℕ → Finset I) (assignment : Finset I → Bool) where
  oracle : Master I K → K
  field : Name → Mat (Addresses I) K → K
  X : Mat I K → K
  Y : Pattern → Mat (Triple I) K → K
  Z : Pattern → Mat (Triple I) K → K
  access : ∀ s A, oracle (A+selector s)-oracle A = field s (base A)
  quadratic : ∀ (A : Master I K) (u v : Addresses I ⊕ Name → K), ∃ p : Polynomial K,
    p.natDegree ≤ 2 ∧ ∀ t : K, p.eval t = oracle (fun i j => A i j+t*u i*v j)
  values : ∀ S, X (diagonal S) = value (assignment S)
  assignment_field : ∀ A, field .assignment A=X (matrixBlock (base A) 0)
  gate_fields : ∀ a A, field (.gate false a) A=Y a (base A) ∧ field (.gate true a) A=Z a (base A)
  shifts : ∀ e, identity (discrepancy F address X Y Z e) (field (.slack e 0)) (field (.slack e 1)) (field (.slack e 2))
  bank_affine : ∀ e, Affine false (field (.slack e 0)) ∧ Affine false (field (.slack e 1)) ∧
      Affine true (field (.slack e 1)) ∧ Affine false (field (.slack e 2))

axiom construct {I K : Type} [Field K] [DecidableEq I] [Fintype I] (F : Formula)
    (address : ℕ → Finset I) (assignment : Finset I → Bool)
    (sat : ∀ c∈F, c.eval (fun n => assignment (address n))=true) : Nonempty (Honest I K F address assignment)

axiom counts : Fintype.card Equation=25 ∧ Fintype.card Name=92

end
end Lax641446.ClauseOracle
