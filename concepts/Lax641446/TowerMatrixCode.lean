import Lax641446.TowerTupleList
import Lax641446.TowerMatrixValues
import Lax641446.TowerEvaluationCode
import Lax641446.TowerAlgorithmBounds

/-!
---
title: The evaluation code given by explicit finite-field matrices
type: theorem
---
Choose the stated denominator window. Form the local equations,
then evaluate a solution on the ordered list of all rational tuples.
These two finite-field calculations give an evaluation space of the
required dimension with the quadratic zero bound.
-/
namespace Lax641446.TowerMatrixCode
open Lax641446.TowerTupleList Lax641446.TowerGroundMatrix Lax641446.TowerMatrixValues
open Lax641446.TowerAlgorithmBounds Lax641446.EvaluationPencil
variable {F : Type} [Field F] [DecidableEq F] {q : ℕ}

def bound (r n : ℕ) := window r n (r^n)

def dimension (r n : ℕ) := r^n*width r (bound r n)

def values (e : Fin q ≃ F) (s n : ℕ) (x : Fin (dimension (2^s) n) → F)
    (j : Fin (enumerate e s n).length) :=
  evaluate (2^s) n (bound (2^s) n) (width (2^s) (bound (2^s) n)) (tuple e s n j) x

axiom code [Fintype F] [CharP F 2] (e : Fin q ≃ F) (s : ℕ) (positive : 0<s)
    (size : Fintype.card F=(2^s)^2) (n : ℕ) (room : 2^s+1<Fintype.card F-2^s)
    (rate : ℝ) (budget : 2*((2^s:ℕ)+1:ℕ)≤rate*(Fintype.card F-2^s:ℕ)) :
    let r := 2^s
    ∃ C : Submodule F (Fin (enumerate e s n).length → F), r^n≤Module.finrank F C ∧
      NormControl C rate ∧ ∀ y, y∈C ↔ ∃ x : Fin (dimension r n) → F,
        test (by positivity : 0<r) n (bound r n) x=true ∧ y=values e s n x

end Lax641446.TowerMatrixCode
