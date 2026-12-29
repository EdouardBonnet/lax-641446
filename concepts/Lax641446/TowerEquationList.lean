import Lax641446.TowerMatrixCode
import Lax641446.RowElimination

/-!
---
title: Generators of the evaluation code by elimination
type: construction
---
Order the equations by place, monomial and exponent. Solve this
list of homogeneous equations and evaluate the resulting generators
at the ordered rational tuples.
-/
namespace Lax641446.TowerEquationList
open Lax641446.RowElimination Lax641446.TowerMatrixCode Lax641446.TowerGroundMatrix
open Lax641446.TowerNegativeRows Lax641446.TowerTupleList Lax641446.EvaluationPencil
variable {F : Type} [Field F] [DecidableEq F] {q r : ℕ}

def places (e : Fin q ≃ F) (r : ℕ) :=
  none :: (((List.ofFn e).filter (fun a => decide (a^r=a))).map some)

def rows (pos : 0<r) (n q H : ℕ) (u : Option F) (k : Fin (r^n)) :
    List (Row F (r^n*width r H)) :=
  let a := columns pos q H (width r H) u (finFunctionFinEquiv.symm k)
  let h := allowance r n + pole r u*q^(steps r n q)
  List.ofFn fun i : Fin (count a h) => tabulate (entry a i)

def equations (e : Fin q ≃ F) (pos : 0<r) (n H : ℕ) :=
  (places e r).flatMap fun u => (List.finRange (r^n)).flatMap (rows pos n q H u)

def generators (e : Fin q ≃ F) (s n : ℕ) :=
  let A := equations e (by positivity : 0<2^s) n (bound (2^s) n)
  (solve A).map fun v => tabulate (values e s n v)

axiom system [Fintype F] (e : Fin q ≃ F) (pos : 0<r) (n H : ℕ) (x : Row F (r^n*width r H)) :
    x ∈ space (solve (equations e pos n H)) ↔ test pos n H x=true

axiom span_bound [Fintype F] [CharP F 2] (e : Fin q ≃ F) (s : ℕ) (positive : 0<s)
    (size : Fintype.card F=(2^s)^2) (n : ℕ) (room : 2^s+1<Fintype.card F-2^s)
    (rate : ℝ) (budget : 2*((2^s:ℕ)+1:ℕ)≤rate*(Fintype.card F-2^s:ℕ)) :
    let C := space (generators e s n)
    (generators e s n).length=dimension (2^s) n ∧
      (2^s)^n ≤ Module.finrank F C ∧ NormControl C rate

end Lax641446.TowerEquationList
