import Lax641446.TowerFormulaSize
import Lax641446.MatrixEncoding

/-!
---
title: Finite-alphabet machines for the pencil parameters
type: construction
---
Read the clause count in the self-delimiting header. Use bounded
binary conversion and integer logarithms to get the address width
and tower level. The expression and matrix size estimates give
polynomial limits for every variable exponentiation.
-/
namespace Lax641446.TowerParameterWriters
open Lax641446.GapReduction Lax641446.MatrixEncoding
open Lax641446.TowerMatrixSize Lax641446.TowerMatrixCode Lax641446.TowerGroundMatrix
open Lax641446.TowerFormulaSize Lax641446.TowerExpressionSize

def Reads (f : Formula → ℕ) := Polytime encodeFormula unary f

def atLevel (r : ℕ) (f : ℕ → ℕ) (F : Formula) :=
  f (Nat.clog r (FormulaAddresses.width F))

axiom header : Reads List.length ∧ Reads FormulaAddresses.width

axiom parameters (r q : ℕ) (hr : 2≤r) :
    Reads (atLevel r id) ∧ Reads (atLevel r (fun n => r^n)) ∧
    Reads (atLevel r (bound r)) ∧ Reads (atLevel r (dimension r)) ∧
    Reads (atLevel r (fun n => steps r n q)) ∧ Reads (atLevel r (fun n => q^(steps r n q))) ∧
    Reads (atLevel r (fun n => 2^(charge r q*r^n))) ∧
    Reads (atLevel r (fun n => columnHeight r n q)) ∧
    Reads (atLevel r (fun n => rowCount r n q)) ∧ Reads (atLevel r (cost r q))

end Lax641446.TowerParameterWriters
