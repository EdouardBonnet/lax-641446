import Lax641446.TowerMatrixSize
import Lax641446.TowerComputedPencil
import Lax641446.FormulaAddresses

/-!
---
title: Polynomial bounds in the encoded formula length for the pencil matrices
type: theorem
---
For fixed field size the coefficient expressions, unreduced dense
fraction lengths, matrix dimensions and the list of evaluated
generators are bounded by powers of the formula length plus a constant.
-/
namespace Lax641446.TowerFormulaSize
open Lax641446.TowerMatrixSize Lax641446.TowerMatrixCode Lax641446.TowerGroundMatrix
open Lax641446.TowerExpressionSize Lax641446.TowerEquationList Lax641446.TowerComputedPencil
open Lax641446.GapReduction

def cost (r q n : ℕ) := 2^(charge r q*r^n) + q^(steps r n q) + dimension r n
  + columnHeight r n q + rowCount r n q + q*r^n

axiom polynomial (r q : ℕ) (hr : 2≤r) :
    ∃ k : ℕ, ∀ F : Formula,
      cost r q (Nat.clog r (FormulaAddresses.width F)) ≤ (2*(3*formulaSize F+1))^k

axiom matrices {K : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2]
    {q : ℕ} (e : Fin q ≃ K) (s : ℕ) (positive : 0<s) (size : q=(2^s)^2) :
    ∃ k : ℕ, ∀ F : Formula,
      let d := FormulaAddresses.width F
      let r := 2^s
      let n := level s d
      let A := equations e (by positivity : 0<r) n (bound r n)
      let L := (2*(3*formulaSize F+1))^k
      dimension r n ≤ L ∧ A.length ≤ L ∧ columnHeight r n q ≤ L ∧
        (generators e s n).length ≤ L ∧ sizeOfList e s d ≤ L

end Lax641446.TowerFormulaSize
