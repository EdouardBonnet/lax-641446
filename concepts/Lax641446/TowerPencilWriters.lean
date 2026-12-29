import Lax641446.NormalizationWriters
import Lax641446.TowerValueWriters

/-!
---
title: Converting a reader for the tower equations into a pencil reader
type: construction
---
Run elimination on the ordered equations. Multiply the resulting
array by the evaluation matrix and put the result in systematic
form. The dimension theorem guarantees that the required number of
pivots is available for every encoded formula.
-/
namespace Lax641446.TowerPencilWriters
open Lax641446.GapReduction Lax641446.SpanWriters Lax641446.FormulaAddresses
open Lax641446.TowerComputedPencil Lax641446.TowerMatrixCode Lax641446.MatrixEncoding
open Lax641446.EliminationWriters

def System {K : Type} [Field K] [DecidableEq K] {q : ℕ} (e : Fin q ≃ K) (s : ℕ) :=
  ∃ (k : BitString → ℕ) (A : Table K), Polytime id unary k ∧ Reads e A ∧ ∀ F,
    let n := level s (width F)
    rows (k (encodeFormula F)) (dimension (2^s) n) (A (encodeFormula F)) =
      Lax641446.TowerEquationList.equations e (by positivity : 0<2^s) n (bound (2^s) n)

def Pencil {K : Type} [Field K] [DecidableEq K] {q : ℕ} (e : Fin q ≃ K) (s : ℕ) :=
  ∃ p : Table K, Reads e p ∧ ∀ F (t : Fin (sizeOfList e s (width F))) (i : Fin (width F)),
    p (encodeFormula F) t i=compute e s (width F) t i

axiom compile {K : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (s : ℕ) (pos : 0<s) (size : q=(2^s)^2)
    (room : 2^s+1<q-2^s) (system : System e s) : Pencil e s

end Lax641446.TowerPencilWriters
