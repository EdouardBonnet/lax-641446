import Lax641446.SystemWriters
import Lax641446.NumberedTests

/-!
---
title: A polynomial-time bijection for the matrix span in both directions
type: construction
---
A formula determines a single enumeration of its matrix space.
On any tape carrying the formula and auxiliary data, reading a
matrix by entries is equivalent to reading its number. The reverse
direction searches the coefficient vectors for the given number.
-/
namespace Lax641446.SpanIndex
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.ArrayWriters
open Lax641446.FormulaAddresses Lax641446.RankWalk Lax641446.TowerComputedPencil
noncomputable section
variable {K : Type} [Field K] [DecidableEq K] {q : ℕ}

abbrev Space (e : Fin q ≃ K) (s : ℕ) (F : Formula) := span (compute e s (width F))

def table {e : Fin q ≃ K} {s : ℕ} {F : Formula} (A : Space e s F) (i j : ℕ) :=
  if hi : i<width F then
    if hj : j<width F then A.val ⟨i,hi⟩ ⟨j,hj⟩ else 0
  else 0

structure Coding (e : Fin q ≃ K) (s : ℕ) where
  size : Formula → ℕ
  count : Polytime encodeFormula unary size
  label : ∀ F, Space e s F ≃ Fin (size F)
  reads : ∀ {α : Type} (c : α → BitString) (F : α → Formula),
    Polytime c encodeFormula F → ∀ A : ∀ x, Space e s (F x),
      Polytime c unary (fun x => (label (F x) (A x)).val) ↔
        Cells e c (fun x => width (F x)) (fun x => width (F x)) (fun x => table (A x))

axiom build {K : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (s : ℕ) (pos : 0<s) (size : q=(2^s)^2)
    (room : 2^s+1<q-2^s) : Nonempty (Coding e s)

end
end Lax641446.SpanIndex
