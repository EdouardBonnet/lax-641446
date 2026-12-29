import Lax641446.FiniteIndex

/-!
---
title: Numbering block matrices and masked oracle positions
type: construction
---
Use the same numbering of the computed span at every pair of
block coordinates. Number the matrix of blocks as a fixed tuple
of fixed tuples. The last factor of a bit position is a nonzero
field mask.
-/
namespace Lax641446.BlockIndex
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.FiniteIndex
open Lax641446.FormulaAddresses Lax641446.TowerComputedPencil Lax641446.SpanIndex
open Lax641446.ArrayWriters Lax641446.BlockLayout
noncomputable section
variable {K : Type} [Field K] [DecidableEq K] {q : ℕ}

abbrev Mat (e : Fin q ≃ K) (s : ℕ) (F : Formula) := G (compute e s (width F))

def Entry {e : Fin q ≃ K} {s : ℕ} {α : Type} (c : α → BitString) (F : α → Formula)
    (A : ∀ x, Mat e s (F x)) :=
  ∀ i j, Cells e c (fun x => width (F x)) (fun x => width (F x))
    (fun x => table (A x i j))

structure Numbering (e : Fin q ≃ K) (s : ℕ) where
  base : Code (Mat e s)
  position : Code (fun F => Mat e s F × Kˣ)
  read : ∀ {α : Type} (c : α → BitString) (F : α → Formula),
    Polytime c encodeFormula F → ∀ A : ∀ x, Mat e s (F x), Reads base c F A ↔ Entry c F A
  mask : ∀ {α : Type} (c : α → BitString) (F : α → Formula),
    Polytime c encodeFormula F → ∀ (A : ∀ x, Mat e s (F x)) (m : Kˣ),
      Entry c F A → Reads position c F (fun x => (A x,m))

axiom build {K : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (s : ℕ) (pos : 0<s) (size : q=(2^s)^2)
    (room : 2^s+1<q-2^s) : Nonempty (Numbering e s)

end
end Lax641446.BlockIndex
