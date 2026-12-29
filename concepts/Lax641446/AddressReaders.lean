import Lax641446.LineSampler
import Lax641446.ClauseTableWriters

/-!
---
title: Reading the public polynomial of the sampled address blocks
type: construction
---
The nine address blocks are a fixed subarray of the seed matrix.
Compose the interpolation algorithm with their entry readers on
the tape containing the formula and the seed.
-/
namespace Lax641446.AddressReaders
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.FormulaAddresses
open Lax641446.BlockLayout Lax641446.TowerComputedPencil Lax641446.BlockIndex
open Lax641446.ClauseInterpolation Lax641446.FieldLoops Lax641446.ArrayWriters Lax641446.SpanIndex
noncomputable section
open scoped Classical
variable {K : Type} [Field K] [Fintype K] {q s : ℕ} {e : Fin q ≃ K}

abbrev Bank (e : Fin q ≃ K) (s : ℕ) (F : Formula) := AddressBlocks (compute e s (width F))
def BankReads {α : Type} (c : α → BitString) (F : α → Formula) (B : ∀ x, Bank e s (F x)) :=
  ∀ i j, Cells e c (fun x => width (F x)) (fun x => width (F x))
    (fun x => table (B x i j))

axiom machine {K : Type} [Field K] [Fintype K] {q s : ℕ} {e : Fin q ≃ K}
    [CharP K 2] {α : Type} (c : α → BitString) (F : α → Formula)
    (src : Polytime c encodeFormula F) (A : ∀ x, Mat e s (F x)) (h : Entry c F A)
    (a : Pattern) :
    Polytime c (code e.symm) (fun x => publicTable (F x) (address (F x)) a
      (flatten _ (addressData _ (A x))))

end
end Lax641446.AddressReaders
