import Lax641446.SpanIndex

/-!
---
title: Numbering finite products of formula-dependent spaces
type: construction
---
A numbering has a polynomial-time size reader. Combine two
numberings by quotient and remainder, and number functions on
a fixed finite set by their digits in the input-dependent base.
-/
namespace Lax641446.FiniteIndex
open Lax641446.GapReduction Lax641446.MatrixEncoding
noncomputable section
open scoped Classical

structure Code (X : Formula → Type) where
  count : Formula → ℕ
  time : Polytime encodeFormula unary count
  num : ∀ F, X F ≃ Fin (count F)

variable {X Y : Formula → Type} {α I : Type}

def Reads (A : Code X) (c : α → BitString) (F : α → Formula) (u : ∀ x, X (F x)) :=
  Polytime c unary (fun x => (A.num (F x) (u x)).val)

def pair (A : Code X) (B : Code Y)
    (h : Polytime encodeFormula unary (fun F => A.count F * B.count F)) :
    Code (fun F => X F × Y F) where
  count F := A.count F * B.count F
  time := h
  num F := ((A.num F).prodCongr (B.num F)).trans finProdFinEquiv

def tuple [Fintype I] (A : Code X)
    (h : Polytime encodeFormula unary (fun F => A.count F ^ Fintype.card I)) :
    Code (fun F => I → X F) where
  count F := A.count F ^ Fintype.card I
  time := h
  num F := ((Fintype.equivFin I).arrowCongr (A.num F)).trans finFunctionFinEquiv

axiom two (A : Code X) (B : Code Y) :
    ∃ h, ∀ {α : Type} (c : α → BitString) (F : α → Formula), Polytime c encodeFormula F →
      ∀ u : ∀ x, X (F x) × Y (F x), Reads (pair A B h) c F u ↔
        Reads A c F (fun x => (u x).1) ∧ Reads B c F (fun x => (u x).2)

axiom many (I : Type) [Fintype I] (A : Code X) :
    ∃ h, ∀ {α : Type} (c : α → BitString) (F : α → Formula), Polytime c encodeFormula F →
      ∀ u : ∀ x, I → X (F x), Reads (tuple (I:=I) A h) c F u ↔
        ∀ i, Reads A c F (fun x => u x i)

end
end Lax641446.FiniteIndex
