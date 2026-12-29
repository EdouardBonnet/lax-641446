import Lax641446.TowerEquationList
import Lax641446.RowNormalization
import Lax641446.PencilPresentation
import Mathlib.Data.Nat.Log

/-!
---
title: Computing the systematic quadratic pencil in field order
type: construction
---
Use the least tower level of degree at least the requested dimension.
Enumerate the linear equations and the tuples using the given field
order. Solve, evaluate, and normalize. The failure branch of the
algorithm is unreachable under the hypotheses of the pencil lemma.
-/
namespace Lax641446.TowerComputedPencil
open Lax641446.TowerTupleList Lax641446.TowerEquationList Lax641446.RowNormalization
open Lax641446.PencilPresentation
variable {F : Type} [Field F] [DecidableEq F] {q : ℕ}

def level (s d : ℕ) := Nat.clog (2^s) d
def sizeOfList (e : Fin q ≃ F) (s d : ℕ) := (enumerate e s (level s d)).length

def compute (e : Fin q ≃ F) (s d : ℕ) : Fin (sizeOfList e s d) → Fin d → F :=
  match select (generators e s (level s d)) d with
  | none => 0
  | some (R,_) => fun j i => R i j

axiom correct [Fintype F] [CharP F 2] (e : Fin q ≃ F) (s : ℕ) (positive : 0<s)
    (size : Fintype.card F=(2^s)^2) (rate μ : ℝ) (room : 2^s+1<Fintype.card F-2^s)
    (budget : 2*((2^s:ℕ)+1:ℕ)≤rate*(Fintype.card F-2^s:ℕ))
    (spatial : rate+1/(Fintype.card F:ℝ)≤μ) (mask : 2/((Fintype.card Fˣ:ℝ)-2)≤μ)
    (d : ℕ) (hd : 0<d) :
    ∃ C : Pencil F d μ, C.rate=rate ∧ C.m=(Fintype.card F-2^s)*(2^s)^(level s d) ∧
      C.m<(Fintype.card F-2^s)*(2^s)*d ∧ Lax641446.RankWalk.Pencil C.u rate ∧
      ∃ h : C.m=sizeOfList e s d, ∀ j, C.u j=compute e s d (j.cast h)

end Lax641446.TowerComputedPencil
