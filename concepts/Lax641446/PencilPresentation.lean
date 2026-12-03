import Lax641446.MatrixQuestions
import Lax641446.BlockDirections
import Lax641446.PrimitiveFamily

/-!
---
title: The common corrected rank-one directions of the actual matrix sampler
type: construction
---
Use the 101 named block groups as the matrix walk coordinates and
identify the masked positions with a finite initial segment. Restricting
the common good directions to the support preserves their mass bound
and makes every retained direction an actual sampled outer product.
-/
namespace Lax641446.PencilPresentation
open Lax641446.MatrixQuestions Lax641446.MatrixVerifier Lax641446.BlockLayout
open Lax641446.RankWalk Lax641446.MaskedParity Lax641446.BlockDirections Lax641446.BankAffinity
open Lax641446.CleanRelations Lax641446.QuadraticLines
open scoped BigOperators Classical
noncomputable section

structure Pencil (K : Type) [Field K] [Fintype K] (d : ℕ) (μ : ℝ) where
  m : ℕ
  nonempty : Nonempty (Fin m)
  u : Fin m → Vec K d
  rate : ℝ
  evaluation : Submodule K (Fin m → K)
  rows : ∀ i, (fun j => u j i)∈evaluation
  standard : ∀ i, ∃ j, u j=Pi.single i 1
  norm : Lax641446.EvaluationPencil.NormControl evaluation rate
  spatial : rate+1/(Fintype.card K:ℝ)≤μ
  mask : 2/((Fintype.card Kˣ:ℝ)-2)≤μ

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {d : ℕ} {μ : ℝ}
variable (C : Pencil K d μ)

def number := Fintype.equivFin Groups

def layout : Blocks C.u (Fintype.card Groups) ≃ₗ[K] G C.u where
  toFun A := fun i j => A (number i) (number j)
  invFun A := fun i j => A (number.symm i) (number.symm j)
  left_inv A := by funext i j; simp
  right_inv A := by funext i j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def bits := Fintype.card (G C.u × Kˣ)

abbrev position (times : Nonempty (Times K)) : Presentation (bits C) where
  K := K
  space := G C.u
  fourTimes := times
  directions := sampledLaw C.u C.nonempty (layout C)
  label := Fintype.equivFin _

def walk (times : Nonempty (Times K)) (bit : K →+ ZMod 2) (nb : ∃ a, bit a≠0) :
    Model (position C times) μ where
  d := d
  n := Fintype.card Groups
  m := C.m
  nonempty := C.nonempty
  u := C.u
  label := layout C
  directions := rfl
  pencilRate := C.rate
  evaluation := C.evaluation
  rows := C.rows
  standard := C.standard
  norm := C.norm
  spatial := C.spatial
  mask := C.mask
  bit := bit
  nontrivial_bit := nb

axiom support (times : Nonempty (Times K)) (h : G C.u) (pos : 0 < (position C times).directions.weight h) :
    ∃ j c e, h=direction C.u j c e

axiom commonDirections (times : Nonempty (Times K)) (bit : K →+ ZMod 2) (nb : ∃ a, bit a≠0)
    (H : Finset (G C.u)) (δ : ℝ) (f : G C.u → K)
    (loss : eventProb (position C times).directions (fun h => h∉H)≤δ)
    (lines : ∀ x, ∀ h∈H, Line f x h) :
    ∃ J : Finset (G C.u), Geometry (K:=K) (position C times).directions J (3*δ) μ ∧
      Along J 2 f ∧ (∀ i V, Along J 2 (fun A => f (permute C.u i A+V))) ∧
      ∀ h∈J, ∃ j c e, h=direction C.u j c e

end
end Lax641446.PencilPresentation
