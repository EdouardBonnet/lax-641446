import Lax641446.UniformPrograms
import Lax641446.NumberedTests

/-!
---
title: Common formula tests using the computed pencil
type: construction
---
Use the computed columns and the numbering of the masked positions
literally in the test system. This keeps the query addresses accessible
to the polynomial-time readers while retaining the pencil bounds.
-/
namespace Lax641446.ComputedTests
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.FormulaAddresses
open Lax641446.TowerComputedPencil Lax641446.PencilPresentation Lax641446.MaskedParity
open Lax641446.NumberedTests Lax641446.BlockIndex Lax641446.BlockLayout
noncomputable section
open scoped Classical

variable {K : Type} [Field K] [Fintype K] {q s : ℕ} {e : Fin q ≃ K}
  {μ : ℝ}

structure Data (e : Fin q ≃ K) (s : ℕ) (μ : ℝ) where
  pos : 0<s
  size : q=(2^s)^2
  room : 2^s+1<q-2^s
  index : Numbering e s
  times : Nonempty (Times K)
  bit : K →+ ZMod 2
  nb : ∃ a, bit a≠0
  rate : ℝ
  spatial : rate+1/(Fintype.card K:ℝ)≤μ
  mask : 2/((Fintype.card Kˣ:ℝ)-2)≤μ
  nonempty : ∀ F, Nonempty (Fin (sizeOfList e s (width F)))
  evaluation : ∀ F, Submodule K (Fin (sizeOfList e s (width F)) → K)
  rows : ∀ F i, (fun j => compute e s (width F) j i) ∈ evaluation F
  standard : ∀ F i, ∃ j, compute e s (width F) j=Pi.single i 1
  norm : ∀ F, Lax641446.EvaluationPencil.NormControl (evaluation F) rate

variable (D : Data e s μ) (F : Formula)

def pencil : Pencil K (width F) μ :=
  ⟨_,D.nonempty F,compute e s (width F),D.rate,D.evaluation F,D.rows F,D.standard F,D.norm F,
    D.spatial,D.mask⟩

set_option maxHeartbeats 250000 in
def labels : G (pencil D F).u × Kˣ ≃ Fin (bits (pencil D F)) :=
  (D.index.position.num F).trans (finCongr
    (((Fintype.card_congr (D.index.position.num F)).trans (Fintype.card_fin _)).symm))

abbrev present [CharP K 2] := Lax641446.NumberedTests.positions F (pencil D F) D.times (labels D F)

axiom build {K : Type} [Field K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (s : ℕ) (pos : 0<s) (size : Fintype.card K=(2^s)^2) (rate μ : ℝ)
    (room : 2^s+1<Fintype.card K-2^s) (budget : 2*((2^s:ℕ)+1:ℕ)≤rate*(Fintype.card K-2^s:ℕ))
    (spatial : rate+1/(Fintype.card K:ℝ)≤μ) (mask : 2/((Fintype.card Kˣ:ℝ)-2)≤μ)
    (times : Nonempty (Times K)) (bit : K →+ ZMod 2) (nb : ∃ a, bit a≠0) :
    Nonempty (Data e s μ)

end
end Lax641446.ComputedTests
