import Lax641446.BlockIndex
import Lax641446Proofs.FiniteIndex

namespace Lax641446Proofs.BlockIndex
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.FiniteIndex
open Lax641446.FormulaAddresses Lax641446.TowerComputedPencil Lax641446.SpanIndex
open Lax641446.ArrayWriters Lax641446.BlockLayout Lax641446.BlockIndex
open Lax641446Proofs.ArrayWriters
noncomputable section
open scoped Classical

def fixed (I : Type) [Fintype I] : Code (fun _ => I) where
  count _ := Fintype.card I
  time := (Small.const _).machine
  num _ := Fintype.equivFin I

/--
---
conclusion: Lax641446.BlockIndex.build
---
The span numbering has entry readers in both directions on
every tape carrying a formula. Apply the fixed tuple construction
to the columns and then the rows. A product with the fixed finite
mask group gives a bijection on all masked positions.
-/
theorem build {K : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (s : ℕ) (pos : 0<s) (size : q=(2^s)^2)
    (room : 2^s+1<q-2^s) : Nonempty (Numbering e s) := by
  obtain ⟨S⟩ := Lax641446.SpanIndex.build e s pos size room
  let C : Code (fun F => Space e s F) := ⟨S.size,S.count,S.label⟩
  obtain ⟨hc,cols⟩ := Lax641446.FiniteIndex.many Groups C
  let V := tuple (I:=Groups) C hc
  obtain ⟨hv,rows⟩ := Lax641446.FiniteIndex.many Groups V
  let B : Code (Mat e s) := tuple (I:=Groups) V hv
  obtain ⟨hm,mask⟩ := Lax641446.FiniteIndex.two B (fixed Kˣ)
  have read {α : Type} (c : α → BitString) (F : α → Formula) (src : Polytime c encodeFormula F)
      (A : ∀ x, Mat e s (F x)) : Reads B c F A ↔ Entry c F A := by
    apply (rows c F src A).trans
    apply forall_congr'
    intro i
    apply (cols c F src (fun x => A x i)).trans
    exact forall_congr' fun j => S.reads c F src (fun x => A x i j)
  refine ⟨B,pair B (fixed Kˣ) hm,read,?_⟩
  intro α c F src A m h
  exact (mask c F src (fun x => (A x,m))).mpr
    ⟨(read c F src A).mpr h,(Small.const (Fintype.equivFin Kˣ m).val).machine⟩

end
end Lax641446Proofs.BlockIndex
