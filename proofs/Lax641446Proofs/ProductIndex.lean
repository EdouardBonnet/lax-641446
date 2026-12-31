import Lax641446.ProductIndex
import Lax641446Proofs.FiniteIndex

namespace Lax641446Proofs.ProductIndex
open Lax641446.GapReduction Lax641446.FiniteIndex Lax641446.ProductIndex
open Lax641446Proofs.ArrayWriters
open scoped Classical

/--
---
conclusion: Lax641446.ProductIndex.build
---
Split off one coordinate and apply the binary product rule.
The empty product has one element. Transporting the coordinate
indices along an equivalence preserves the reading criterion.
-/
theorem build (I : Type) [Finite I] : Products I := by
  refine Finite.induction_empty_option (P:=Products) ?_ ?_ ?_ I
  · intro A B e ih X D
    obtain ⟨C,read⟩ := ih (fun i => X (e i)) (fun i => D (e i))
    refine ⟨⟨C.count,C.time,fun F =>
      (Equiv.piCongrLeft (fun j => X j F) e).symm.trans (C.num F)⟩,?_⟩
    intro α c F src v
    apply (read c F src (fun x i => v x (e i))).trans
    constructor
    · intro h i
      obtain ⟨j,rfl⟩ := e.surjective i
      exact h j
    · exact fun h j => h (e j)
  · intro X _
    let one (F : Formula) : (∀ i, X i F) ≃ Fin 1 :=
      ⟨fun _ => 0,fun _ i => PEmpty.elim i,fun _ => Subsingleton.elim _ _,fun _ => Subsingleton.elim _ _⟩
    refine ⟨⟨fun _ => 1,(Small.const 1).machine,one⟩,?_⟩
    intro α c F _ v
    exact ⟨fun _ i => PEmpty.elim i,fun _ => (Small.const 0).machine⟩
  · intro A _ ih X D
    obtain ⟨C,read⟩ := ih (fun i => X (some i)) (fun i => D (some i))
    obtain ⟨h,split⟩ := Lax641446.FiniteIndex.two (D none) C
    let B := pair (D none) C h
    refine ⟨⟨B.count,B.time,fun F => Equiv.piOptionEquivProd.trans (B.num F)⟩,?_⟩
    intro α c F src v
    apply (split c F src (fun x => (v x none,fun i => v x (some i)))).trans
    rw [read c F src]
    exact ⟨fun h i => by cases i with
      | none => exact h.1
      | some i => exact h.2 i,fun h => ⟨h none,fun i => h (some i)⟩⟩

end Lax641446Proofs.ProductIndex
