import Lax641446.ComputedTests
import Lax641446Proofs.UniformPrograms

namespace Lax641446Proofs.ComputedTests
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.FormulaAddresses
open Lax641446.TowerComputedPencil Lax641446.PencilPresentation Lax641446.MaskedParity
open Lax641446.NumberedTests Lax641446.BlockIndex Lax641446.BlockLayout Lax641446.ComputedTests
open Lax641446Proofs.ArrayWriters
noncomputable section
open scoped Classical

/--
---
conclusion: Lax641446.ComputedTests.build
---
Identify each abstract pencil with the computed columns using its
length and its column equations. The evaluation subspace, the
quadratic bound and the standard columns transport across this
identification. Use the same numbering for all the tests.
-/
theorem build {K : Type} [Field K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (s : ℕ) (pos : 0<s) (size : Fintype.card K=(2^s)^2) (rate μ : ℝ)
    (room : 2^s+1<Fintype.card K-2^s) (budget : 2*((2^s:ℕ)+1:ℕ)≤rate*(Fintype.card K-2^s:ℕ))
    (spatial : rate+1/(Fintype.card K:ℝ)≤μ) (mask : 2/((Fintype.card Kˣ:ℝ)-2)≤μ)
    (times : Nonempty (Times K)) (bit : K →+ ZMod 2) (nb : ∃ a, bit a≠0) :
    Nonempty (Data e s μ) := by
  have card : q=Fintype.card K := (Fintype.card_fin _).symm.trans (Fintype.card_congr e)
  have sq := card.trans size
  have free : 2^s+1<q-2^s := card.symm ▸ room
  obtain ⟨B⟩ := Lax641446.BlockIndex.build e s pos sq free
  have aux (F : Formula) :
      ∃ V : Submodule K (Fin (sizeOfList e s (width F)) → K),
        Nonempty (Fin (sizeOfList e s (width F))) ∧
        (∀ i, (fun j => compute e s (width F) j i) ∈ V) ∧
        (∀ i, ∃ j, compute e s (width F) j=Pi.single i 1) ∧
        Lax641446.EvaluationPencil.NormControl V rate := by
    obtain ⟨⟨m,hm,u,r,V,rows,std,norm,_,_⟩,hr,_,_,_,he,h⟩ :=
      Lax641446.TowerComputedPencil.correct e s pos size rate μ room budget spatial mask
        (width F) (Nat.succ_pos _)
    dsimp only at hr he h
    subst r m
    have hu : u=compute e s (width F) := funext h
    subst u
    exact ⟨V,hm,rows,std,norm⟩
  choose V h using aux
  exact ⟨pos,sq,free,B,times,bit,nb,rate,spatial,mask,fun F => (h F).1,V,
    fun F => (h F).2.1,fun F => (h F).2.2.1,fun F => (h F).2.2.2⟩

variable {K : Type} [Field K] [Fintype K] {q s : ℕ} {e : Fin q ≃ K} {μ : ℝ}

theorem size (D : Data e s μ) : Polytime encodeFormula unary (fun F => bits (pencil D F)) := by
  apply Small.machine
  apply FiniteIndex.change (small D.index.position.time)
  intro F
  exact ((Fintype.card_congr (D.index.position.num F)).trans (Fintype.card_fin _)).symm

theorem count [CharP K 2] (D : Data e s μ) :
    Polytime encodeFormula unary (fun F => sizeOfList e s (width F)) := by
  obtain ⟨_,m,_,hm,_,spec⟩ := Lax641446.TowerSpanWriters.parameters q s D.pos
  apply Small.machine
  exact ⟨m,MatrixEncoding.unary_of_machine hm,fun F =>
    (spec F).2.1.trans (TowerTupleWriters.cardinal e s D.pos D.size _).symm⟩

end
end Lax641446Proofs.ComputedTests
