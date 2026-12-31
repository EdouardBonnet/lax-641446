import Lax641446Proofs.BlockLayout
import Lax641446.AddressReaders
import Lax641446Proofs.LineSampler
import Lax641446Proofs.ClauseTableWriters

namespace Lax641446Proofs.AddressReaders
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.FormulaAddresses
open Lax641446.BlockLayout Lax641446.TowerComputedPencil Lax641446.BlockIndex
open Lax641446.ClauseInterpolation Lax641446.FieldLoops Lax641446.ArrayWriters Lax641446.SpanIndex
open Lax641446.AddressReaders Lax641446.ClauseTableWriters Lax641446.ComputedTests
open Lax641446Proofs.ArrayWriters Lax641446Proofs.DenseWriters Lax641446Proofs.LineSampler
open Lax641446Proofs.FieldLoops Lax641446Proofs.MatrixEncoding
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Fintype K] {q s : ℕ} {e : Fin q ≃ K}

/--
---
conclusion: Lax641446.AddressReaders.machine
---
The address positions are fixed pairs of groups. Their entry
readers agree with the flattened matrix for each valid row and
column. Extract the formula from the same tape and apply the
polynomial interpolation reader.
-/
theorem machine [CharP K 2] {α : Type} (c : α → BitString) (F : α → Formula)
    (src : Polytime c encodeFormula F) (A : ∀ x, Mat e s (F x)) (h : Entry c F A)
    (a : Pattern) :
    Polytime c (code e.symm) (fun x => publicTable (F x) (address (F x)) a
      (flatten _ (addressData _ (A x)))) := by
  choose p hp eq using fun i j => h (addr i) (addr j)
  let M : Entries K := fun z i j => p i j z
  obtain ⟨u,hu,ue⟩ := extend src
  obtain ⟨v,hv,ve⟩ := Lax641446.ClauseTableWriters.machine e.symm u
    (realize _ _ _ _ hu (fun _ => rfl)) M hp a
  obtain ⟨g,hg,ge⟩ := extend hv
  apply realize _ _ _ _ hg
  intro x
  have me : matrix M (c x) (width (F x)) = flatten _ (addressData _ (A x)) := by
    funext i j
    simpa [M,Lax641446.ClauseTableWriters.matrix,table,flatten,addressData] using eq i.1 j.1 x i.2 i.2.isLt j.2 j.2.isLt
  simp only [id_eq] at ge
  rw [ge,ve _ _ (ue x),me]

variable {α : Type} {c : α → BitString} {F : α → Formula} {μ : ℝ}
variable {A B : ∀ x, Space e s (F x)} {V : ∀ x, Bank e s (F x)}

theorem zero : Block c F (e:=e) (s:=s) (fun _ => 0) := by
  apply cells
  intro β d f src i j hi hj li lj
  apply replaceItem (Item.const (0:K))
  intro x
  simp only [table,dif_pos (li x),dif_pos (lj x)]
  rfl

theorem sub (a : Block c F A) (b : Block c F B) : Block c F (fun x => A x-B x) := by
  apply cells
  intro β d f src i j hi hj li lj
  apply replaceItem (Item.bin (·-·) (available a src hi hj li lj) (available b src hi hj li lj))
  intro x
  simp only [table,dif_pos (li x),dif_pos (lj x)]
  rfl

theorem scale (k : K) (a : Block c F A) : Block c F (fun x => k • A x) := by
  apply cells
  intro β d f src i j hi hj li lj
  apply replaceItem (Item.bin (·*·) (Item.const k) (available a src hi hj li lj))
  intro x
  simp only [table,dif_pos (li x),dif_pos (lj x)]
  rfl

theorem fill (r : Bool) (h : BankReads c F V) : Entry c F (fun x => put _ r (V x)) := by
  rintro ((i|⟨a,i⟩)|i) ((j|⟨b,j⟩)|j) <;> try exact zero
  by_cases eq : r=a ∧ r=b
  · simpa only [put,if_pos eq] using h i j
  · simp only [put,if_neg eq]
    exact zero

theorem diag (D : Data e s μ) (a : Block c F A) (t : K → K) :
    Block c F (fun x => diagBlock _ (D.standard (F x)) (fun i => t ((A x).val i i))) := by
  apply cells
  intro β d f src i j hi hj li lj
  have read := available a src hi hi li li
  apply replaceItem (Item.ite (hi.eq hj) (Item.bin (fun v _ => t v) read (Item.const ())) (Item.const 0))
  intro x
  simp only [table,dif_pos (li x),dif_pos (lj x),BlockLayout.diagBlock_val,
    Lax641446.BlockLayout.diag,Fin.mk.injEq]

theorem off (D : Data e s μ) (h : BankReads c F V) :
    BankReads c F (fun x => offBlocks _ (D.standard (F x)) (V x)) := by
  intro i j
  by_cases eq : i=j
  · simp only [offBlocks,if_pos eq]
    exact sub (h i j) (diag D (h i j) id)
  · simp only [offBlocks,if_neg eq]
    exact h i j

theorem diagonal (D : Data e s μ) (t : K → K) (h : BankReads c F V) :
    BankReads c F (fun x => diagonalBlocks _ (D.standard (F x)) t (V x)) := by
  intro i j
  by_cases eq : i=j
  · simp only [diagonalBlocks,if_pos eq]
    exact diag D (h i i) t
  · simp only [diagonalBlocks,if_neg eq]
    exact zero

def first (F : Formula) : Fin (width F) := ⟨0,Nat.succ_pos _⟩

theorem selector (D : Data e s μ) (n : Lax641446.ClauseOracle.Name) :
    Entry c F (fun x => select _ (D.standard (F x)) (first (F x)) n) := by
  intro i j
  by_cases eq : i=.inr n ∧ j=.inr n
  · apply cells
    intro β d f src a b ha hb la lb
    have one := Item.ite (ha.eq (Small.const 0)) (Item.const (1:K)) (Item.const 0)
    apply replaceItem (Item.ite (ha.eq hb) one (Item.const 0))
    intro x
    simp only [table,dif_pos (la x),dif_pos (lb x),select,if_pos eq,BlockLayout.diagBlock_val,
      Lax641446.BlockLayout.diag,Pi.single_apply,first,Fin.mk.injEq]
  · simp only [select,if_neg eq]
    exact zero

end
end Lax641446Proofs.AddressReaders
