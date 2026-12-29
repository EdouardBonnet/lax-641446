import Lax641446.MatrixTape
import Lax641446Proofs.SpanWriters
import Lax641446Proofs.FormulaNameWriters

namespace Lax641446Proofs.MatrixTape
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.SpanWriters
open Lax641446.FieldLoops Lax641446.MatrixTape
open Lax641446Proofs.FieldLoops Lax641446Proofs.MatrixEncoding Lax641446Proofs.SpanWriters
open Lax641446Proofs.TowerParameterWriters Lax641446Proofs.FormulaNameWriters
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
open scoped Classical
variable {K : Type} [Field K] [Fintype K] {q : ℕ}

theorem position {a b i j : ℕ} (hi : i<a) (hj : j<b) :
    i*b+j < a*b ∧ (i*b+j)/b=i ∧ (i*b+j)%b=j := by
  have h := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at h
  refine ⟨by omega,?_,Nat.mul_add_mod_of_lt hj⟩
  rw [Nat.mul_comm i b,Nat.mul_add_div (by omega : 0<b),Nat.div_eq_of_lt hj,Nat.add_zero]

/--
---
conclusion: Lax641446.MatrixTape.exact_entry
---
Quotient and remainder first recover the cell and the position
within its block, then the row and column. Only the bit indexed
by the correct value contributes to the lookup sum.
-/
theorem exact_entry (e : Fin q ≃ K) (n m : ℕ) (M : ℕ → ℕ → K) :
    (pack e n m M).length=n*m*q ∧
    ∀ i < n, ∀ j < m, get e m (pack e n m M) i j=M i j := by
  refine ⟨by simp [pack],?_⟩
  intro i hi j hj
  obtain ⟨lt,div,mod⟩ := position hi hj
  have bit (v : K) :
      (pack e n m M)[(i*m+j)*q+(e.symm v).val]?=some true ↔ M i j=v := by
    obtain ⟨b,d,r⟩ := position lt (e.symm v).isLt
    rw [List.getElem?_eq_getElem (by simpa [pack] using b)]
    simp [pack,d,r,div,mod,Fin.val_inj]
  simp [Lax641446.MatrixTape.get,bit]

omit [Field K] in
theorem toReads (e : Fin q ≃ K) {M : Table K} (a : Access M) : Reads e M := by
  have h := Fast.write e.symm (a (mem_FP_comp payload_fp payload_fp)
    (UnaryFn.length (mem_FP_comp payload_fp pop_fp)) (UnaryFn.length pop_fp))
  obtain ⟨g,hg,eq⟩ := extend h
  refine realize _ _ _ g hg (fun p => ?_)
  simpa only [id_eq,indexCode,encodePair,pop_block,payload_block,Function.comp_apply,
    unary,List.length_replicate] using eq (indexCode p)

omit [Field K] in
theorem store_fp (e : Fin q ≃ K) {n m : BitString → ℕ} {M : Table K} (hn : UnaryFn n)
    (hm : UnaryFn m) (h : Access M) : (fun z => pack e (n z) (m z) (M z)) ∈ FP := by
  have a := h Cobham.fstBlock_mem_FP ((UnaryFn.index.div (UnaryFn.const q)).div hm.lift)
    ((UnaryFn.index.div (UnaryFn.const q)).mod hm.lift)
  have r := UnaryFn.index.mod (UnaryFn.const q)
  have p := ((FPPred.eq (unary_of_machine (f:=fun w =>
    (e.symm (M (pairFst w) ((pairSnd w).length/q/m (pairFst w))
      ((pairSnd w).length/q%m (pairFst w)))).val) (by
        obtain ⟨g,hg,eq⟩ := extend (Fast.write e.symm a)
        exact realize _ _ _ g hg eq)) r).flag_mem_FP)
  apply bitwise_mem_FP ((hn.mul hm).mul (UnaryFn.const q)).mem_FP p
  intro z i
  simp [pairFst_pair,pairSnd_pair]

theorem retrieve_fp (e : Fin q ≃ K) {m : BitString → ℕ} {z : BitString → BitString}
    (hm : UnaryFn m) (hz : z ∈ FP) : Access (fun w => get e (m w) (z w)) := by
  intro u i j hu hi hj
  have ix := ((hi.mul (hm.comp hu)).add hj).mul (UnaryFn.const q)
  have each (v : K) := leading (drop_fp (ix.add (UnaryFn.const (e.symm v).val)) (mem_FP_comp hu hz))
  have sum (s : Finset K) : Fast (fun w => ∑ v ∈ s, if (z (u w))[(i w*m (u w)+j w)*q+
      (e.symm v).val]?=some true then v else 0) := by
    induction s using Finset.induction_on with
    | empty => simpa using Fast.const (0:K)
    | @insert v s hv ih =>
      simp only [Finset.sum_insert hv]
      apply Fast.bin (·+·) _ ih
      apply Fast.ite _ (Fast.const v) (Fast.const 0)
      simpa only [Function.comp_apply,List.head?_drop] using each v
  exact sum Finset.univ

omit [Field K] in
/--
---
conclusion: Lax641446.MatrixTape.write
---
The tape length is the product of the two dimensions and the
field size. At each position evaluate the indicated entry and
test equality with the index inside the block.
-/
theorem write (e : Fin q ≃ K) (n m : BitString → ℕ) (M : Table K)
    (hn : Polytime id unary n) (hm : Polytime id unary m) (entry : Reads e M) :
    Polytime id id (fun z => pack e (n z) (m z) (M z)) :=
  realize _ _ _ _ (store_fp e (unary_of_machine hn) (unary_of_machine hm) (access entry))
    (fun _ => rfl)

/--
---
conclusion: Lax641446.MatrixTape.read
---
Use the row-major offset to test the bit for each field element.
The finite sum of the marked values gives the entry.
-/
theorem read (e : Fin q ≃ K) (m : BitString → ℕ) (hm : Polytime id unary m) :
    Reads e (fun z => get e (m z) z) :=
  toReads e (retrieve_fp e (unary_of_machine hm) id_mem_FP)

end Lax641446Proofs.MatrixTape
