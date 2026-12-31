import Lax641446.SpanIndex
import Lax641446Proofs.SystemWriters
import Lax641446Proofs.NumberedTests

namespace Lax641446Proofs.SpanIndex
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.ArrayWriters
open Lax641446.FormulaAddresses Lax641446.RankWalk Lax641446.TowerComputedPencil
open Lax641446.SpanIndex Lax641446.SpanWriters
open Lax641446Proofs.ArrayWriters Lax641446Proofs.DenseWriters Lax641446Proofs.SpanWriters
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [DecidableEq K] {q s : ℕ} {e : Fin q ≃ K}
variable {α : Type} {c : α → BitString} {F : α → Formula}

def vectors (q s : ℕ) (e : Fin q ≃ K) (F : Formula) := q^(sizeOfList e s (width F))

def comb (e : Fin q ≃ K) (s : ℕ) (F : Formula) (t : ℕ) : Space e s F :=
  ⟨∑ j : Fin (sizeOfList e s (width F)), digit e t j • outer (compute e s (width F) j), by
    apply (Submodule.mem_span_range_iff_exists_fun K).mpr
    exact ⟨fun j => digit e t j,rfl⟩⟩

theorem onto {F₀ : Formula} (A : Space e s F₀) :
    ∃ t < vectors q s e F₀, comb e s F₀ t=A := by
  obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp A.property
  obtain ⟨t,ht⟩ := coefficients e _ v
  refine ⟨t,t.isLt,Subtype.ext ?_⟩
  simp only [comb,ht]
  exact hv

theorem along {a : α → Formula} (src : Polytime c encodeFormula a) :
    Along c encodeFormula a := MatrixEncoding.extend src

def Lookup (e : Fin q ≃ K) (s : ℕ) (N : Formula → ℕ) (num : ∀ F, Space e s F ≃ Fin (N F)) :=
  ∀ {α : Type} {c : α → BitString} {F : α → Formula}, Along c encodeFormula F →
    ∀ A : ∀ x, Space e s (F x),
      Cells e c (fun x => width (F x)) (fun x => width (F x)) (fun x => table (A x)) →
        Small c (fun x => (num (F x) (A x)).val)

variable [Fintype K] [CharP K 2]

theorem labels (e : Fin q ≃ K) (s : ℕ) (pos : 0<s) (size : q=(2^s)^2)
    (room : 2^s+1<q-2^s) :
    ∃ (N : Formula → ℕ) (num : ∀ F, Space e s F ≃ Fin (N F)),
      Small encodeFormula N ∧ Lookup e s N num := by
  obtain ⟨p,hp,ok⟩ := Lax641446.SystemWriters.pencil e s pos size room
  obtain ⟨n,num,hn,read⟩ := Lax641446.TowerSpanWriters.labels e s pos size p hp ok
  refine ⟨fun F => n (encodeFormula F),num,⟨_,MatrixEncoding.unary_of_machine hn,fun _ => rfl⟩,?_⟩
  rintro α c F ⟨src,hs,eq⟩ A ⟨M,hm,he⟩
  obtain ⟨out,fast,spec⟩ := read src (MatrixEncoding.realize _ _ _ _ hs (fun _ => rfl)) M hm
  refine ⟨out,MatrixEncoding.unary_of_machine fast,fun x => spec _ _ (eq x) (A x) ?_⟩
  intro i j
  simpa [table] using (he x i i.isLt j j.isLt).symm

theorem family (e : Fin q ≃ K) (s : ℕ) (pos : 0<s) (size : q=(2^s)^2)
    (room : 2^s+1<q-2^s) :
    Small encodeFormula (vectors q s e) ∧
      ∀ {α : Type} {c : α → BitString} {F : α → Formula} {t : α → ℕ}, Along c encodeFormula F →
        Small c t → Cells e c (fun x => width (F x)) (fun x => width (F x))
          (fun x => table (comb e s (F x) (t x))) := by
  obtain ⟨p,hp,ok⟩ := Lax641446.SystemWriters.pencil e s pos size room
  obtain ⟨_,m,_,hm,hv,spec⟩ := Lax641446.TowerSpanWriters.parameters q s pos
  have len (F : Formula) : m (encodeFormula F)=sizeOfList e s (width F) :=
    (spec F).2.1.trans (TowerTupleWriters.cardinal e s pos size _).symm
  refine ⟨⟨_,MatrixEncoding.unary_of_machine hv,fun F => congrArg (q^·) (len F)⟩,?_⟩
  rintro α c F t ⟨src,hs,eq⟩ ⟨v,hv,ve⟩
  have h := cell_fp e ((access hp).comp hs) ((MatrixEncoding.unary_of_machine hm).comp hs) hv
  refine ⟨_,MatrixTape.toReads e h,fun x i hi j hj => ?_⟩
  simp only [cell,eq,len,ve,Finset.sum_range,table,dif_pos hi,dif_pos hj,
    comb,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,outer]
  apply Finset.sum_congr rfl
  intro k _
  rw [ok (F x) k ⟨i,hi⟩,ok (F x) k ⟨j,hj⟩]

/--
---
conclusion: Lax641446.SpanIndex.build
---
Label each matrix by its position in the first-occurrence order.
For the inverse, search the polynomially bounded coefficient
vectors and test the label of each resulting matrix. Surjectivity
supplies a match, and injectivity identifies every entry with
the desired matrix. Auxiliary data stay on the input tape.
-/
theorem build {K : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (s : ℕ) (pos : 0<s) (size : q=(2^s)^2)
    (room : 2^s+1<q-2^s) : Nonempty (Coding e s) := by
  obtain ⟨N,num,count,rank⟩ := labels e s pos size room
  obtain ⟨bound,entries⟩ := family e s pos size room
  refine ⟨N,count.machine,num,?_⟩
  intro α c F src A
  have input := along src
  refine ⟨?_,fun h => (rank input A h).machine⟩
  intro target
  let n := fun x => vectors q s e (F x)
  let hit := fun x i => (num (F x) (comb e s (F x) i)).val = (num (F x) (A x)).val
  have eq (x : α) (i : ℕ) : hit x i ↔ comb e s (F x) i=A x := by
    simp [hit,Fin.val_inj]
  have ex (x : α) : ∃ i<n x, hit x i := by
    obtain ⟨i,lt,he⟩ := onto (A x)
    exact ⟨i,lt,(eq x i).mpr he⟩
  let v := fun x => Nat.find (ex x)
  have lt (x : α) : v x<n x := (Nat.find_spec (ex x)).1
  have good (x : α) : hit x (v x) := (Nat.find_spec (ex x)).2
  have before (x : α) (j : ℕ) (hj : j<v x) : ¬ hit x j :=
    fun h => Nat.find_min (ex x) hj ⟨hj.trans (lt x),h⟩
  obtain ⟨sub,time⟩ := indices c n
  have val := rank (input.trans sub) _ (entries (input.trans sub) time)
  have choice := LocalBlockWriters.search (bound.pull input) hit
    (val.eq ((small target).pull sub)) lt good before
  have out := entries input choice
  simp only [fun x => (eq x _).mp (good x)] at out
  exact out

end
end Lax641446Proofs.SpanIndex
