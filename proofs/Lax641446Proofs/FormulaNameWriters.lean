import Lax641446.FormulaNameWriters
import Lax641446Proofs.TowerParameterWriters
import Lax323828Proofs.PCPFoundation.Classes.P.BoundedQuant
import Mathlib.Tactic

namespace Lax641446Proofs.FormulaNameWriters
open Lax641446.FormulaAddresses Lax641446.GapReduction Lax641446.MatrixEncoding
open Lax641446.TableWriters Lax641446.ClauseGates Lax641446.FormulaNameWriters
open Lax641446Proofs.TowerParameterWriters Lax641446Proofs.MatrixEncoding
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
open Lax323828Proofs.RegisteredBridge

def pop (z : BitString) := z.drop (2*prefixSize z+1)

theorem pop_fp : pop ∈ FP :=
  drop_fp (((UnaryFn.const 2).mul prefixSize_fp).add (UnaryFn.const 1)) id_mem_FP

@[simp] theorem pop_block (x t : BitString) : pop (block x ++ t) = t := by
  rw [pop,prefixSize_block]
  have len : (block x).length = 2*x.length+1 := by simp [block]; omega
  rw [←len,List.drop_left]

def skip (z : BitString) := pop (z.drop 1)
def suffixAt (z : BitString) (i : ℕ) := skip^[i] (pop z)
def nameAt (z : BitString) (i : ℕ) := payload ((suffixAt z i).drop 1)
def signAt (z : BitString) (i : ℕ) := decide ((suffixAt z i).head? = some true)
def count (z : BitString) := 3*min (BinaryNat.fromBitsLE (payload z)) z.length
def firstAt (z : BitString) (i : ℕ) := (List.range (count z)).findIdx fun j =>
  decide (nameAt z j = nameAt z i)

theorem count_fp : UnaryFn count :=
  (UnaryFn.const 3).mul (UnaryFn.fromBitsLE_min payload_fp unaryLength_mem_FP)

variable {z w : BitString → BitString} {i : BitString → ℕ}

theorem suffix_fp (hz : z ∈ FP) (hi : UnaryFn i) :
    (fun x => suffixAt (z x) (i x)) ∈ FP := by
  have sk : skip ∈ FP := mem_FP_comp (drop_fp (UnaryFn.const 1) id_mem_FP) pop_fp
  have iter := iterate_mem_FP_of_step_le sk (mem_FP_comp hz pop_fp) hi.mem_FP 0
    (fun x j _ => by
      rw [Function.iterate_succ_apply']
      simp only [skip,pop,List.length_drop]
      omega)
  simpa only [suffixAt,Function.comp_apply,List.length_replicate] using iter

theorem name_fp (hz : z ∈ FP) (hi : UnaryFn i) :
    (fun x => nameAt (z x) (i x)) ∈ FP :=
  mem_FP_comp (drop_fp (UnaryFn.const 1) (suffix_fp hz hi)) payload_fp

theorem leading (hz : z ∈ FP) : FPPred fun x => (z x).head? = some true := by
  have len := UnaryFn.length (mem_FP_comp hz (headFlag_mem_FP true))
  refine (FPPred.eq len (UnaryFn.const 1)).of_iff fun x => ?_
  simp only [Function.comp_apply,headFlag]
  split <;> simp_all

theorem equalWords (hz : z ∈ FP) (hw : w ∈ FP) : FPPred fun x => z x = w x := by
  have l := leading (drop_fp UnaryFn.index (mem_FP_comp Cobham.fstBlock_mem_FP hz))
  have r := leading (drop_fp UnaryFn.index (mem_FP_comp Cobham.fstBlock_mem_FP hw))
  have bits := FPPred.forall_lt (UnaryFn.length hz) ((l.and r).or (l.not.and r.not))
  refine ((FPPred.eq (UnaryFn.length hz) (UnaryFn.length hw)).and bits).of_iff fun x => ?_
  simp only [pairFst_pair,pairSnd_pair,Function.comp_apply,List.length_replicate,List.head?_drop]
  constructor
  · rintro ⟨len,eq⟩
    apply List.ext_getElem len
    intro i hi hj
    specialize eq i hi
    rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at eq
    cases ha : (z x)[i] <;> cases hb : (w x)[i] <;> simp_all
  · intro h
    rw [h]
    exact ⟨rfl,fun _ _ => by tauto⟩

theorem first_fp (hz : z ∈ FP) (hi : UnaryFn i) : UnaryFn fun x => firstAt (z x) (i x) := by
  have same := equalWords (name_fp (mem_FP_comp Cobham.fstBlock_mem_FP hz) UnaryFn.index)
    (name_fp (mem_FP_comp Cobham.fstBlock_mem_FP hz) hi.lift)
  apply ((count_fp.comp hz).find same).of_eq
  intro x
  simp only [firstAt,Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]

theorem input (p : BitString × ℕ) : payload (oneIndex p) = p.1 ∧
    (pop (oneIndex p)).length=p.2 := by
  simp [oneIndex,encodePair,payload_block,unary]

def reader : Reader where
  first := firstAt
  sign := signAt
  first_time := by
    refine realize _ _ _ _ (first_fp payload_fp (UnaryFn.length pop_fp)).mem_FP fun p => ?_
    rw [(input p).1,(input p).2]; rfl
  sign_time := by
    refine realize _ _ _ _ (leading (suffix_fp payload_fp (UnaryFn.length pop_fp))).flag_mem_FP
      fun p => ?_
    rw [(input p).1,(input p).2]; rfl

theorem literals_length (F : Formula) : (literalsOf F).length=3*F.length := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    simp only [literalsOf,List.flatMap_cons,List.length_cons,List.cons_append,List.nil_append] at ih ⊢
    omega

theorem serialized (F : Formula) :
    encodeFormula F = encodeNat F.length ++ (literalsOf F).flatMap Literal.encode := by
  have eq : Clause.encode = fun c => c.first.encode ++ (c.second.encode ++ c.third.encode) := by
    funext c
    exact List.append_assoc _ _ _
  simp [encodeFormula,literalsOf,List.flatMap_assoc,eq]

theorem count_correct (F : Formula) : count (encodeFormula F)=3*F.length := by
  have h (L : Formula) : L.length ≤ (L.flatMap Clause.encode).length := by
    induction L with
    | nil => simp
    | cons c G ih =>
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      have : 1 ≤ c.encode.length := by simp [Clause.encode,Literal.encode]
      omega
  have le : F.length ≤ (encodeFormula F).length := (h F).trans
    (by rw [encodeFormula,List.length_append]; exact Nat.le_add_left ..)
  have eq : payload (encodeFormula F)=F.length.bits := by
    rw [encodeFormula,encodeNat,payload_block,encodeNat_bits]
  rw [count,eq,BinaryNat.fromBitsLE_bits,min_eq_left le]

theorem at_literal (F : Formula) (i : ℕ) (hi : i < (literalsOf F).length) :
    nameAt (encodeFormula F) i=(literalsOf F)[i].index.bits ∧
    signAt (encodeFormula F) i=(literalsOf F)[i].positive := by
  have step (L : List Literal) (j : ℕ) (hj : j<L.length) :
      ∃ t, skip^[j] (L.flatMap Literal.encode) = L[j].encode ++ t := by
    induction L generalizing j with
    | nil => simp at hj
    | cons l ls ih =>
      cases j with
      | zero => exact ⟨ls.flatMap Literal.encode,rfl⟩
      | succ j =>
        rw [Function.iterate_succ_apply,List.flatMap_cons,List.getElem_cons_succ]
        have h : skip (l.encode ++ ls.flatMap Literal.encode) = ls.flatMap Literal.encode := by
          simp [skip,Literal.encode,encodeNat]
        rw [h]
        exact ih j (by simpa using hj)
  obtain ⟨t,eq⟩ := step _ i hi
  have ht : suffixAt (encodeFormula F) i = (literalsOf F)[i].encode ++ t := by
    rw [suffixAt,serialized,encodeNat,pop_block,eq]
  simp [nameAt,signAt,ht,Literal.encode,encodeNat,payload_block,encodeNat_bits]

theorem binary_names (F : Formula) :
    (List.range (count (encodeFormula F))).map (nameAt (encodeFormula F)) =
      (names F).map Nat.bits := by
  have nm : names F = (literalsOf F).map Literal.index := by
    simp [names,literalsOf,List.map_flatMap]
  rw [nm]
  apply List.ext_getElem (by simp [literals_length,count_correct])
  intro i h k
  rw [List.getElem_map,List.getElem_range,List.getElem_map,List.getElem_map]
  exact (at_literal F i (by simpa using k)).1

theorem binary_search (L : List ℕ) (a : ℕ) :
    (L.map Nat.bits).findIdx (fun b => decide (b=a.bits)) = L.idxOf a := by
  rw [List.findIdx_map,List.idxOf]
  congr 1
  funext n
  have eq : n.bits=a.bits ↔ n=a :=
    ⟨fun h => by simpa only [BinaryNat.fromBitsLE_bits] using congrArg BinaryNat.fromBitsLE h,
      fun h => congrArg Nat.bits h⟩
  simp [eq,beq_eq_decide]

theorem first_correct (F : Formula) (i : ℕ) (hi : i < (literalsOf F).length) :
    firstAt (encodeFormula F) i = (names F).idxOf (literalsOf F)[i].index := by
  let a := (literalsOf F)[i].index
  let p := fun b : BitString => decide (b=a.bits)
  have eq := congrArg (List.findIdx p) (binary_names F)
  rw [List.findIdx_map] at eq
  have hn := (at_literal F i hi).1
  unfold firstAt
  rw [hn]
  exact eq.trans (binary_search (names F) a)

theorem correct_of_eq (R : Reader) (n : R.first=firstAt) (s : R.sign=signAt)
    (F : Formula) : Correct R F := by
  intro i hi
  dsimp only
  rw [n,s]
  exact ⟨first_correct F i hi,(at_literal F i hi).2⟩

/--
---
conclusion: Lax641446.FormulaNameWriters.read
---
Each skip removes one signed length-prefixed literal. The list
of binary payloads equals the list of variable names in order.
Equality of their encodings detects equality of the names, even
when the indices are too large for unary expansion.
-/
theorem read : ∃ R : Reader, ∀ F, Correct R F := by
  exact ⟨reader,correct_of_eq reader rfl rfl⟩

theorem triple (F : Formula) (j : ℕ) (hj : j < F.length) (i : Fin 3) :
    ∃ h : 3*j+i.val < (literalsOf F).length, (literalsOf F)[3*j+i.val] = literals F[j] i := by
  refine ⟨by rw [literals_length]; omega,?_⟩
  induction F generalizing j with
  | nil => simp at hj
  | cons c G ih =>
    cases j with
    | zero => fin_cases i <;> rfl
    | succ j =>
      have e : 3*(j+1)+i.val=3*j+i.val+1+1+1 := by omega
      simp only [e,literalsOf,List.flatMap_cons,List.cons_append,List.nil_append,
        List.getElem_cons_succ]
      exact ih j (by simpa using hj)

/--
---
conclusion: Lax641446.FormulaNameWriters.entry
---
Literal i of clause j has offset 3j+i. Expanding the first occurrence
in binary gives its address, and complementing the sign gives the
pattern bit for the falsifying assignment.
-/
theorem entry (R : Reader) (F : Formula) (h : Correct R F)
    (j : ℕ) (hj : j < F.length) (i : Fin 3) :
    let t := 3*j+i.val
    (Finset.univ.filter fun k : Fin (width F) => (R.first (encodeFormula F) t).testBit k.val) =
      positions (address F) F[j] i ∧ (!R.sign (encodeFormula F) t) = pattern F[j] i := by
  obtain ⟨hi,hl⟩ := triple F j hj i
  obtain ⟨n,s⟩ := h _ hi
  simp only [n,s,hl,positions,pattern,address,and_self]

end Lax641446Proofs.FormulaNameWriters
