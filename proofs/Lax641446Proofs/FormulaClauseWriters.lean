import Lax641446.FormulaClauseWriters
import Lax641446Proofs.FormulaNameWriters

namespace Lax641446Proofs.FormulaClauseWriters
open Lax641446.FormulaAddresses Lax641446.GapReduction Lax641446.MatrixEncoding
open Lax641446.ClauseGates Lax641446.FormulaClauseWriters Lax641446.FormulaNameWriters
open Lax641446Proofs.FormulaNameWriters hiding input
open Lax641446Proofs.TowerParameterWriters
open Lax641446Proofs.MatrixEncoding
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity

def requested (z : BitString) (i : Fin 3) : ℕ :=
  if i=0 then (payload (pop z)).length
  else if i=1 then (payload (pop (pop z))).length
  else (pop (pop (pop z))).length

theorem requested_fp (i : Fin 3) : UnaryFn (fun z => requested z i) := by
  unfold requested
  split_ifs
  · exact UnaryFn.length (mem_FP_comp pop_fp payload_fp)
  · exact UnaryFn.length (mem_FP_comp (mem_FP_comp pop_fp pop_fp) payload_fp)
  · exact UnaryFn.length (mem_FP_comp (mem_FP_comp pop_fp pop_fp) pop_fp)

theorem requested_input (F : Formula) (s : Fin 3 → ℕ) : requested (input F s) = s := by
  funext i
  fin_cases i <;> simp [requested,input,encodePair,payload_block,unary]

def field (z : BitString) (j : ℕ) (i : Fin 3) (a : Fin 3 → Bool) : Prop :=
  firstAt (payload z) (3*j+i.val)=requested z i ∧
    (!signAt (payload z) (3*j+i.val)) = a i

def query (z : BitString) (a : Fin 3 → Bool) : Prop :=
  ∃ j < count (payload z)/3, ∀ i, field z j i a

theorem field_fp (i : Fin 3) (a : Fin 3 → Bool) :
    FPPred fun w => field (pairFst w) (pairSnd w).length i a := by
  have src := mem_FP_comp Cobham.fstBlock_mem_FP payload_fp
  have t := ((UnaryFn.const 3).mul UnaryFn.index).add (UnaryFn.const i.val)
  have p := FPPred.eq (first_fp src t) (requested_fp i).lift
  have b := leading (suffix_fp src t)
  cases h : a i with
  | false =>
    apply (p.and b).of_iff
    intro w
    simp [field,signAt,h]
  | true =>
    apply (p.and b.not).of_iff
    intro w
    simp [field,signAt,h]

theorem query_fp (a : Fin 3 → Bool) : FPPred fun z => query z a := by
  have h := (field_fp 0 a).and ((field_fp 1 a).and (field_fp 2 a))
  apply (FPPred.exists_lt ((count_fp.comp payload_fp).div (UnaryFn.const 3)) h).of_iff
  intro z
  simp only [query,pairFst_pair,pairSnd_pair,List.length_replicate]
  exact exists_congr fun j => and_congr_right fun _ => by
    constructor
    · rintro ⟨x,y,z⟩ i
      fin_cases i
      · exact x
      · exact y
      · exact z
    · exact fun all => ⟨all 0,all 1,all 2⟩

theorem address_iff (F : Formula) (x v : ℕ) (hv : v < 2^(width F)) :
    address F x = (Finset.univ.filter fun i : Fin (width F) => v.testBit i.val) ↔
      (names F).idxOf x = v := by
  constructor
  · intro h
    have len : (names F).length=3*F.length := by
      have eq : names F = (literalsOf F).map Literal.index := by
        simp [names,literalsOf,List.map_flatMap]
      rw [eq,List.length_map,literals_length]
    have small : (names F).idxOf x < 2^(width F) := by
      apply lt_of_le_of_lt (List.idxOf_le_length)
      rw [len,width]
      have := Nat.lt_log2_self (n:=3*F.length+1)
      omega
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < width F
    · simpa [address] using Finset.ext_iff.mp h ⟨j,hj⟩
    · have le : 2^(width F) ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_eq_false_of_lt (small.trans_le le),Nat.testBit_eq_false_of_lt (hv.trans_le le)]
  · intro h
    simp [address,h]

theorem lane (F : Formula) (s : Fin 3 → ℕ) (hs : ∀ i, s i < 2^(width F))
    (a : Fin 3 → Bool) (j : ℕ) (hj : j < F.length) (i : Fin 3) :
    field (input F s) j i a ↔ positions (address F) F[j] i=slots F s i ∧ pattern F[j] i=a i := by
  obtain ⟨hi,hl⟩ := triple F j hj i
  have h := first_correct F _ hi
  rw [hl] at h
  have sign : (!signAt (encodeFormula F) (3*j+i.val)) = pattern F[j] i :=
    (Lax641446.FormulaNameWriters.entry reader F (correct_of_eq reader rfl rfl F) j hj i).2
  have p : payload (input F s) = encodeFormula F := payload_block _ _
  rw [field,p,requested_input,h,sign,positions,slots,address_iff _ _ _ (hs i)]

theorem query_iff (F : Formula) (s : Fin 3 → ℕ) (hs : ∀ i, s i < 2^(width F)) (a : Fin 3 → Bool) :
    query (input F s) a ↔ ∃ c ∈ F, positions (address F) c=slots F s ∧ pattern c=a := by
  have p : payload (input F s) = encodeFormula F := payload_block _ _
  rw [query,p,count_correct,Nat.mul_div_cancel_left _ (by decide : 0<3)]
  constructor
  · rintro ⟨j,hj,bits⟩
    have each i := (lane F s hs a j hj i).mp (bits i)
    exact ⟨F[j],List.getElem_mem hj,funext fun i => (each i).1,funext fun i => (each i).2⟩
  · rintro ⟨c,hc,addr,sign⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hc
    exact ⟨j,hj,fun i => (lane F s hs a j hj i).mpr ⟨congrFun addr i,congrFun sign i⟩⟩

theorem decision (a : Fin 3 → Bool) :
    ∃ f : BitString → Bool, Polytime id encodeBool f ∧ ∀ z, query z a ↔ f z=true := by
  obtain ⟨f,hf,eq⟩ := query_fp a
  exact ⟨f,realize _ _ _ _ hf (fun _ => rfl),eq⟩

/--
---
conclusion: Lax641446.FormulaClauseWriters.lookup
---
For each clause, test the three first-occurrence numbers and signs.
The address bound makes equality of the numbers equivalent to equality
of their bit sets. Existence of a matching clause is exactly the
definition of the public Boolean value in every field.
-/
theorem lookup (a : Fin 3 → Bool) :
    ∃ f : BitString → Bool, Polytime id encodeBool f ∧
    ∀ (F : Formula) (s : Fin 3 → ℕ), (∀ i, s i < 2^(width F)) →
      ∀ (K : Type) [Field K], publicValue F (address F) (slots F s) a =
        if f (input F s) then (1:K) else 0 := by
  obtain ⟨f,hf,eq⟩ := decision a
  refine ⟨f,hf,?_⟩
  intro F s hs K _
  have iff := (query_iff F s hs a).symm.trans (eq (input F s))
  unfold publicValue
  by_cases h : f (input F s) = true
  · rw [if_pos (iff.mpr h),if_pos h]
  · rw [if_neg (mt iff.mp h),if_neg h]

end Lax641446Proofs.FormulaClauseWriters
