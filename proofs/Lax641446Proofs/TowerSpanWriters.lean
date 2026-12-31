import Lax641446.TowerSpanWriters
import Lax641446Proofs.SpanWriters
import Lax641446Proofs.ClauseTableWriters
import Lax641446Proofs.TowerTupleList
import Lax641446Proofs.TowerPoints

namespace Lax641446Proofs.TowerSpanWriters
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.SpanWriters
open Lax641446.FormulaAddresses Lax641446.TowerComputedPencil Lax641446.RankWalk
open Lax641446.TowerSpanWriters Lax641446.TowerTupleList
open Lax641446Proofs.ClauseTableWriters Lax641446Proofs.MatrixEncoding
open Lax641446Proofs.FormulaNameWriters Lax641446Proofs.TowerParameterWriters
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity

theorem degree (s d : ℕ) (pos : 0<s) (hd : 0<d) : (2^s)^(level s d)≤2^s*d := by
  have hr : 1<2^s := Nat.one_lt_pow pos.ne' (by decide)
  cases hn : level s d with
  | zero => rw [pow_zero]; exact hr.le.trans (Nat.le_mul_of_pos_right _ hd)
  | succ h =>
    have previous : h<Nat.clog (2^s) d := by change h<level s d; omega
    rw [pow_succ,Nat.mul_comm (2^s) d]
    exact Nat.mul_le_mul_right _ (Nat.pow_lt_of_lt_clog previous).le

theorem vectors (q s d : ℕ) (pos : 0<s) (hd : 0<d) :
    q^(length q s d) ≤ (2^d)^(q*(q-2^s)*2^s) := by
  apply (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=q)).le _).trans
  rw [←pow_mul,←pow_mul,length]
  apply Nat.pow_le_pow_right (by decide)
  apply (Nat.mul_le_mul_left q (Nat.mul_le_mul_left (q-2^s) (degree s d pos hd))).trans_eq
  ring

theorem fixedPower {u : BitString → ℕ} (hu : UnaryFn u) (k : ℕ) :
    UnaryFn (fun z => (u z)^k) := by
  induction k with
  | zero => simpa using UnaryFn.const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hu

private theorem fromDim (q s : ℕ) (pos : 0<s)
    (dim : BitString → ℕ) (D : UnaryFn dim) (positive : ∀ z, 0<dim z)
    (bound_fp : UnaryFn fun z => 2^dim z)
    (spec : ∀ F, dim (encodeFormula F) = width F) :
    ∃ d m : BitString → ℕ, Polytime id unary d ∧ Polytime id unary m ∧
      Polytime id unary (fun z => q^(m z)) ∧
      ∀ F, d (encodeFormula F)=width F ∧ m (encodeFormula F)=length q s (width F) ∧
        q^(m (encodeFormula F))≤(2*(3*formulaSize F+1))^(q*(q-2^s)*2^s) := by
  have n := (UnaryFn.const (2^s)).clog D
  have N : UnaryFn (fun z => (2^s)^(level s (dim z))) :=
    (UnaryFn.const (2^s)).pow_of_le n ((UnaryFn.const (2^s)).mul D)
      (fun z => degree s _ pos (positive z))
  have m : UnaryFn (fun z => length q s (dim z)) := (UnaryFn.const (q-2^s)).mul N
  have room := (UnaryFn.const q).pow_of_le m (fixedPower bound_fp (q*(q-2^s)*2^s))
    (fun z => vectors q s _ pos (positive z))
  refine ⟨dim,fun z => length q s (dim z),machine_of_unary D,machine_of_unary m,
    machine_of_unary room,fun F => ?_⟩
  have h := spec F
  dsimp only
  rw [h]
  exact ⟨rfl,rfl,(vectors q s _ pos (Lax641446.FormulaAddresses.size F).1).trans
    (Nat.pow_le_pow_left (Lax641446.FormulaAddresses.size F).2 _)⟩

/--
---
conclusion: Lax641446.TowerSpanWriters.parameters
---
The tower degree is at most r times the address width. Thus even
the full set of q-ary vectors of pencil length has size bounded by
a fixed power of the number of addresses. Use truncated powers to
compute this count on every tape.
-/
theorem parameters (q s : ℕ) (pos : 0<s) :
    ∃ d m : BitString → ℕ, Polytime id unary d ∧ Polytime id unary m ∧
      Polytime id unary (fun z => q^(m z)) ∧
      ∀ F, d (encodeFormula F)=width F ∧ m (encodeFormula F)=length q s (width F) ∧
        q^(m (encodeFormula F))≤(2*(3*formulaSize F+1))^(q*(q-2^s)*2^s) := by
  exact fromDim q s pos dim dim_fp (fun _ => Nat.succ_pos _) bound_fp
    (fun F => by rw [dim,count_correct,width])

theorem pull {K : Type} {q : ℕ} {e : Fin q ≃ K} {p : Table K} (hp : Reads e p)
    {src : BitString → BitString} (hs : src ∈ FP) : Reads e (p ∘ src) := by
  obtain ⟨g,hg,eq⟩ := extend hp
  have a := mem_FP_comp (mem_FP_comp payload_fp payload_fp) hs
  have b := mem_FP_comp payload_fp pop_fp
  have h := mem_FP_comp (pair_time (pair_time a b) pop_fp) hg
  apply realize _ _ _ _ h
  intro z
  simpa only [Function.comp_apply,indexCode,encodePair,payload_block,pop_block] using
    eq ((src z.1.1,z.1.2),z.2)

/--
---
conclusion: Lax641446.TowerSpanWriters.labels
---
On a valid formula, the enumerated tuple count agrees with the
pencil length. Use the same enumeration and first-occurrence order
for every target on every tape with that formula. The index and
the size are computed by the bounded matrix comparisons.
-/
theorem labels {K : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (s : ℕ) (pos : 0<s) (size : q=(2^s)^2)
    (p : Table K) (hp : Reads e p)
    (columns : ∀ F (t : Fin (sizeOfList e s (width F))) (i : Fin (width F)),
      p (encodeFormula F) t i=compute e s (width F) t i) :
    ∃ (n : BitString → ℕ) (num : ∀ F, span (compute e s (width F)) ≃ Fin (n (encodeFormula F))),
      Polytime id unary n ∧
      ∀ (src : BitString → BitString) (_source : Polytime id id src) (M : Table K) (_ : Reads e M),
        ∃ out : BitString → ℕ, Polytime id unary out ∧
          ∀ z F, src z=encodeFormula F → ∀ A : span (compute e s (width F)),
            (∀ i j : Fin (width F), A.val i j=M z i j) → out z=(num F A).val := by
  obtain ⟨d,m,hd,hm,hq,spec⟩ := Lax641446.TowerSpanWriters.parameters q s pos
  let n := fun z => Lax641446.SpanWriters.size e (d z) (m z) (p z)
  have hn : Polytime id unary n := (Lax641446.SpanWriters.machines e d m p p hd hm hq hp hp).1
  have card : Fintype.card K=q := (Fintype.card_congr e.symm).trans (Fintype.card_fin _)
  have each (F : Formula) :
      ∃ num : span (compute e s (width F)) ≃ Fin (n (encodeFormula F)),
      ∀ (A : span (compute e s (width F))) (M : ℕ → ℕ → K),
        (∀ i j : Fin (width F), A.val i j=M i j) →
        (num A).val=label e (d (encodeFormula F)) (m (encodeFormula F)) (p (encodeFormula F)) M := by
    have hm' : m (encodeFormula F)=sizeOfList e s (width F) := by
      obtain ⟨nd,ls⟩ := Lax641446.TowerTupleList.listing e s (level s (width F))
      rw [(spec F).2.1,sizeOfList,←List.toFinset_card_of_nodup nd,ls,
        Lax641446.TowerPoints.count K s pos (card.trans size),card]
      rfl
    have he : Lax641446.SpanWriters.size e (width F) (sizeOfList e s (width F)) (p (encodeFormula F)) = n (encodeFormula F) := by
      dsimp only [n]
      rw [(spec F).1,hm']
    have eq : (fun t : Fin (sizeOfList e s (width F)) =>
        fun i : Fin (width F) => p (encodeFormula F) t i) = compute e s (width F) :=
      funext fun t => funext (columns F t)
    have res := Lax641446.SpanWriters.numbering e (width F) (sizeOfList e s (width F)) (p (encodeFormula F))
    let P := fun u : Fin (sizeOfList e s (width F)) → Fin (width F) → K =>
      ∃ num : span u ≃ Fin (Lax641446.SpanWriters.size e (width F)
        (sizeOfList e s (width F)) (p (encodeFormula F))),
      ∀ (A : span u) (M : ℕ → ℕ → K), (∀ i j : Fin (width F), A.val i j=M i j) →
        (num A).val=label e (width F) (sizeOfList e s (width F)) (p (encodeFormula F)) M
    obtain ⟨num,correct⟩ := (congrArg P eq).mp res
    refine ⟨num.trans (finCongr he),fun A M matchA => ?_⟩
    rw [(spec F).1,hm']
    exact correct A M matchA
  choose num ok using each
  refine ⟨n,num,hn,?_⟩
  intro src source M hM
  obtain ⟨g,hg,eq⟩ := extend source
  have hs : src ∈ FP := mem_FP_of_eq hg eq
  have run := (Lax641446.SpanWriters.machines e (d ∘ src) (m ∘ src) (p ∘ src) M
    (machine_of_unary ((unary_of_machine hd).comp hs))
    (machine_of_unary ((unary_of_machine hm).comp hs))
    (machine_of_unary ((unary_of_machine hq).comp hs)) (pull hp hs) hM).2
  refine ⟨_,run,fun z F hz A matchA => ?_⟩
  simp only [Function.comp_apply,hz]
  exact (ok F A (M z) matchA).symm

end Lax641446Proofs.TowerSpanWriters
