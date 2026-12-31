import Lax641446.TowerTupleWriters
import Lax641446Proofs.TowerSpanWriters
import Lax641446Proofs.MatrixIteration

namespace Lax641446Proofs.TowerTupleWriters
open Lax641446.GapReduction Lax641446.SpanWriters Lax641446.FormulaAddresses
open Lax641446.TowerComputedPencil Lax641446.TowerTupleList Lax641446.MatrixIteration
open Lax641446Proofs.MatrixEncoding Lax641446Proofs.SpanWriters Lax641446Proofs.FieldLoops
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
open Lax641446.TowerPoints

variable {K : Type} [Field K] [DecidableEq K] {q : ℕ}

def roots (e : Fin q ≃ K) (s : ℕ) (x : K) :=
  (List.ofFn e).filter fun y => decide (addPoly s y=x^(2^s+1)/addPoly s x)

def child (e : Fin q ≃ K) (s : ℕ) (x : K) (b : ℕ) :=
  ((roots e s x)[b]?).getD 0

def base (e : Fin q ≃ K) (s : ℕ) (j : ℕ) : K :=
  ((enumerate e s 0)[j % (q+1)]?.getD []).headD 0

def start (e : Fin q ≃ K) (s : ℕ) : Table K := fun _ j _ => base e s j

def update (e : Fin q ≃ K) (s : ℕ) : Step K := fun _ _ B j i =>
  let a := j / (2^s)
  if i=0 then child e s (B a 0) (j % (2^s)) else B a (i-1)

theorem flat {α β : Type} (f : α → List β) {L : List α} {r b : ℕ}
    (sizes : ∀ x ∈ L, (f x).length=r) (hb : b<r) (a : ℕ) (ha : a<L.length) :
    (L.flatMap f)[b + a*r]? = (f L[a])[b]? := by
  induction L generalizing a with
  | nil => simp at ha
  | cons x xs ih =>
    have len := sizes x (by simp)
    rw [List.flatMap_cons]
    cases a with
    | zero => simp [List.getElem?_append_left (show b < (f x).length by omega)]
    | succ a =>
      rw [List.getElem_cons_succ,Nat.succ_mul,←Nat.add_assoc,
        List.getElem?_append_right (by omega),len,Nat.add_sub_cancel]
      exact ih (fun y h => sizes y (by simp [h])) a (by simpa using ha)

variable [Fintype K] [CharP K 2]

theorem cardinal (e : Fin q ≃ K) (s : ℕ) (pos : 0<s) (size : q=(2^s)^2) (n : ℕ) :
    (enumerate e s n).length=(q-2^s)*(2^s)^n := by
  have card : Fintype.card K=q := (Fintype.card_congr e.symm).trans (Fintype.card_fin _)
  obtain ⟨nd,h⟩ := Lax641446.TowerTupleList.listing e s n
  rw [←List.toFinset_card_of_nodup nd,h,Lax641446.TowerPoints.count K s pos (card.trans size),card]

theorem rootset (e : Fin q ≃ K) (s : ℕ) (x : K) :
    (roots e s x).toFinset=successors K s x := by
  have mem (y : K) : y ∈ List.ofFn e := List.mem_ofFn.mpr (e.surjective y)
  ext y
  simp [roots,successors,rhs,mem,show ∀ z : K, trace K s z=addPoly s z from fun _ => rfl]

theorem branching (e : Fin q ≃ K) (s : ℕ) (pos : 0<s) (size : q=(2^s)^2)
    (n : ℕ) (xs : List K) (hx : xs ∈ enumerate e s n) :
    (roots e s (xs.headD 0)).length=2^s := by
  have card : Fintype.card K=q := (Fintype.card_congr e.symm).trans (Fintype.card_fin _)
  have split := (Lax641446.TowerPoints.split K s pos (card.trans size)).2
  have goodHead : xs.headD 0 ∈ good K s := by
    induction n generalizing xs with
    | zero =>
      obtain ⟨x,hm,rfl⟩ := List.mem_map.mp hx
      simp only [good,Finset.mem_filter,Finset.mem_univ,true_and]
      exact of_decide_eq_true (List.mem_filter.mp hm).2
    | succ n ih =>
      obtain ⟨ys,hy,hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨y,hm,rfl⟩ := List.mem_map.mp hx
      have mem : y ∈ successors K s (ys.headD 0) := by
        rw [←rootset e,List.mem_toFinset]
        exact hm
      exact (split _ (ih _ hy)).2 mem
  have nd : (roots e s (xs.headD 0)).Nodup := (List.nodup_ofFn.mpr e.injective).filter _
  rw [←List.toFinset_card_of_nodup nd,rootset,(split _ goodHead).1]

theorem parent (e : Fin q ≃ K) (s : ℕ) (pos : 0<s) (size : q=(2^s)^2)
    (n j : ℕ) (hj : j<(enumerate e s (n+1)).length) :
    ∃ h : j/(2^s) < (enumerate e s n).length,
      (enumerate e s (n+1))[j] =
        let xs := (enumerate e s n)[j/(2^s)]
        child e s (xs.headD 0) (j%(2^s)) :: xs := by
  have hr : 0<2^s := by positivity
  have h : j/(2^s) < (enumerate e s n).length := by
    rw [Nat.div_lt_iff_lt_mul hr,cardinal e s pos size]
    rwa [cardinal e s pos size,pow_succ,←Nat.mul_assoc] at hj
  let xs := (enumerate e s n)[j/(2^s)]
  have len := branching e s pos size n xs (List.getElem_mem h)
  have sizes (ys : List K) (hy : ys ∈ enumerate e s n) :
      (Lax641446.TowerTupleList.extend (List.ofFn e) s ys).length=2^s := by
    rw [Lax641446.TowerTupleList.extend,List.length_map]
    exact branching e s pos size n ys hy
  have lookup := flat _ sizes (Nat.mod_lt j hr) _ h
  rw [Nat.mul_comm (j / 2^s),Nat.mod_add_div,←enumerate,List.getElem?_eq_getElem hj] at lookup
  have hb : j%2^s < (roots e s (xs.headD 0)).length := by rw [len]; exact Nat.mod_lt j hr
  change some _ = ((roots e s (xs.headD 0)).map (· :: xs))[j%2^s]? at lookup
  rw [List.getElem?_map,List.getElem?_eq_getElem hb,Option.map_some] at lookup
  refine ⟨h,?_⟩
  change _ = child e s (xs.headD 0) (j%2^s) :: xs
  rw [child,List.getElem?_eq_getElem hb]
  exact Option.some.inj lookup

theorem represents (e : Fin q ≃ K) (s : ℕ) (pos : 0<s) (size : q=(2^s)^2)
    (z : BitString) (n : ℕ) (j : Fin (enumerate e s n).length) (i : Fin (n+1)) :
    applySteps (start e s) (update e s) z n j i=tuple e s n j i := by
  induction n with
  | zero =>
    have small : j.val<q+1 := by
      have h := cardinal e s pos size 0
      rw [pow_zero,mul_one] at h
      exact j.isLt.trans_le (h.le.trans ((Nat.sub_le _ _).trans (Nat.le_succ _)))
    have hi : i=0 := by ext; simp
    simp only [applySteps,start,base,Nat.mod_eq_of_lt small,List.getElem?_eq_getElem j.isLt,
      Option.getD_some,tuple,hi,Fin.val_zero]
    exact (show ∀ a : List K, a.headD 0=(a[0]?).getD 0 by intro a; cases a <;> rfl) _
  | succ n ih =>
    obtain ⟨h,eq⟩ := parent e s pos size n j j.isLt
    let a : Fin (enumerate e s n).length := ⟨j.val/(2^s),h⟩
    let xs := (enumerate e s n).get a
    have recEq (b : Fin (n+1)) :
        applySteps (start e s) (update e s) z n (j.val/2^s) b = (xs[b.val]?).getD 0 := ih a b
    have h' : (enumerate e s (n+1)).get j=child e s (xs.headD 0) (j.val%2^s) :: xs := eq
    cases i using Fin.cases with
    | zero =>
      have zero := recEq 0
      simp only [Fin.val_zero] at zero
      simp only [tuple,h',Fin.val_zero,List.getElem?_cons_zero,Option.getD_some,
        applySteps,update,if_true,zero]
      cases xs <;> rfl
    | succ i =>
      simp only [tuple,h',Fin.val_succ,List.getElem?_cons_succ,
        applySteps,update,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
      exact recEq i

/--
---
conclusion: Lax641446.TowerTupleWriters.coordinates
---
The good bases and the successors at each good head have the
prescribed cardinalities. The list index therefore splits into
the parent and the position in the next fixed field table. The
iteration keeps the final rectangle throughout, reading only the
parent row and shifting its old coordinates by one place.
-/
theorem coordinates {K : Type} [Field K] [DecidableEq K] [Fintype K] [CharP K 2] {q : ℕ}
    (e : Fin q ≃ K) (s : ℕ) (pos : 0<s) (size : q=(2^s)^2) :
    ∃ V : Table K, Reads e V ∧ ∀ F (t : Fin (sizeOfList e s (width F)))
      (i : Fin (level s (width F)+1)),
      V (encodeFormula F) t i=tuple e s (level s (width F)) t i := by
  obtain ⟨_,m,_,hm,_,spec⟩ := Lax641446.TowerSpanWriters.parameters q s pos
  obtain ⟨n,hn,eq⟩ := TowerParameterWriters.machineLevel (2^s)
  have init : Reads e (start e s) := by
    apply MatrixTape.toReads
    intro u j i hu hj hi
    exact Fast.bounded (hj.mod (UnaryFn.const (q+1))) (q+1)
      (fun _ => Nat.mod_lt _ (by omega)) (fun k => ((enumerate e s 0)[k]?.getD []).headD 0)
  have localStep (z : BitString) (t : ℕ) (B C : Grid K) (h : agree (m z) (n z+1) B C) :
      agree (m z) (n z+1) (update e s z t B) (update e s z t C) := by
    intro j hj i hi
    have le := (Nat.div_le_self j (2^s)).trans_lt hj
    rw [update,update,h _ le 0 (by omega),h _ le (i-1) (by omega)]
  have next (u : BitString → BitString) (t : BitString → ℕ) (B : Table K)
      (_ : Polytime id id u) (_ : Polytime id Lax641446.MatrixEncoding.unary t)
      (hb : Reads e B) : Reads e (fun z => update e s (u z) (t z) (B z)) := by
    apply MatrixTape.toReads
    intro v j i hv hj hi
    have ha := hj.div (UnaryFn.const (2^s))
    have x := access hb hv ha (UnaryFn.const 0)
    have y := Fast.bounded (hj.mod (UnaryFn.const (2^s))) (2^s)
      (fun _ => Nat.mod_lt _ (by positivity)) (fun b x => child e s x b)
    exact Fast.ite (FPPred.eq hi (UnaryFn.const 0)) (Fast.bin (fun f x => f x) y x)
      (access hb hv ha (hi.sub (UnaryFn.const 1)))
  obtain ⟨B,hB,correct⟩ := Lax641446.MatrixIteration.run e m (fun z => n z+1) n (start e s) (update e s)
    hm (machine_of_unary (hn.add (UnaryFn.const 1))) (machine_of_unary hn) init localStep next
  refine ⟨B,hB,fun F t i => ?_⟩
  have h := correct (encodeFormula F)
  have he : n (encodeFormula F) = level s (width F) := eq F
  have hm' : m (encodeFormula F) = sizeOfList e s (width F) :=
    (spec F).2.1.trans (cardinal e s pos size _).symm
  rw [he,hm'] at h
  exact (h _ t.isLt _ i.isLt).trans (represents e s pos size _ _ t i)

end Lax641446Proofs.TowerTupleWriters
