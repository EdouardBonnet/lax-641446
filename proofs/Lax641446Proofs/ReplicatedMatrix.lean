import Lax641446.ReplicatedMatrix
import Mathlib.Tactic

namespace Lax641446Proofs.ReplicatedMatrix
open Lax641446.ReplicatedMatrix Lax641446.ScoreTables Lax641446.GapReduction Lax641446.CompiledInstances Lax641446.KeyExpansion
open Lax641446.WeightReplication Lax641446.Clusters
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem counts (T : Tables) (κ : ℕ) (i : Fin T.keys) : (input T κ).count i=(T.blocks κ).count i := by
  let p := T.retained i
  let K := T.multiplier κ
  change (if 0<p then ⌈(K:ℚ)*p⌉₊ else 1)=copies K (p:ℝ)
  unfold copies
  by_cases pos : 0<p
  · rw [if_pos pos,if_pos (show 0<(p:ℝ) by exact_mod_cast pos)]
    apply Nat.le_antisymm
    · apply Nat.ceil_le.mpr
      have bd := Nat.le_ceil ((K:ℝ)*(p:ℝ))
      exact_mod_cast bd
    · apply Nat.ceil_le.mpr
      exact_mod_cast (Nat.le_ceil ((K:ℚ)*p))
  · rw [if_neg pos,if_neg (show ¬0<(p:ℝ) by exact_mod_cast pos)]

theorem order_eq (T : Tables) (κ : ℕ) : (input T κ).order=(T.blocks κ).order :=
  Finset.sum_congr rfl fun i _ => counts T κ i

private theorem offset (T : Tables) (κ : ℕ) (i : Fin T.keys) (j : Fin ((T.blocks κ).count i)) :
    ((T.blocks κ).number ⟨i,j⟩).val=(input T κ).start i+j.val := by
  have eq := finSigmaFinEquiv_apply (n:=(T.blocks κ).count) ⟨i,j⟩
  refine eq.trans (congrArg (·+j.val) (Finset.sum_congr rfl fun r _ => (counts T κ _).symm))

/--
---
conclusion: Lax641446.ReplicatedMatrix.locate
---
The consecutive numbering of a local copy adds its local index to the
sum of the preceding counts. Every vertex therefore lies in its key's
half-open interval. Any interval containing it supplies a local index
with that vertex as its image, and injectivity determines the key.
-/
theorem locate (T : Tables) (κ : ℕ) (v : Fin (T.blocks κ).order) :
    (input T κ).locate v=some ((T.blocks κ).key v) ∧
    (input T κ).start ((T.blocks κ).key v)=((T.blocks κ).center ((T.blocks κ).key v)).val := by
  let I := input T κ
  let B := T.blocks κ
  let u := B.number.symm v
  have back : B.number u=v := B.number.apply_symm_apply v
  have eqv : v.val=I.start u.1+u.2.val := (congrArg Fin.val back).symm.trans (offset T κ u.1 u.2)
  let contains (i : Fin T.keys) := I.start i≤v.val ∧ v.val<I.start i+I.count i
  have here : contains u.1 := by
    have bound : u.2.val<I.count u.1 := u.2.isLt.trans_eq (counts T κ u.1).symm
    dsimp only [contains]; omega
  have onlyKey (i : Fin T.keys) (yes : contains i) : i=u.1 := by
    have size := counts T κ i
    change I.start i≤v.val ∧ v.val<I.start i+I.count i at yes
    let j : Fin (B.count i) := ⟨v.val-I.start i,lt_of_lt_of_eq (by omega : v.val-I.start i<I.count i) size⟩
    have hit : B.number ⟨i,j⟩=v := Fin.ext ((offset T κ i j).trans (Nat.add_sub_of_le yes.1))
    exact congrArg Sigma.fst (B.number.injective (hit.trans back.symm))
  refine ⟨?_,?_⟩
  · change (List.finRange T.keys).find? (fun i => decide (contains i))=some u.1
    cases found : (List.finRange T.keys).find? (fun i => decide (contains i)) with
    | none =>
      have no := List.find?_eq_none.mp found u.1 (List.mem_finRange _)
      exact False.elim (no (decide_eq_true here))
    | some i =>
      have yes := List.find?_some found
      exact congrArg some (onlyKey i (of_decide_eq_true yes))
  · change I.start u.1= (B.number ⟨u.1,⟨0,B.positive _⟩⟩).val
    exact (offset T κ u.1 ⟨0,B.positive _⟩).symm

theorem cell (T : Tables) (κ : ℕ) (a b c : ℚ≥0) (u v : Fin (T.blocks κ).order) :
    (input T κ).capacity κ a b c u v=(graphAt (T.core κ) a b c).capacity u v := by
  let B := T.blocks κ
  let I := input T κ
  let i := B.key u
  let j := B.key v
  have uu := Lax641446.ReplicatedMatrix.locate T κ u
  have vv := Lax641446.ReplicatedMatrix.locate T κ v
  have aux (i : Fin T.keys) : I.auxiliary i=T.auxiliary κ i := by
    change (if T.retained i=0 then ((input T κ).count i:ℚ)/(input T κ).order else 0)=_
    rw [counts,order_eq]
    rfl
  have core : (T.core κ).graph.capacity u v=
      if u.val=(B.center i).val ∧ v.val=(B.center j).val then T.upper i j+T.tether κ i j else 0 := by
    change B.lift (fun x y => T.upper x y+T.tether κ x y) u v=_
    by_cases h1 : B.center i=u <;> by_cases h2 : B.center j=v <;>
      simp only [Blocks.lift,Blocks.place,show B.key u=i from rfl,show B.key v=j from rfl,h1,h2,ite_true,ite_false,
        ←Fin.ext_iff,(eq_comm (a:=u) (b:=B.center i)),(eq_comm (a:=v) (b:=B.center j)),and_true,and_false]
  unfold Input.capacity
  simp only [uu.1,vv.1]
  rw [uu.2,vv.2]
  change _=(a:ℚ)*(T.core κ).graph.capacity u v+((b:ℚ)+c/B.order)*(arc (T.core κ) u v+arc (T.core κ) v u)
  rw [core,order_eq,aux,aux]
  have ne (u v : Fin B.order) : (u.val≠v.val) ↔ u≠v := Fin.val_ne_iff
  simp only [Tables.tether,i,j,Input.retained,input,arc,ne,←Fin.ext_iff]
  rfl

/--
---
conclusion: Lax641446.ReplicatedMatrix.encode
---
The interval scan gives both keys and representative vertex numbers.
When both positions are representatives, the writer emits the sum of
their upper comparison capacity and tether, multiplied by the scale.
The two directed representative tests give the star contribution.
Tracing the two ranges writes these entries in row-major order, and
the instance encoding adds the prescribed length prefix and threshold.
-/
theorem encode (T : Tables) (κ : ℕ) (a b c : ℚ≥0) (t : ℚ) (ht : 0<t) :
    (input T κ).graph κ a b c=encodeGraph (graphAt (T.core κ) a b c) ∧
      (input T κ).instanceBits κ a b c t=encodeInstance (instanceAt (T.core κ) a b c t ht) := by
  let I := input T κ
  let B := T.blocks κ
  have graph : I.graph κ a b c=encodeGraph (graphAt (T.core κ) a b c) := by
    unfold Input.graph
    rw [show I.order=B.order from order_eq T κ]
    change encodeNat B.order ++ _=encodeNat B.order ++ _
    apply congrArg (encodeNat B.order ++ ·)
    apply congrArg (List.flatMap · (List.finRange B.order))
    funext u
    apply congrArg (List.flatMap · (List.finRange B.order))
    funext v
    exact congrArg encodeRat (cell T κ a b c u v)
  refine ⟨graph,?_⟩
  unfold Input.instanceBits
  rw [graph,order_eq]
  rfl
end
end Lax641446Proofs.ReplicatedMatrix
