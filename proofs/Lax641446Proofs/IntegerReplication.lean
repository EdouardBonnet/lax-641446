import Lax641446.IntegerReplication
import Lax641446Proofs.ReplicatedMatrix
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Tactic

namespace Lax641446Proofs.IntegerReplication
open Lax641446.IntegerReplication Lax641446.ReplicatedMatrix Lax641446.ScoreTables
noncomputable section

private theorem ceil_fraction (a b : ℕ) (hb : 0<b) : ⌈((a:ℚ)/b)⌉₊=(a+b-1)/b := by
  rw [←Nat.ceilDiv_eq_add_pred_div]
  have spec (m : ℕ) : ⌈((a:ℚ)/b)⌉₊≤m ↔ a ⌈/⌉ b≤m := by
    rw [Nat.ceil_le,div_le_iff₀ (show (0:ℚ)<b by exact_mod_cast hb),ceilDiv_le_iff_le_smul hb]
    change (a:ℚ)≤(m:ℚ)*b ↔ a≤b*m
    rw [Nat.mul_comm b m]
    exact_mod_cast (Iff.rfl : a≤m*b ↔ a≤m*b)
  exact le_antisymm ((spec _).2 le_rfl) ((spec _).1 le_rfl)

private theorem count {R : Table} {I : Input} (h : Describes R I) (i : Fin I.keys) : R.count i=I.count i := by
  unfold Table.count Input.count
  rw [h.retained]
  have pos : (0:ℚ)<R.mass := by exact_mod_cast h.mass_pos
  by_cases z : R.demand i=0
  · simp [z]
  · have n : (0:ℚ)<R.demand i := by exact_mod_cast Nat.pos_of_ne_zero z
    rw [if_neg z,if_pos (div_pos n pos),←mul_div_assoc,←Nat.cast_mul,ceil_fraction _ _ h.mass_pos,h.multiplier]

private theorem start {R : Table} {I : Input} (h : Describes R I) (i : Fin I.keys) : R.start i=I.start i := by
  rw [Table.start,←Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun j _ => count h (j.castLE i.isLt.le))

private theorem order {R : Table} {I : Input} (h : Describes R I) : R.order=I.order := by
  rw [Table.order,Table.start,h.keys,←Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun j _ => count h j)

private theorem index_of_found {k : ℕ} (p : ℕ → Bool) (i : Fin k)
    (hit : (List.finRange k).find? (fun j => p j.val)=some i) : (List.range k).findIdx p=i.val := by
  have range_eq : (List.finRange k).map Fin.val=List.range k := by apply List.ext_getElem <;> simp
  rw [←range_eq,List.findIdx_map]
  rw [List.find?_eq_getElem?_findIdx] at hit
  obtain ⟨hi,found⟩ := List.getElem?_eq_some_iff.mp hit
  simpa only [List.getElem_finRange,Fin.val_cast,Function.comp_def] using congrArg Fin.val found

private theorem key {R : Table} {I : Input} (h : Describes R I) {v : ℕ} {i : Fin I.keys}
    (found : I.locate v=some i) : R.key v=i.val := by
  unfold Table.key
  rw [h.keys]
  apply index_of_found
  convert found using 1
  unfold Input.locate
  congr 1
  funext j
  simp only [start h,count h]

/--
---
conclusion: Lax641446.IntegerReplication.population
---
A positive numerator has the same integer ceiling in the normalized
rational distribution and in the integer division. Zero numerators
give one vertex. The prefix sums therefore coincide. The first
half-open interval containing a vertex gives its key and its center.
-/
theorem population {T : Tables} {κ : ℕ} (R : Table) (h : Describes R (input T κ)) :
    R.order=(T.blocks κ).order ∧ ∀ v : Fin (T.blocks κ).order,
      R.key v=((T.blocks κ).key v).val ∧ R.start (R.key v)=((T.blocks κ).center ((T.blocks κ).key v)).val := by
  refine ⟨(order h).trans (Lax641446Proofs.ReplicatedMatrix.order_eq T κ),?_⟩
  intro v
  have found := Lax641446.ReplicatedMatrix.locate T κ v
  have k := key h found.1
  exact ⟨k,k ▸ (start h _).trans found.2⟩

/--
---
conclusion: Lax641446.IntegerReplication.capacity
---
The common denominator is the product of the scale denominator,
the comparison denominator, the vertex count and the retained
numerator sum. Clearing these factors gives the integer comparison,
tether and star contributions in the numerator.
-/
theorem capacity {T : Tables} {κ : ℕ} (R : Table) (h : Describes R (input T κ))
    (s : Scales) (hs : 0<s.denominator) (u v : Fin (T.blocks κ).order) :
    (R.numerator s κ u v:ℚ)/R.denominator s =
      (input T κ).capacity κ ((s.comparison:ℚ)/s.denominator) ((s.base:ℚ)/s.denominator) ((s.light:ℚ)/s.denominator) u v := by
  let I := input T κ
  replace h : Describes R I := h
  let i : Fin I.keys := (T.blocks κ).key u
  let j : Fin I.keys := (T.blocks κ).key v
  have fp := Lax641446.IntegerReplication.population R h
  have ku : R.key u=i.val := (fp.2 u).1
  have kv : R.key v=j.val := (fp.2 v).1
  have aux (k : Fin I.keys) : I.auxiliary k=(R.slack k:ℚ)/R.order := by
    unfold Input.auxiliary Table.slack
    rw [h.retained k,←count h k,←order h]
    have nz : (R.mass:ℚ)≠0 := by exact_mod_cast h.mass_pos.ne'
    by_cases z : R.demand k=0 <;> simp [z,nz]
  have npos : 0<R.order := (fp.1.symm) ▸ (lt_of_lt_of_le (by decide : 0<2) (T.core κ).graph.two_le)
  have N : (R.order:ℚ)≠0 := by exact_mod_cast npos.ne'
  have L : (R.mass:ℚ)≠0 := by exact_mod_cast h.mass_pos.ne'
  have D : (s.denominator:ℚ)≠0 := by exact_mod_cast hs.ne'
  have E : (R.comparisonDen:ℚ)≠0 := by exact_mod_cast h.comparison_pos.ne'
  change _=I.capacity κ _ _ _ u v
  unfold Input.capacity
  rw [(Lax641446.ReplicatedMatrix.locate T κ u).1,(Lax641446.ReplicatedMatrix.locate T κ v).1]
  dsimp only
  change _=_*(if u.val=I.start i ∧ v.val=I.start j then I.upper i j+2*(κ:ℚ)*(I.auxiliary i*I.retained j+I.auxiliary j*I.retained i) else 0)+
    (_+_/I.order)*((if u.val≠v.val ∧ I.start i=v.val then 1 else 0)+(if v.val≠u.val ∧ I.start j=u.val then 1 else 0))
  rw [←start h i,←start h j,h.upper i j,aux i,aux j,h.retained i,h.retained j,←order h]
  unfold Table.numerator Table.denominator Table.arc
  simp only [ku,kv,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,apply_ite Nat.cast]
  push_cast
  by_cases both : u.val=R.start i ∧ v.val=R.start j <;> simp only [both,true_and,if_true,if_false]
  all_goals field_simp [D,E,N,L]
  all_goals ring
end
end Lax641446Proofs.IntegerReplication
