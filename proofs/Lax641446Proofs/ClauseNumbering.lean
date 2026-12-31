import Lax641446.ClauseNumbering
import Lax641446Proofs.ClauseSubsetSums
import Lax641446Proofs.FormulaClauseWriters
import Lax641446Proofs.FormulaAddresses

namespace Lax641446Proofs.ClauseNumbering
open Lax641446.ClauseInterpolation Lax641446.MinorSlack Lax641446.GapReduction
open Lax641446.FormulaAddresses Lax641446.ClauseNumbering Lax641446.ClauseGates
open Lax641446.ClauseSubsetSums

variable {d : ℕ} {K : Type} [Field K]

theorem bijective (d : ℕ) : Function.Bijective (subset (d:=d)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y h
    funext i
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j<d
    · simpa [subset] using Finset.ext_iff.mp h (i,⟨j,hj⟩)
    · have le := Nat.pow_le_pow_right (by decide : 0<2) (le_of_not_gt hj)
      rw [Nat.testBit_eq_false_of_lt ((x i).isLt.trans_le le),
        Nat.testBit_eq_false_of_lt ((y i).isLt.trans_le le)]
  · simp [Index,Triple,←pow_mul,mul_comm]

/--
---
conclusion: Lax641446.ClauseNumbering.indices
---
Equality of subsets forces equality of every bit of each of the
three numbers. The two finite sets have equal cardinality. Cube the
address space bound to bound this common cardinality.
-/
theorem indices (F : Formula) :
    Function.Bijective (subset (d:=width F)) ∧
      Fintype.card (Index (width F)) ≤ (2*(3*formulaSize F+1))^3 := by
  refine ⟨bijective _,?_⟩
  simpa only [Index,Fintype.card_fun,Fintype.card_fin] using
    Nat.pow_le_pow_left (Lax641446.FormulaAddresses.size F).2 3

theorem sum_over (f : Finset (Triple (Fin d)) → K) :
    ∑ x : Index d, f (subset x) = ∑ t, f t :=
  Fintype.sum_equiv (Equiv.ofBijective subset (bijective d)) _ _ (fun _ => rfl)

theorem sum_subsets (x : Index d) (f : Finset (Triple (Fin d)) → K) :
    subsum x (fun y => f (subset y)) = ∑ t ∈ (subset x).powerset, f t := by
  have eq : (subset x).powerset = Finset.univ.filter (fun t => t ⊆ subset x) := by
    ext t
    simp
  rw [eq,Finset.sum_filter]
  exact sum_over (fun t => if t ⊆ subset x then f t else 0)

theorem sum_rows {I : Type} [DecidableEq I] (s : Finset I) (A : Mat I K) :
    (∑ t ∈ s.powerset, ∏ j ∈ s, ∑ i ∈ t, A i j) =
      sumDet (fun (i j : s) => A i j) := by
  let e : s ↪ I := Function.Embedding.subtype _
  symm
  unfold sumDet
  apply Finset.sum_bij (fun t _ => t.map e)
  · intro t _
    apply Finset.mem_powerset.mpr
    intro i hi
    obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hi
    exact k.property
  · exact fun _ _ _ _ eq => Finset.map_injective e eq
  · intro t ht
    have h := Finset.mem_powerset.mp ht
    refine ⟨t.subtype (· ∈ s),Finset.mem_univ _,?_⟩
    ext i
    rw [Finset.mem_map]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact Finset.mem_subtype.mp hj
    · intro hi
      exact ⟨⟨i,h hi⟩,Finset.mem_subtype.mpr hi,rfl⟩
  · intro t _
    rw [←Finset.prod_coe_sort s (fun j => ∑ i ∈ t.map e, A i j)]
    apply Finset.prod_congr rfl
    intro j _
    rw [Finset.sum_map]
    rfl

theorem minor_eq (A : Mat (Triple (Fin d)) K) (x : Index d) :
    minor A x = sumDet (fun (i j : subset x) => A i j) :=
  (sum_subsets x (fun t => ∏ j ∈ subset x, ∑ i ∈ t, A i j)).trans (sum_rows _ _)

/--
---
conclusion: Lax641446.ClauseNumbering.compute
---
Number the rows of each principal minor by their original indices.
Both subset sums can now use triples of address numbers, accepting
only submasks. For the coefficient sum use the Boolean table reader
on these numbers.
-/
theorem compute (a : Pattern) :
    ∃ f : BitString → Bool, Polytime id encodeBool f ∧
      ∀ (F : Formula) (K : Type) [Field K] [CharP K 2] (A : Mat (Triple (Fin (width F))) K),
        evaluate F f A=publicTable F (address F) a A := by
  obtain ⟨f,hf,table⟩ := Lax641446.FormulaClauseWriters.lookup a
  refine ⟨f,hf,?_⟩
  intro F K _ _ A
  let t := fun s => publicValue (K:=K) F (address F) (slots s) a
  have vals (y : Index (width F)) : t (subset y) =
      if f (Lax641446.FormulaClauseWriters.input F fun i => (y i).val) then 1 else 0 := by
    have h : slots (subset y) = Lax641446.FormulaClauseWriters.slots F (fun i => (y i).val) := by
      funext i
      ext j
      simp [slots,subset,Lax641446.FormulaClauseWriters.slots]
    unfold t
    rw [h]
    exact table F _ (fun i => (y i).isLt) K
  rw [Lax641446.ClauseSubsetSums.formula,←sum_over]
  unfold evaluate
  apply Finset.sum_congr rfl
  intro x _
  simp only [←vals,minor_eq]
  exact congrArg (· * _) (sum_subsets x t)

end Lax641446Proofs.ClauseNumbering
