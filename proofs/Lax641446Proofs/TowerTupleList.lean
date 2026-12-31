import Lax641446.TowerTupleList
import Mathlib.Tactic

namespace Lax641446Proofs.TowerTupleList
open Lax641446.TowerTupleList Lax641446.TowerZeroCount Lax641446.TowerField
open scoped Classical
variable {F K : Type} [Field F] [DecidableEq F] [Field K] [Algebra F K] {q : ℕ}

private theorem unique (e : Fin q ≃ F) (s n : ℕ) : (enumerate e s n).Nodup := by
  have all : (List.ofFn e).Nodup := List.nodup_ofFn.mpr e.injective
  induction n with
  | zero =>
    rw [enumerate]
    exact (all.filter _).map (by intro x y; simp)
  | succ n ih =>
    rw [enumerate,List.nodup_flatMap]
    constructor
    · intro x _
      exact (all.filter _).map (by intro a b; simp)
    · apply List.Pairwise.imp _ (List.nodup_iff_pairwise_ne.mp ih)
      intro xs ys ne z hx hy
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,eq⟩ := List.mem_map.mp hy
      exact ne (List.cons.inj eq).2.symm

variable [Fintype F] [CharP F 2]

/--
---
conclusion: Lax641446.TowerTupleList.listing
---
Filtering the fixed field order retains exactly the good base values
or the allowed successors. No two extensions from distinct parents
coincide, since deleting the head recovers the parent. Each allowed
tuple therefore occurs once.
-/
theorem listing (e : Fin q ≃ F) (s n : ℕ) :
    (enumerate e s n).Nodup ∧ (enumerate e s n).toFinset = Lax641446.TowerPoints.tuples F s n := by
  refine ⟨unique e s n,?_⟩
  have mem (x : F) : x ∈ List.ofFn e := List.mem_ofFn.mpr (e.surjective x)
  have eq (x : F) : Lax641446.TowerPoints.trace F s x = addPoly s x := rfl
  induction n with
  | zero =>
    ext xs
    simp only [enumerate,Lax641446.TowerPoints.tuples,Lax641446.TowerPoints.good,
      List.mem_toFinset,List.mem_map,List.mem_filter,Finset.mem_image,Finset.mem_filter,
      Finset.mem_univ,mem,eq,decide_eq_true_eq]
  | succ n ih =>
    ext ys
    rw [enumerate,Lax641446.TowerPoints.tuples,←ih]
    simp only [List.mem_toFinset,List.mem_flatMap,Lax641446.TowerTupleList.extend,
      List.mem_map,List.mem_filter,mem,Finset.mem_biUnion,Lax641446.TowerPoints.successors,
      Finset.mem_image,Finset.mem_filter,Finset.mem_univ,eq,Lax641446.TowerPoints.rhs,decide_eq_true_eq]

/--
---
conclusion: Lax641446.TowerTupleList.positions
---
The list and the atlas give injective enumerations with the same
range. Match each atlas entry with its unique list index and read
its coordinates in order.
-/
theorem positions (e : Fin q ≃ F) (s n : ℕ) (L : Level K (2^s) n) (D : Atlas F s n L) :
    ∃ num : Positions F s n ≃ Fin (enumerate e s n).length, ∀ i, tuple e s n (num i)=D.tuple i := by
  let xs := enumerate e s n
  obtain ⟨unique,mem⟩ := Lax641446.TowerTupleList.listing e s n
  have covers : xs.toFinset = Finset.univ.image (fun i => List.ofFn (D.tuple i)) :=
    mem.trans (D.coverage.symm.trans (by congr 1; exact Subsingleton.elim _ _))
  have find (j : Positions F s n) : ∃ i, xs.get i=List.ofFn (D.tuple j) := by
    apply List.mem_iff_get.mp
    rw [←List.mem_toFinset,covers]
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  choose num lookup using find
  have bij : Function.Bijective num := by
    constructor
    · intro i j h
      apply D.distinct
      exact (lookup i).symm.trans ((congrArg xs.get h).trans (lookup j))
    · intro i
      have hi : xs.get i ∈ xs.toFinset := List.mem_toFinset.mpr (List.get_mem _ _)
      rw [covers] at hi
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
      exact ⟨j,unique.get_inj_iff.mp ((lookup j).trans hj)⟩
  refine ⟨Equiv.ofBijective num bij,fun j => ?_⟩
  funext i
  change (xs.get (num j))[i.val]?.getD 0=D.tuple j i
  simp only [lookup,List.getElem?_ofFn,dif_pos i.isLt]
  rfl

end Lax641446Proofs.TowerTupleList
