import Lax641446.TowerEquationList
import Lax641446Proofs.RowElimination
import Lax641446Proofs.TowerMatrixCode
import Mathlib.Tactic

namespace Lax641446Proofs.TowerEquationList
set_option backward.isDefEq.respectTransparency false
open Lax641446.RowElimination Lax641446.TowerMatrixCode Lax641446.TowerGroundMatrix
open Lax641446.TowerNegativeRows Lax641446.TowerTupleList Lax641446.EvaluationPencil
open Lax641446.TowerEquationList Lax641446.TowerCompanion
variable {F : Type} [Field F] [DecidableEq F] {q r : ℕ}

theorem places_iff (e : Fin q ≃ F) (r : ℕ) (u : Option F) :
    u ∈ places e r ↔ ∀ a, u=some a → a^r=a := by
  cases u with
  | none => simp [places]
  | some a =>
    simp [places,List.mem_filter,e.surjective a]

theorem block_iff (pos : 0<r) (n q H : ℕ) (u : Option F) (x : Row F (r^n*width r H)) :
    (∀ a ∈ (List.finRange (r^n)).flatMap (rows pos n q H u), dot a x=0) ↔
      block (n:=n) (w:=width r H) pos q H (pole r u) u x := by
  constructor
  · intro assm j i
    obtain ⟨k,rfl⟩ := (finFunctionFinEquiv.symm : Fin (r^n) ≃ Index r n).surjective j
    have h := assm _ (List.mem_flatMap.mpr ⟨k,List.mem_finRange k,
      List.mem_ofFn.mpr ⟨i,rfl⟩⟩)
    simpa [dot] using h
  · intro assm a ha
    obtain ⟨k,_,ha⟩ := List.mem_flatMap.mp ha
    unfold rows at ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    simpa [dot] using assm (finFunctionFinEquiv.symm k) i

/--
---
conclusion: Lax641446.TowerEquationList.system
---
The field order enumerates every exceptional point and the separate
initial entry tests infinity. The base-r indices cover all monomials,
and each block lists all its forbidden exponents. Apply elimination.
-/
theorem system [Fintype F] (e : Fin q ≃ F) (pos : 0<r) (n H : ℕ) (x : Row F (r^n*width r H)) :
    x ∈ space (solve (equations e pos n H)) ↔ test pos n H x=true := by
  let : Decidable (constraints pos n H x) := by unfold constraints block; dsimp only; infer_instance
  have card : Fintype.card F = q := (Fintype.card_congr e.symm).trans (Fintype.card_fin _)
  rw [(Lax641446.RowElimination.kernel _).2,test,decide_eq_true_iff]
  unfold constraints
  rw [card]
  constructor
  · intro h u hu
    apply (block_iff pos n q H u x).mp
    exact fun a ha => h a (List.mem_flatMap.mpr ⟨u,(places_iff e r u).mpr hu,ha⟩)
  · intro h a ha
    obtain ⟨u,hu,ha⟩ := List.mem_flatMap.mp ha
    exact (block_iff pos n q H u x).mpr (h u ((places_iff e r u).mp hu)) a ha

def evaluation (e : Fin q ≃ F) (s n : ℕ) :
    Row F (dimension (2^s) n) →ₗ[F] Row F (enumerate e s n).length where
  toFun := values e s n
  map_add' x y := by
    funext j
    simp [dimension,values,Lax641446.TowerMatrixValues.evaluate,add_mul,Finset.sum_add_distrib]
  map_smul' c x := by
    funext j
    simp [dimension,values,Lax641446.TowerMatrixValues.evaluate,mul_assoc,Finset.mul_sum]

/--
---
conclusion: Lax641446.TowerEquationList.span_bound
---
The output span is the linear image of the equation kernel. Its
description coincides with the evaluation code, so its dimension
and quadratic norm bounds follow from the matrix theorem.
-/
theorem span_bound [Fintype F] [CharP F 2] (e : Fin q ≃ F) (s : ℕ) (positive : 0<s)
    (size : Fintype.card F=(2^s)^2) (n : ℕ) (room : 2^s+1<Fintype.card F-2^s)
    (rate : ℝ) (budget : 2*((2^s:ℕ)+1:ℕ)≤rate*(Fintype.card F-2^s:ℕ)) :
    let C := space (generators e s n)
    (generators e s n).length=dimension (2^s) n ∧
      (2^s)^n ≤ Module.finrank F C ∧ NormControl C rate := by
  obtain ⟨C,rank,norm,mem⟩ := Lax641446.TowerMatrixCode.code e s positive size n room rate budget
  let A := equations e (by positivity : 0<2^s) n (bound (2^s) n)
  have eq : space (generators e s n) = C := by
    simp only [generators,RowElimination.tabulate_eq]
    change space ((solve A).map (evaluation e s n)) = _
    rw [RowElimination.space_map]
    ext y
    rw [mem,Submodule.mem_map]
    apply exists_congr
    intro x
    rw [show x ∈ space (solve A) ↔ _ from Lax641446.TowerEquationList.system e _ n _ x]
    exact and_congr_right fun _ => eq_comm
  refine ⟨?_,eq.symm ▸ rank,eq.symm ▸ norm⟩
  dsimp only [generators]
  rw [List.length_map]
  exact (Lax641446.RowElimination.kernel A).1

end Lax641446Proofs.TowerEquationList
