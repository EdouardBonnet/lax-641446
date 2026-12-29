import Lax641446.AddressReaders

/-!
---
title: Reading every padded matrix query and evaluating its expression
type: construction
---
Fix the type of test. Given readers for the independent parameters
and the uniform base, compute the matrix at each of the 22 positions
and the discrepancy for any fixed vector of field answers.
-/
namespace Lax641446.ExpressionReaders
open Lax641446.GapReduction Lax641446.FormulaAddresses Lax641446.BlockIndex
open Lax641446.ComputedTests Lax641446.MatrixQuestions Lax641446.QueryLists
open Lax641446.TowerComputedPencil Lax641446.AddressReaders Lax641446.FieldLoops
noncomputable section
open scoped Classical

variable {K : Type} [Field K] [Fintype K] {q s : ℕ} {e : Fin q ≃ K} {μ : ℝ}

abbrev Param (e : Fin q ≃ K) (s : ℕ) (F : Formula) (t : Kind K) :=
  Parameters (compute e s (width F)) t

def Read {α : Type} (c : α → BitString) (F : α → Formula) (e : Fin q ≃ K) (s : ℕ) :
    (t : Kind K) → (∀ x, Param e s (F x) t) → Prop
  | .clause _,_ => True
  | .invariance,v => Entry c F (fun x => (v x).val)
  | .additive _ _,v => BankReads c F (fun x => (v x).1) ∧ BankReads c F (fun x => (v x).2)
  | .homogeneous _ _ _,v => BankReads c F v

def expr (D : Data e s μ) (F : Formula) (t : Kind K) (v : Param e s F t) :=
  expression _ (D.standard F) ⟨0,Nat.succ_pos _⟩ F (address F) t v

axiom compile [CharP K 2] (D : Data e s μ) {α : Type} (c : α → BitString)
    (F : α → Formula) (src : Polytime c encodeFormula F) (t : Kind K)
    (v : ∀ x, Param e s (F x) t) (hv : Read c F e s t v)
    (A : ∀ x, Mat e s (F x)) (ha : Entry c F A) :
    (∀ i : Fin 22, Entry c F (fun x => (expr D (F x) t (v x)).padded i (A x))) ∧
    ∀ a : Fin 22 → K, Polytime c (code e.symm) (fun x =>
      (expr D (F x) t (v x)).result (A x) (takeAnswer (present D (F x)) 22 a))

end
end Lax641446.ExpressionReaders
