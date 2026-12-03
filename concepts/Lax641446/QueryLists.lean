import Lax641446.FieldQuestions

/-!
---
title: Finite field-query lists for the matrix tests
type: construction
---
A query uses a permutation of a uniform base. Combining two expressions
concatenates their lists and keeps repeated entries. After padding to a
common arity, the compiled law has uniform query marginals and its
rejection probability equals the original expression's nonzero probability.
-/
namespace Lax641446.QueryLists
open Lax641446.MaskedParity Lax641446.FieldQuestions Lax641446.ExteriorSelection
open Lax641446.EntropyRounding Lax641446.PrefixLaws Lax641446.CleanRelations Lax641446.FourCalibration
open scoped Classical BigOperators
noncomputable section
variable {V K : Type}

structure Expr (V K : Type) where
  arity : ℕ
  location : Fin arity → Equiv.Perm V
  result : V → (Fin arity → K) → K

def Expr.run (E : Expr V K) (P : V → K) (x : V) := E.result x (fun i => P (E.location i x))

def literal (f : V → K) : Expr V K := ⟨0,Fin.elim0,fun x _ => f x⟩

def lookup (t : Equiv.Perm V) : Expr V K := ⟨1,fun _ => t,fun _ v => v 0⟩

def Expr.map (E : Expr V K) (f : K → K) : Expr V K :=
  ⟨E.arity,E.location,fun x v => f (E.result x v)⟩

def Expr.join (E F : Expr V K) (op : K → K → K) : Expr V K where
  arity := E.arity+F.arity
  location := Fin.addCases E.location F.location
  result x v := op (E.result x (fun i => v (Fin.castAdd F.arity i))) (F.result x (fun j => v (Fin.natAdd E.arity j)))

def Expr.atPerm (E : Expr V K) (t : Equiv.Perm V) : Expr V K :=
  ⟨E.arity,fun i => t.trans (E.location i),fun x => E.result (t x)⟩

def Expr.padded (E : Expr V K) {n : ℕ} (i : Fin n) : Equiv.Perm V :=
  if h : i.val<E.arity then E.location ⟨i.val,h⟩ else Equiv.refl _

axiom join_run (E F : Expr V K) (op : K → K → K) (P : V → K) (x : V) :
    (E.join F op).run P x = op (E.run P x) (F.run P x)

variable {b : ℕ} (P : Presentation b) {S : Type} [Fintype S] [Fintype V] [Nonempty V]
  (label : V ≃ P.space) (law : Law S) (E : S → Expr V P.K) (n : ℕ) (bound : ∀ s, (E s).arity≤n)

def takeAnswer (n : ℕ) (a : Fin n → P.K) {m : ℕ} (i : Fin m) : P.K :=
  if h : i.val<n then a ⟨i.val,h⟩ else 0

def compile : Questions P :=
  let ix := Fintype.equivFin (S × V)
  { seeds := Fintype.card (S × V)
    law := mapLaw (joint law (Lax641446.FourCalibration.uniform V inferInstance)) ix
    arity := n
    query e i := let s := ix.symm e; label ((E s.1).padded i s.2)
    check e v := let s := ix.symm e; (E s.1).result s.2 (takeAnswer P n v) = 0 }

axiom uniform : Uniform P (compile P label law E n)

axiom rejection_eq (fits : ∀ s, (E s).arity≤n) (f : P.space → P.K) :
    rejection P (compile P label law E n) f =
    mean law (fun s => 𝔼 x : V, Lax641446.FiniteWeights.indicator (decide ((E s).run (f ∘ label) x ≠ 0)))

axiom accepts (fits : ∀ s, (E s).arity≤n) (f : P.space → P.K) (ok : ∀ s x, (E s).run (f ∘ label) x=0) :
    ∀ e, (compile P label law E n).check e
      (fun i => f ((compile P label law E n).query e i))

end
end Lax641446.QueryLists
