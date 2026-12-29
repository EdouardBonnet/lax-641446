import Lax641446.PrimitiveWriters

/-!
---
title: Polynomial-time shared conjunctions for ordered comparisons
type: construction
---
In an ordered comparison the initial pair is sampled jointly.
All the remaining factors of the two conjunctions come from one
independent list. The list may use different readers in each slot.
-/
namespace Lax641446.ConjunctionWriters
open Lax641446.GapReduction Lax641446.DemandWriters Lax641446.QuestionWriters
open Lax641446.ExteriorSelection Lax641446.PrefixLaws Lax641446.FourCalibration
open Lax641446.ScoreKeys Lax641446.ScoreCells
noncomputable section
open scoped Classical
variable {n k l b d e : ℕ}

def join (u : Program b k) (v : Program b l) : Program b (k+l) :=
  ⟨Fin.append u.names v.names,fun w =>
    u.test (fun i => w (i.castAdd l)) && v.test (fun i => w (i.natAdd k))⟩

def draw (u : Fin d → Program b k) (v : Fin e → Program b l) (s : Fin (d*e)) :=
  let p := finProdFinEquiv.symm s
  join (u p.1) (v p.2)

axiom concatenate (D : Draws k) (E : Draws l) :
    ∃ P : Draws (k+l), ∀ {b d e : ℕ} (u : Fin d → Program b k) (v : Fin e → Program b l)
      (x : BitString), Reads D x u → Reads E x v → Reads P x (draw u v)

axiom conjunctions (F : Draws 4) (D : Fin n → Draws k) :
    ∃ P : Draws (n*k), ∀ {b : ℕ} (L : Fin n → Law (Predicate b)) (x : BitString),
      F.bits x=b → (∀ i, Single (D i) x (L i)) → Single P x (mapLaw (sampled L) conjunction)

axiom ordered (F : Draws 4) (P Q : Draws k) (D : Fin n → Draws k) :
    ∃ U V : Draws ((n+1)*k), ∀ {b : ℕ} (A : Law (Predicate b × Predicate b))
      (L : Fin n → Law (Predicate b)) (x : BitString), F.bits x=b → Joint P Q x A →
      (∀ i, Single (D i) x (L i)) →
      Joint U V x (mapLaw (joint A (sampled L))
        (fun z => (conjunction (Fin.cons z.1.1 z.2),conjunction (Fin.cons z.1.2 z.2))))

end
end Lax641446.ConjunctionWriters
