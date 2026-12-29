import Lax641446.TargetWriters

/-!
---
title: Compiling random bit questions and paired predicates
type: construction
---
Represent a law on lists of queries by a uniform seed. Independent
copies give pairs of lists. A fixed table on an independent target
and the answers to the list can then describe both endpoints of an
ordered comparison, with the same underlying seed.
-/
namespace Lax641446.QuestionWriters
open Lax641446.GapReduction Lax641446.ScoreKeys Lax641446.ScoreCells Lax641446.DemandWriters
open Lax641446.ExteriorSelection Lax641446.PrefixLaws Lax641446.FourCalibration
open Lax641446.TargetWriters Lax641446.DemandTemplate
noncomputable section
open scoped Classical

variable {k l b : ℕ} {Y A : Type} [Fintype Y] [Fintype A]

def listProgram (r : Fin k → Fin b) : Program b k := ⟨fun i => some (r i),fun _ => false⟩

def Questions (D : Draws k) (x : BitString) (L : Law Y) (r : Y → Fin k → Fin b) :=
  ∃ (d : ℕ) (hd : 0<d) (e : Fin d → Y), mapLaw (uniform _ ⟨⟨0,hd⟩⟩) e=L ∧
    Reads D x (fun s => listProgram (r (e s)))

def Joint (P Q : Draws l) (x : BitString) (L : Law (Predicate b × Predicate b)) :=
  ∃ (d : ℕ) (hd : 0<d) (u v : Fin d → Program b l), Reads P x u ∧ Reads Q x v ∧ pairLaw hd u v=L

def Single (P : Draws l) (x : BitString) (L : Law (Predicate b)) :=
  ∃ (d : ℕ) (hd : 0<d) (u : Fin d → Program b l), Reads P x u ∧ predicateLaw hd u=L

def response (r : Y → Fin k → Fin b) (f : A → Cube k → Bool) (p : Y × A) : Predicate b :=
  fun w => f p.2 (fun i => w (r p.1 i))

axiom endpoints [Nonempty A] (D : Draws k) (room : k≤l) (f g : A → Cube k → Bool) :
    ∃ P Q : Draws l, ∀ {b : ℕ} {Y : Type} [Fintype Y] (L : Law Y)
      (r : Y → Fin k → Fin b) (x : BitString), Questions D x L r →
      Joint P Q x (mapLaw (joint L (uniform A inferInstance)) (fun p => (response r f p,response r g p)))

axiom independent (D : Draws k) :
    ∃ P : Draws (k+k), ∀ {b : ℕ} {Y : Type} [Fintype Y] (L : Law Y) (r : Y → Fin k → Fin b)
      (x : BitString), Questions D x L r →
      Questions P x (joint L L) (fun v => Fin.append (r v.1) (r v.2))

axiom indices (D : Draws k) :
    ∃ P : Draws 1, ∀ (x : BitString) (b : ℕ) (hb : 0<b), D.bits x = b →
      Questions P x (uniform (Fin b) ⟨⟨0,hb⟩⟩) (fun i _ => i)

end
end Lax641446.QuestionWriters
