import Lax641446.ProductIndex
import Lax641446.ExtraSampler

/-!
---
title: The finite pattern of a tuple of public programs
type: construction
---
The pattern retains each Boolean predicate, the absent query
positions and the equality relation on all names. This is enough
to describe exactly which local answer rows arise simultaneously
from an assignment, even if different programs share names.
-/
namespace Lax641446.ProgramPatterns
open Lax641446.ScoreCells Lax641446.ScoreKeys Lax641446.GapReduction
open Lax641446.MatrixEncoding Lax641446.KeyWriters
open scoped Classical
noncomputable section

structure Pattern (I : Type) (k : ℕ) where
  test : I → Cube k → Bool
  absent : I × Fin k → Bool
  same : I × Fin k → I × Fin k → Bool

instance (I : Type) [Fintype I] (k : ℕ) : Fintype (Pattern I k) :=
  Fintype.ofEquiv ((I → Cube k → Bool) × (I × Fin k → Bool) × (I × Fin k → I × Fin k → Bool))
    ⟨fun p => ⟨p.1,p.2.1,p.2.2⟩,fun p => (p.test,p.absent,p.same),fun _ => rfl,fun _ => rfl⟩

variable {I : Type} {b k : ℕ}
def pattern (v : I → Program b k) : Pattern I k where
  test i := (v i).test
  absent i := decide ((v i.1).names i.2=none)
  same i j := decide ((v i.1).names i.2=(v j.1).names j.2)

def Compatible (P : Pattern I k) (a : I → Cube k) :=
  (∀ i, P.absent i=true → a i.1 i.2=false) ∧
    ∀ i j, P.same i j=true → a i.1 i.2=a j.1 j.2

axiom attainable (v : I → Program b k) (a : I → Cube k) :
    Compatible (pattern v) a ↔ ∃ w : Cube b, ∀ i, restrictBits (v i).names w=a i

def Reads {α : Type} (c : α → BitString) (b : α → ℕ) (v : ∀ x, Program (b x) k) :=
  (∀ i, Polytime c unary (fun x => name ((v x).names i))) ∧
    Polytime c unary (fun x => Lax641446.DemandWriters.code (v x).test)

axiom machine {I : Type} [Fintype I] {k : ℕ} {α : Type} (c : α → BitString)
    (b : α → ℕ) (v : ∀ x, I → Program (b x) k)
    (read : ∀ i, Reads c b (fun x => v x i)) :
    Polytime c unary (fun x => (Fintype.equivFin _ (pattern (v x))).val)

end
end Lax641446.ProgramPatterns
