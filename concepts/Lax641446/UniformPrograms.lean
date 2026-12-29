import Lax641446.BlockIndex
import Lax641446.TargetWriters

/-!
---
title: Uniform program samplers from a numbered seed space
type: construction
---
The numbered seeds need only induce the specified test law.
Readers for the query indices and the fixed-size Boolean table
give one program sampler for all formulas.
-/
namespace Lax641446.UniformPrograms
open Lax641446.GapReduction Lax641446.MatrixEncoding Lax641446.FiniteIndex
open Lax641446.TargetWriters Lax641446.OrdinaryDecoding Lax641446.ExteriorSelection
open Lax641446.ScoreKeys Lax641446.FourCalibration Lax641446.PrefixLaws Lax641446.ScoreCells
noncomputable section
open scoped Classical

def indices {b k : ℕ} (T : Test b) (h : T.arity=k) (s : Fin T.seeds)
    (i : Fin k) := (T.query s (i.cast h.symm)).val

def acceptance {b k : ℕ} (T : Test b) (h : T.arity=k) (s : Fin T.seeds) :=
  Lax641446.DemandWriters.code (fun v : Cube k => T.passes s (fun j => v (j.cast h)))

axiom sampler {X : Formula → Type} [∀ F, Fintype (X F)] [∀ F, Nonempty (X F)]
    (D : Code X) (b : Formula → ℕ) (hb : Polytime encodeFormula unary b)
    (T : ∀ F, Test (b F)) (k : ℕ) (ar : ∀ F, (T F).arity=k)
    (seed : ∀ F, X F → Fin (T F).seeds)
    (law : ∀ F, mapLaw (uniform (X F) inferInstance) (seed F)=(T F).law)
    (read : ∀ {α : Type} (c : α → BitString) (F : α → Formula), Polytime c encodeFormula F →
      ∀ u : ∀ x, X (F x), Reads D c F u →
        (∀ i, Polytime c unary (fun x => indices (T (F x)) (ar (F x)) (seed (F x) (u x)) i)) ∧
        Polytime c unary (fun x => acceptance (T (F x)) (ar (F x)) (seed (F x) (u x)))) :
    ∃ P : Lax641446.DemandWriters.Draws k, ∀ F, Sampled P (encodeFormula F) (T F)

end
end Lax641446.UniformPrograms
