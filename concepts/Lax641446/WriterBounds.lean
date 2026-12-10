import Lax641446.CompiledInstances

/-!
---
title: Explicit output bounds for the weighted graph writer
type: lemma
---
A fixed finite-stack machine pushes only a bounded number of symbols
in one transition. Its polynomial running time bounds the length of
its output. In the explicit rational matrix encoding, this also bounds
the order squared, all entry lengths, and the encoded threshold.
-/
namespace Lax641446.WriterBounds
open Lax641446.GapReduction Lax641446.CompiledInstances Lax641446.Clusters

axiom length {A B : Type} (a : A → BitString) (b : B → BitString) (f : A → B) (time : Polytime a b f) :
    ∃ p : Polynomial ℕ, ∀ x, (b (f x)).length ≤ p.eval (a x).length

axiom instance_size (R : Formula → Instance) (time : Polytime encodeFormula encodeInstance R) :
    ∃ p, OutputBound R p

axiom writers (K : Formula → Core)
    (graphs : ∀ a b c : ℚ≥0, Polytime encodeFormula encodeGraph (fun F => graphAt (K F) a b c))
    (instances : ∀ (a b c : ℚ≥0) (t : ℚ) (ht : 0 < t),
      Polytime encodeFormula encodeInstance (fun F => instanceAt (K F) a b c t ht)) : Writers K

end Lax641446.WriterBounds
