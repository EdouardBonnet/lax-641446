import Lax641446.ComparisonWriters

/-!
---
title: Polynomial-time sampling for a finite sum of comparison forms
type: construction
---
Concatenate the seed intervals. Take the product of the seed denominators
times the number of forms as a common denominator. Multiplying the mass of
each conditional pattern by the number of forms compensates for the uniform
choice of the form.
-/
namespace Lax641446.SamplerSums
open Lax641446.GapReduction Lax641446.ComparisonTemplates Lax641446.ComparisonWriters

axiom combine_readers {a R m t : ℕ} (ht : 0<t) (S : Fin t → Samples a R m) :
    ∃ P : Samples a R m, ∀ {b : ℕ} (U : Fin t → Scheme b a) (x : BitString),
      (∀ i, Reads (S i) x (U i)) → Reads P x (combine ht U)

end Lax641446.SamplerSums
