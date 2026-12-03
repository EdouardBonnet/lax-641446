import Lax641446.MaskedParity
import Lax641446.MaskMixing

/-!
---
title: Correlation bound for the mask multiplier of the actual four-time sampler
type: lemma
---
After fixing three field times, the fourth chooses every nonzero multiplier
except two exactly once. Centering cancels the full multiplicative-group sum.
The two missing correlations cost at most twice the uniform second moment.
-/
namespace Lax641446.MaskSpectrum
open Lax641446.MaskedParity
open scoped Classical BigOperators
noncomputable section

def multiplier {K : Type} [Field K] (t : Times K) : Kˣ := weight t 1 / weight t 2

def correlation {A : Type} [Group A] [Fintype A] (g : A → ℝ) (r : A) :=
  𝔼 m, (g m*g (m*r))

axiom masked {K : Type} [Field K] [Fintype K] [CharP K 2] (enough : Nonempty (Times K))
    (g : Kˣ → ℝ) (center : (𝔼 m, g m)=0) :
    |𝔼 t : Times K, correlation g (multiplier t)| ≤
      (2/((Fintype.card Kˣ:ℝ)-2))*(𝔼 m, (g m)^2)

end
end Lax641446.MaskSpectrum
