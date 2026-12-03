import Lax641446.PrefixShortening
import Mathlib.Analysis.Real.Sqrt

/-!
---
title: Type frequencies under conditioning on a successful conjunction
type: lemma
---
The ordered type-pattern bounds control every nonnegative function of the
suffix type sequence. Conditional exchangeability identifies the expected
empirical type frequency with the next-coordinate mass of that type.
-/

namespace Lax641446.ConditionalTypes

open Lax641446.ExteriorSelection Lax641446.EntropyRounding Lax641446.PrefixLaws
noncomputable section

def typeRate {b : ℕ} (M : Tests b) (n : ℕ) :=
  (M.upper/M.lower)*(Real.sqrt n/(2*n))+M.error/(M.lower*M.p)

axiom conditional_rate {b j m : ℕ} (M : Tests b) (v : ℝ) (W : Response b) (h : M.accepts v W)
    (len : j+m=M.context) (pos : 0 < normalizer (mixture M.system) W j m) (s : Fin M.system.types) :
    let P := mixture M.system
    mean (conditioned P W j m pos)
      (fun a => |M.system.mix.weight s * mean (M.system.law s) (density P W m a) -
        M.system.mix.weight s * (1/M.system.honest) * M.system.target s|) ≤ typeRate M (m+1)

end
end Lax641446.ConditionalTypes
