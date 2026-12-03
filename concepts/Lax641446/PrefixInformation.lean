import Lax641446.EntropyClipping
import Lax641446.PrefixShortening

/-!
---
title: An entropic next-coordinate increment before the midpoint
type: lemma
---
The original event has small probability after shortening, but its probability
under success conditioning stays close to 1. A binary entropy estimate at a
fixed prefix length and the finite chain rule give a next-coordinate density
with large entropy at some earlier length.
-/

namespace Lax641446.PrefixInformation

open Lax641446.ExteriorSelection Lax641446.EntropyRounding Lax641446.PrefixLaws
open Lax641446.ConditionalComparisons Lax641446.EntropyClipping
noncomputable section

def potential {b : ℕ} (P : Law (Predicate b)) (W : Response b) (j n : ℕ) :=
  mean (productLaw P j) (fun a => phi (success P W n a))

def prefixCost {b : ℕ} (M : Tests b) := Real.log (1/M.system.honest) + Real.log (1+M.bound*(M.upper+1))

axiom chain {b j m : ℕ} (P : Law (Predicate b)) (W : Response b) (pos : 0 < normalizer P W j m) :
    mean (conditioned P W j m pos) (fun a => mean P (fun r => phi (density P W m a r))) =
      (potential P W (j+1) m-potential P W j (m+1))/normalizer P W j m

axiom large_increment {b : ℕ} (M : Tests b) (T : Anchor M.system) (v : ℝ) (W : Response b)
    (h : M.accepts v W) (honest : M.system.honest ≤ 1)
    (small : ((M.context+1 : ℕ) : ℝ)^2*M.error ≤ M.lower*M.p) (error : M.error ≤ M.p)
    (J : ℕ) (hJ : 0 < J) (length : J ≤ M.context+1) :
    ∃ j m, ∃ (_ : j < J) (_ : j+m = M.context) (pos : 0 < normalizer (mixture M.system) W j m),
      let P := mixture M.system
      Real.log (1/M.system.honest)-prefixCost M/J ≤
        mean (conditioned P W j m pos) (fun a => mean P (fun r => phi (density P W m a r)))

end
end Lax641446.PrefixInformation
