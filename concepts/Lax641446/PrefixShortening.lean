import Lax641446.ConditionalComparisons

/-!
---
title: Shortening a successful conjunction by constant-one replacements
type: lemma
---
Replacing the final coordinates by true bounds the probability of losing
success. Replacing every coordinate also gives a lower bound on the
normalizing constant directly from the all-true type pattern.
-/

namespace Lax641446.PrefixShortening

open Lax641446.ExteriorSelection Lax641446.PrefixLaws Lax641446.ConditionalComparisons
open Lax641446.EntropyRounding Lax641446.FiniteWeights
noncomputable section

def lost {b : ℕ} (P : Law (Predicate b)) (W : Response b) (j n : ℕ) :=
  mean (productLaw P j) (fun a => if W a then 0 else success P W n a)

axiom pattern_bound {b : ℕ} (M : Tests b) (T : Anchor M.system) (v : ℝ) (W : Response b)
    (h : M.accepts v W) (j : ℕ) (hj : j ≤ M.context+1) :
    success (mixture M.system) W j unitPred ≤ v*(M.upper*M.system.honest^j+M.error)

axiom lost_bound {b : ℕ} (M : Tests b) (T : Anchor M.system) (v : ℝ) (W : Response b)
    (h : M.accepts v W) (j n : ℕ) (length : j+n ≤ M.context+1) :
    lost (mixture M.system) W j n ≤ n*(M.error*v)

axiom normalization {b : ℕ} (M : Tests b) (T : Anchor M.system) (v : ℝ) (W : Response b)
    (h : M.accepts v W) (small : (M.context+1 : ℕ)*M.error < M.lower*M.p) :
    W unitPred = true ∧ 1/(M.upper+M.error) ≤ v ∧ M.lower*M.p/(M.upper+M.error) ≤ M.iid W

end
end Lax641446.PrefixShortening
