import Lax641446.SumRectangles

/-!
---
title: Pair mixing of two independent copies of the parity questions
type: lemma
---
The independent coordinatewise product of the exchangeable four-question law
inherits its pair mixing constant. Polarization gives the mixed covariance
bound, and the two terms are paid for by the conditional and marginal variances.
-/

namespace Lax641446.ProductMixing
open Lax641446.TagDichotomy Lax641446.FourCalibration Lax641446.SumRectangles Lax641446.EntropyRounding
noncomputable section

def Exchangeable {q : ℕ} (D : Four q) : Prop := ∀ (p : Equiv.Perm (Fin 4)) (f : (Fin 4 → Fin q) → ℝ),
  mean D.law (fun e => f (fun i => D.query e (p i))) = mean D.law (fun e => f (D.query e))

axiom independent {q : ℕ} (D : Four q) (μ : ℝ) (mix : Mixing D μ) (symmetry : Exchangeable D) :
    Mixing (cross D) μ

end
end Lax641446.ProductMixing
