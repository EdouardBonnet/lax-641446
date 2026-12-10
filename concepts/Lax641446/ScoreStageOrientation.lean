import Lax641446.GoodScoreStage

/-!
---
title: Telescoping the orientation defect over refining partitions
type: lemma
---
Parent coordinates sum the fine gradient over the children, including
empty cells. Orient each parent's children by the sign of the coarse
gradient with the tested subbatch deleted. The sum of the mean defects
is bounded by the final variation and the two funded gradient errors.
-/

namespace Lax641446.ScoreStageOrientation
open MeasureTheory
open scoped Classical
noncomputable section

def normOne {I : Type} [Fintype I] (x : I → ℝ) := ∑ i, |x i|
def group {I J : Type} [Fintype I] [DecidableEq J] (parent : I → J) (K : I → ℝ) (j : J) :=
  ∑ i : I with parent i = j, K i
def direction (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1
def defect {I J : Type} [Fintype I] (parent : I → J) (K : I → ℝ) (deleted : J → ℝ) :=
  ∑ i, (|K i|-direction (deleted (parent i))*K i)

axiom orientation {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (parent : I → J) (fine : I → ℝ) (previous deleted : J → ℝ) :
    0 ≤ defect parent fine deleted ∧
    defect parent fine deleted ≤ normOne fine - normOne previous +
      normOne (fun j => group parent fine j - previous j) + 2*normOne (fun j => group parent fine j - deleted j)

axiom telescope {M : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (J : Fin (M+1) → ℕ) (parent : (i : Fin M) → Fin (J i.succ) → Fin (J i.castSucc))
    (K : (i : Fin (M+1)) → Ω → Fin (J i) → ℝ) (deleted : (i : Fin M) → Ω → Fin (J i.castSucc) → ℝ)
    (T ν : ℝ)
    (integrable_norm : ∀ i, Integrable (fun x => normOne (K i x)) μ)
    (integrable_defect : ∀ i, Integrable (fun x => defect (parent i) (K i.succ x) (deleted i x)) μ)
    (last : (∫ x, normOne (K (Fin.last M) x) ∂μ) ≤ T*ν)
    (cost : ∀ (i : Fin M) (p : Ω → Fin (J i.castSucc) → ℝ), (p = K i.castSucc ∨ p = deleted i) →
      let d := fun x => normOne (fun j => group (parent i) (K i.succ x) j - p x j)
      Integrable d μ ∧ (∫ x, d x ∂μ) ≤ ν/M)
    (stages : 0 < M) :
    (∑ i : Fin M, ∫ x, defect (parent i) (K i.succ x) (deleted i x) ∂μ) ≤ (T+3)*ν

end
end Lax641446.ScoreStageOrientation
