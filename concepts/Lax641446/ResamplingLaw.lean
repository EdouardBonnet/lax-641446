import Lax641446.ResamplingTemplate
import Mathlib.Probability.Independence.Integration

/-!
---
title: The product law of the finite resampling comparison
type: lemma
---
Independent finite flags select the diagonal or the independent coupling
of complete primary slots. Pairing the discrete draws with their amplitude
vectors preserves the full product law.
-/
namespace Lax641446.ResamplingLaw
open MeasureTheory Lax641446.ResamplingTemplate Lax641446.ScoreCells Lax641446.DemandTemplate Lax641446.ScoreResampling
open Lax641446.ExteriorSelection Lax641446.PrimaryScoreLaw
noncomputable section
open Lax641446.EntropyRounding
open scoped Classical

def pairCoordinates {ι X Y : Type} (z : (ι → X) × (ι → Y)) (i : ι) := (z.1 i,z.2 i)

axiom product {ι : Type} [Fintype ι] {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ι → Measure X) (ν : ι → Measure Y) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving pairCoordinates ((Measure.pi μ).prod (Measure.pi ν)) (Measure.pi fun i => (μ i).prod (ν i))

def uniform (A : Type) [Fintype A] [MeasurableSpace A] [Nonempty A] := (pmf (Lax641446.FourCalibration.uniform A inferInstance)).toMeasure

def slot {b k h d : ℕ} (draw : Fin d → Program b k) (z : Atom h d × ℝ × ℝ) : (Predicate b × ℝ) × (Predicate b × ℝ) :=
  let x := ((draw z.1.2.1).eval,z.2.1)
  let y := ((draw z.1.2.2).eval,z.2.2)
  (x,if z.1.1.val=0 then y else x)

axiom refresh_slot {b k h d : ℕ} (hh : 0<h) (hd : 0<d) (draw : Fin d → Program b k) :
    letI : Nonempty (Fin h) := ⟨⟨0,hh⟩⟩
    letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
    let μ := (pmf (predicateLaw hd draw)).toMeasure.prod amplitude
    MeasurePreserving (slot (h:=h) draw) ((uniform (Atom h d)).prod (amplitude.prod amplitude)) (refresh μ (1/h))

def pairScore {b : ℕ} (ss : List ℝ) (side : Bool)
    (z : Fin ss.length → (Predicate b × ℝ) × (Predicate b × ℝ)) : Lax641446.RoundedScores.Score b :=
  fun w => ∑ i, atTruth w (ss.get i) (if side then (z i).2 else (z i).1)

axiom comparison {b k h d q : ℕ} (C : Lax641446.ScoreKeys.Coding b q) (ss : List ℝ) (hh : 0<h) (hd : 0<d)
    (draw : Fin d → Program b k) (fit : ss.length*k≤C.arity) (W : ℕ)
    (G : Lax641446.RoundedScores.Score b → Lax641446.RoundedScores.Score b → ℝ) (mg : Measurable (Function.uncurry G)) :
    let μ := (pmf (predicateLaw hd draw)).toMeasure.prod amplitude
    let ν := Measure.pi (fun _ : Fin ss.length => refresh μ (1/h))
    let cost := fun z => G (pairScore ss false z) (pairScore ss true z)
    Integrable cost ν → (scheme C ss hh hd draw fit W).raw G = W*∫ z, cost z ∂ν

axiom witness {b k d q : ℕ} (C : Lax641446.ScoreKeys.Coding b q) (T : ℕ) (hT : 0<T)
    (hd : 0<d) (draw : Fin d → Program b k) (w : Lax641446.RoundedScores.Assignment b)
    (stages : List Lax641446.DemandSlots.Stage)
    (ok : Lax641446.DemandSlots.Admissible (mean (predicateLaw hd draw) (fun r => Lax641446.FiniteWeights.indicator (r w))) stages)
    (fit : (Lax641446.DemandSlots.scales stages).length*k≤C.arity) :
    let ss := Lax641446.DemandSlots.scales stages
    let U := scheme C ss (show 0<2048*T^2 by positivity) hd draw fit (16*T)
    U.raw (fun X Y => |X w-Y w|) < 1

open Lax641446.FormulaDemand Lax641446.FormulaSchedule Lax641446.FundedHistory Lax641446.ScoreTestParameters
def formula {q : ℕ} (hq : 0<q) (A : Calibration q) (H : Plan (A.funding hq) A.common.queries)
    {mix : ℝ} {F : Lax641446.GapReduction.Formula} (E : Presentation A.common mix (lower q) (upper q) (clip q) F)
    (G : Grid E.bits A.common.queries (scales H)) :=
  scheme G.coding (scales H) (show 0<2048*(100*q)^2 by positivity) E.publicSeeds.positive E.publicSeeds.primary G.fit (16*(100*q))

axiom calibrated {q : ℕ} (hq : 0<q) (A : Calibration q) (H : Plan (A.funding hq) A.common.queries)
    {mix : ℝ} {F : Lax641446.GapReduction.Formula} (E : Presentation A.common mix (lower q) (upper q) (clip q) F)
    (G : Grid E.bits A.common.queries (scales H)) :
    let U := formula hq A H E G
    U.bounded G.coding.radius ∧ U.raw (fun _ _ => 1)=16*Lax641446.FormulaSchedule.T q ∧
      ∀ w, Lax641446.PrimitiveFamily.Perfect E.D w → U.raw (fun X Y => |X w-Y w|)<1

end
end Lax641446.ResamplingLaw
