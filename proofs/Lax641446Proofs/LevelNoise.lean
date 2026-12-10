import Lax641446.LevelNoise
import Lax641446Proofs.HistoryProjection
import Lax641446Proofs.GradientAverages

namespace Lax641446Proofs.LevelNoise
open MeasureTheory Lax641446.ScoreHistory Lax641446.HistoryNoise Lax641446.ScoreKeys Lax641446.ScoreCells
open Lax641446.RoundedScores Lax641446.ExteriorSelection Lax641446.CellSmoothing Lax641446.LevelNoise
open scoped Classical
noncomputable section
variable {b k : ℕ} {M : Tests b}

private theorem probability (k l : ℕ) (js : List Stage) (ξ : ℕ → ℝ) (pos : ∀ i, 0<ξ i) :
    IsProbabilityMeasure (noiseLaw k l js ξ) := by
  induction js generalizing l ξ with
  | nil => exact (Lax641446Proofs.CellSmoothing.product _ _ (pos 0)).1
  | cons t js ih =>
    have a := (Lax641446Proofs.CellSmoothing.product (2^l) _ (pos 0)).1
    have b := ih (nextSize k l t) (fun j => ξ (j+1)) (fun j => pos (j+1))
    change IsProbabilityMeasure ((Lax641446.CellSmoothing.law (2^l) (ξ 0)).prod _)
    infer_instance

/--
---
conclusion: Lax641446.LevelNoise.law
---
At the selected level discard the old noise vector and retain the
independent new one. The later coordinates keep their product law
and the discarded vector has mass one. Reassociate each preceding
independent factor to obtain the full original noise distribution.
-/
theorem law (k l : ℕ) (pre post : List Stage) (ξ : ℕ → ℝ) (pos : ∀ j, 0<ξ j) :
    let η := noiseLaw k l (pre++post) ξ
    let ρ := Lax641446.CellSmoothing.law (2^(endSize k l pre)) (ξ pre.length)
    MeasurePreserving (fun z : Noise k l (pre++post) × Vec (2^(endSize k l pre)) => redraw k l pre post z.2 z.1)
      (η.prod ρ) η := by
  induction pre generalizing l ξ with
  | nil =>
    let ρ := Lax641446.CellSmoothing.law (2^l) (ξ 0)
    have pρ : IsProbabilityMeasure ρ := (Lax641446Proofs.CellSmoothing.product _ _ (pos 0)).1
    cases post with
    | nil => exact measurePreserving_snd (μ:=ρ) (ν:=ρ)
    | cons a post =>
      let τ := noiseLaw k (nextSize k l a) post (fun j => ξ (j+1))
      have pτ : IsProbabilityMeasure τ := probability _ _ _ _ (fun j => pos (j+1))
      exact (Measure.measurePreserving_swap (μ:=τ) (ν:=ρ)).comp ((measurePreserving_snd (μ:=ρ) (ν:=τ)).prod (MeasurePreserving.id ρ))
  | cons s pre ih =>
    let ρ := Lax641446.CellSmoothing.law (2^l) (ξ 0)
    let τ := noiseLaw k (nextSize k l s) (pre++post) (fun j => ξ (j+1))
    let η := Lax641446.CellSmoothing.law (2^(endSize k (nextSize k l s) pre)) (ξ (pre.length+1))
    have p := (Lax641446Proofs.CellSmoothing.product (2^l) _ (pos 0)).1
    have pτ : IsProbabilityMeasure τ := probability _ _ _ _ (fun j => pos (j+1))
    have pη : IsProbabilityMeasure η := (Lax641446Proofs.CellSmoothing.product _ _ (pos (pre.length+1))).1
    exact ((MeasurePreserving.id ρ).prod (ih _ (fun j => ξ (j+1)) (fun j => pos (j+1)))).comp (measurePreserving_prodAssoc ρ τ η)

private theorem prior_cons {l : ℕ} (old : Names b l) (s : Stage) (js : List Stage) (t : ℕ)
    (x : World M k l (s::js)) (r : Noise k l (s::js)) (w : Assignment b) :
    prior old (s::js) x r (t+1) w=r.1 (cell old w)+prior (nextNames old x.1) js x.2 r.2 t w := by
  cases t with
  | zero => simp [prior,shift]
  | succ t => rfl

/--
---
conclusion: Lax641446.LevelNoise.displacement
---
Follow the assignment through the prefix. Each earlier level reads
exactly its former coordinate. At the chosen level it reads the
fresh entry indexed by the ending partition of the prefix. The two
displacement identities follow by adding the earlier entries back.
-/
theorem displacement {l : ℕ} (old : Names b l) (pre post : List Stage)
    (x : World M k l (pre++post)) (r : Noise k l (pre++post)) (v : Vec (2^(endSize k l pre))) :
    let q := Lax641446.HistorySplit.split l pre post x
    let r' := redraw k l pre post v r
    prior old (pre++post) x r' pre.length=prior old (pre++post) x r pre.length ∧
    shift old (pre++post) pre.length x r'=prior old (pre++post) x r pre.length + fun w => v (cell (ending old pre q.1) w) := by
  induction pre generalizing l with
  | nil => cases post <;> exact ⟨rfl,(zero_add _).symm⟩
  | cons s pre ih =>
    obtain ⟨before,current⟩ := ih (nextNames old x.1) x.2 r.2 v
    let r' := redraw k (nextSize k l s) pre post v r.2
    constructor
    · funext w
      change prior old (s::(pre++post)) x (r.1,r') (pre.length+1) w=prior old (s::(pre++post)) x r (pre.length+1) w
      exact (prior_cons old s (pre++post) pre.length x (r.1,r') w).trans ((congrArg (r.1 (cell old w)+·) (congrFun before w)).trans (prior_cons old s (pre++post) pre.length x r w).symm)
    · funext w
      change r.1 (cell old w)+shift (nextNames old x.1) (pre++post) pre.length x.2 r' w=prior old (s::(pre++post)) x r (pre.length+1) w+_
      rw [prior_cons]
      change _=r.1 (cell old w)+prior (nextNames old x.1) (pre++post) x.2 r.2 pre.length w+_
      rw [add_assoc]
      exact congrArg (r.1 (cell old w)+·) (congrFun current w)

/--
---
conclusion: Lax641446.LevelNoise.integrated
---
Redraw the parent vector under its product law and use the pointwise
displacement formula. The bounded observable is integrable against the
two probability measures, so Fubini separates the new parent vector
from all preceding shifts.
-/
theorem integrated {l : ℕ} (old : Names b l) (pre post : List Stage) (x : World M k l (pre++post))
    (ξ : ℕ → ℝ) (pos : ∀ j, 0<ξ j) (f : Score b → ℝ) (mf : Measurable f) (C : ℝ) (bd : ∀ z, |f z|≤C) :
    let q := Lax641446.HistorySplit.split l pre post x
    let η := noiseLaw k l (pre++post) ξ
    let ρ := Lax641446.CellSmoothing.law (2^(endSize k l pre)) (ξ pre.length)
    (∫ r, f (shift old (pre++post) pre.length x r) ∂η)=
      ∫ r, ∫ v, f (prior old (pre++post) x r pre.length+fun w => v (cell (ending old pre q.1) w)) ∂ρ ∂η := by
  let η := noiseLaw k l (pre++post) ξ
  let ρ := Lax641446.CellSmoothing.law (2^(endSize k l pre)) (ξ pre.length)
  have pη : IsProbabilityMeasure η := (Lax641446Proofs.HistoryNoise.support (M:=M) _ _ _ ξ pos).1
  have pρ : IsProbabilityMeasure ρ := (Lax641446Proofs.CellSmoothing.product _ _ (pos pre.length)).1
  let draw := fun z : Noise k l (pre++post) × Vec (2^(endSize k l pre)) => redraw k l pre post z.2 z.1
  let g := fun r => f (shift old (pre++post) pre.length x r)
  have m : Measurable g := mf.comp (measurable_pi_lambda _ (fun w => (Lax641446Proofs.HistoryNoise.measurable old (pre++post) pre.length w).comp (measurable_const.prodMk measurable_id)))
  have mp := law k l pre post ξ pos
  have push := Lax641446Proofs.PrimaryPresentations.pushed mp g m
  have it : Integrable (fun z => g (draw z)) (η.prod ρ) := .of_bound (m.comp mp.measurable).aestronglyMeasurable C (Filter.Eventually.of_forall (fun _ => bd _))
  dsimp only
  change (∫ r, g r ∂η)=_
  rw [←push,integral_prod _ it]
  apply integral_congr_ae
  filter_upwards with r
  apply integral_congr_ae
  filter_upwards with v
  exact congrArg f (displacement old pre post x r v).2

end
end Lax641446Proofs.LevelNoise
