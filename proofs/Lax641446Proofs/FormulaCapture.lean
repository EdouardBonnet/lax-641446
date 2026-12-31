import Lax641446.FormulaCapture
import Lax641446Proofs.ResamplingSignal

namespace Lax641446Proofs.FormulaCapture
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreCapture Lax641446.FundedHistory Lax641446.FormulaSchedule
open Lax641446.FormulaDemand Lax641446.ScoreTestParameters Lax641446.GapReduction Lax641446.FiniteWeights
open Lax641446.RoundedScores Lax641446.PrimaryScoreCoordinates Lax641446.DemandTemplate Lax641446.FormulaCapture
open Lax641446.ResamplingTemplate
open scoped Classical
noncomputable section

private def splitFirst (j : Stage) (js : List Stage) : Slot (halves (j::js)) ≃ Fin (2*j.count) ⊕ Slot (halves js) where
  toFun s := Fin.cases (motive := fun i => Fin (2*halves (j::js) i) → Fin (2*j.count) ⊕ Slot (halves js))
    Sum.inl (fun i v => .inr ⟨i,v⟩) s.1 s.2
  invFun
    | .inl v => ⟨0,v⟩
    | .inr ⟨i,v⟩ => ⟨i.succ,v⟩
  left_inv := by
    rintro ⟨i,v⟩
    revert v
    refine Fin.cases ?_ (fun i => ?_) i <;> intro v <;> rfl
  right_inv := by rintro (v|⟨i,v⟩) <;> rfl

/--
---
conclusion: Lax641446.FormulaCapture.layout
---
Split off the first stage and concatenate its slot indices with the
ordered indices for the remaining stages. The new block repeats the
first scale and every index in the suffix retains its former value.
-/
theorem layout (js : List Stage) : ∃ e : Slot (halves js) ≃ Fin (stageWeights js).length,
    ∀ s, (stageWeights js).get (e s) = (js.get s.1).scale := by
  induction js with
  | nil =>
    let empty : IsEmpty (Slot (halves [])) := ⟨fun s => Fin.elim0 s.1⟩
    let target : IsEmpty (Fin (stageWeights []).length) := inferInstanceAs (IsEmpty (Fin 0))
    exact ⟨Equiv.equivOfIsEmpty _ _,fun s => isEmptyElim s⟩
  | cons j js ih =>
    obtain ⟨tail,ht⟩ := ih
    have eq : stageWeights (j::js) = List.replicate (2*j.count) j.scale ++ stageWeights js := rfl
    have len : 2*j.count+(stageWeights js).length = (stageWeights (j::js)).length := by simp [eq]
    let e := (splitFirst j js).trans <| ((Equiv.refl _).sumCongr tail).trans <| finSumFinEquiv.trans (finCongr len)
    refine ⟨e,?_⟩
    rintro ⟨i,v⟩
    revert v
    refine Fin.cases ?_ (fun i => ?_) i
    · intro v
      change (stageWeights (j::js))[(v.castAdd (stageWeights js).length).val]'(e ⟨0,v⟩).isLt = j.scale
      simp [eq,List.getElem_append_left,show v.val<2*j.count from v.isLt]
    · intro v
      let t : Slot (halves js) := ⟨i,v⟩
      change (stageWeights (j::js))[(Fin.natAdd (2*j.count) (tail t)).val]'(e ⟨i.succ,v⟩).isLt = (js.get i).scale
      simpa [eq,List.getElem_append_right,Fin.natAdd] using ht t

private theorem room {q : ℕ} (hq : 0<q) (A : Calibration q) (H : Plan (A.funding hq) A.common.queries) (j : Fin H.history.length) :
    2*degree q≤halves H.history j := by
  have member : H.history.get j ∈ H.choices.reverse.map live := List.get_mem _ _
  obtain ⟨S,hs,eq⟩ := List.mem_map.mp member
  obtain ⟨before,later,parts⟩ := List.append_of_mem hs
  have paid := Lax641446.FundedHistory.at_stage H before S later parts
  have large : 4*degree q≤S.slots := paid.large
  rw [halves,←eq]
  change 2*degree q≤S.slots/2
  omega

/--
---
conclusion: Lax641446.FormulaCapture.captured
---
The actual demand integral gives the same binary variance as the
primary product law. The cost bound on the finite resampling form and
its exact weight bound the whole-slot noise by one sixteenth of this
variance. Every funded half-stage has room for twice the capture degree.
-/
theorem captured {q : ℕ} (hq : 0<q) (A : Calibration q) (H : Plan (A.funding hq) A.common.queries)
    {mix : ℝ} {F : Formula} (E : Presentation A.common mix (lower q) (upper q) (clip q) F)
    (G : Grid E.bits A.common.queries (scales H)) (h : Score E.bits → Bool) (mh : Measurable h) :
    let m := (Lax641446.FormulaDemand.template E G).average (fun s v => indicator (h (Lax641446.FormulaDemand.score E G s v)))
    let ν := m*(1-m)
    let U := Lax641446.ResamplingLaw.formula hq A H E G
    U.raw (fun X Y => disagree (h X) (h Y)) ≤ T q*ν →
    ∃ e : Slot (halves H.history) ≃ Fin (scales H).length,
      (∀ s, (scales H).get (e s) = (H.history.get s.1).scale) ∧
      capture q*ν ≤ Lax641446.ScoreCapture.captured (entry (predicateLaw E.publicSeeds.positive E.publicSeeds.primary))
        (fun v => indicator (h (Lax641446.PrimaryScoreCoordinates.score (scales H) e v))) := by
  obtain ⟨e,sc⟩ := Lax641446.FormulaCapture.layout H.history
  let ss := scales H
  let P := predicateLaw E.publicSeeds.positive E.publicSeeds.primary
  let m := ∫ Y, indicator (h Y) ∂Lax641446.PrimaryScoreLaw.demand P ss
  let ν := m*(1-m)
  let ρ := 1/(degree q:ℝ)
  have pos : 0<degree q := by unfold degree; positivity
  have h0 : 0≤ρ := by dsimp [ρ]; positivity
  have h1 : ρ≤1 := (div_le_one (by positivity)).mpr (by exact_mod_cast pos)
  have average := Lax641446.DemandTemplate.law G.coding ss E.publicSeeds.positive E.publicSeeds.primary G.fit
    (fun Y => indicator (h Y)) ((measurable_of_finite indicator).comp mh) 1 (fun Y => by cases h Y <;> simp [indicator])
  dsimp only
  change (Lax641446.ResamplingLaw.formula hq A H E G).raw _ ≤ T q*_ → _
  rw [show (Lax641446.FormulaDemand.template E G).average (fun s v => indicator (h (Lax641446.FormulaDemand.score E G s v))) = m from average]
  intro low
  refine ⟨e,sc,?_⟩
  let f := fun v => indicator (h (Lax641446.PrimaryScoreCoordinates.score ss e v))
  have eq := Lax641446.ResamplingSignal.lookup G.coding ss pos E.publicSeeds.positive E.publicSeeds.primary G.fit (16*(100*q)) e h mh
  change ((scheme G.coding ss pos E.publicSeeds.positive E.publicSeeds.primary G.fit (16*(100*q))).raw _) = _ at eq
  change ((scheme G.coding ss pos E.publicSeeds.positive E.publicSeeds.primary G.fit (16*(100*q))).raw _) ≤ T q*ν at low
  rw [eq] at low
  have tw : (0:ℝ)<T q := by unfold T; positivity
  have scale : ((16*(100*q):ℕ):ℝ)=16*T q := by simp [T]
  rw [scale] at low
  have small : Lax641446.ScoreNoiseSpectrum.noise (entry P) (slotNumber (halves H.history)) ρ h0 h1 f ≤ ν/16 := by
    rw [le_div_iff₀ (by norm_num)]
    apply (mul_le_mul_iff_right₀ tw).mp
    linarith only [low]
  have enough : 1≤(degree q:ℝ)*ρ := by dsimp [ρ]; rw [mul_one_div_cancel (by positivity)]
  exact Lax641446.PrimaryScoreCoordinates.amplitude_signal P ss e h mh (degree q) (room hq A H) ρ h0 h1 enough small

end
end Lax641446Proofs.FormulaCapture
