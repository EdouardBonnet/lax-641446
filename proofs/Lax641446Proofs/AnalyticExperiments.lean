import Lax641446Proofs.MatchedPrices
import Lax641446Proofs.ResamplingWriters
import Lax641446Proofs.SamplerSums

namespace Lax641446Proofs.CompiledInstances
open MeasureTheory Lax641446.GapReduction Lax641446.RoundedScores
open Lax641446.ComparisonTemplates Lax641446.CompiledInstances Lax641446.FormulaSchedule
open Lax641446.FundedHistory Lax641446.FormulaDemand Lax641446.ScoreWriters
open Lax641446.ProgramBank Lax641446.CommonMenu Lax641446.ConditionalHistory
open Lax641446.ComparisonWriters Lax641446.HistoryPrices
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {q : ℕ} {hq : 0<q} {A : Calibration q} {mix : ℝ} {E : Tests A mix}
    {H : Plan (A.funding hq) A.common.queries} {I : Type} [Fintype I]
    {M : Menu (Option I) (fun F => (E F).bits) A.common.queries}

def Readable {a R m : ℕ} {b : Formula → ℕ} (S : Samples a R m) (U : ∀ F, Scheme (b F) a) :=
  ∀ F, Reads S (encodeFormula F) (U F) ∧ ∀ i, 0<(U F).weight i

theorem merge {a R m : ℕ} {b : Formula → ℕ} (S T : Samples a R m)
    (U V : ∀ F, Scheme (b F) a) (hu : Readable S U) (hv : Readable T V) :
    ∃ (P : Samples a R m) (W : ∀ F, Scheme (b F) a), Readable P W ∧
      ∀ F g, Measurable (Function.uncurry g) → (W F).raw g=(U F).raw g+(V F).raw g := by
  let B : Fin 2 → Samples a R m := ![S,T]
  let C (F : Formula) : Fin 2 → Scheme (b F) a := ![U F,V F]
  have two : 0<2 := by decide
  obtain ⟨P,hP⟩ := Lax641446.SamplerSums.combine_readers two B
  refine ⟨P,fun F => combine two (C F),fun F => ⟨hP _ _ ?_,?_⟩,?_⟩
  · intro i
    fin_cases i
    · exact (hu F).1
    · exact (hv F).1
  · have pos (i : Fin 2) : ∀ j, 0<(C F i).weight j := by
      fin_cases i
      · exact (hu F).2
      · exact (hv F).2
    intro t
    exact div_pos (pos _ _) (by positivity)
  · intro F g mg
    rw [Lax641446.ComparisonTemplates.sum _ _ _ mg,Fin.sum_univ_two]
    rfl

omit [Fintype I] in
theorem refresh (D : Shared I E M) {a R m : ℕ} (hm : 0<m) (fit : (scales H).length*A.common.queries≤a) :
    ∃ (P : Samples a R m) (U : ∀ F, Scheme (E F).bits a), Readable P U ∧
      ∀ F (G : Grid (E F).bits A.common.queries (scales H)) g, Measurable (Function.uncurry g) →
        (Lax641446.ResamplingLaw.formula hq A H (E F) G).raw g=(U F).raw g := by
  obtain ⟨B⟩ := Lax641446.KeyWriters.numbering a (2*R*m+1) (Nat.succ_pos _)
  have pos : 0<2048*(100*q)^2 := by positivity
  let W := 16*(100*q)
  let U (F : Formula) := Lax641446.ResamplingTemplate.scheme (Lax641446.DemandWriters.coding B hm (E F).bits)
    (scales H) pos (E F).publicSeeds.positive (E F).publicSeeds.primary fit W
  obtain ⟨P,hP⟩ := Lax641446.ResamplingWriters.sampler (M.reader none false) (scales H) B hm pos fit W
  refine ⟨P,U,fun F => ⟨hP _ _ _ (D.primary F),?_⟩,?_⟩
  · intro i
    have : Nonempty (Fin (E F).publicSeeds.count) := ⟨⟨0,(E F).publicSeeds.positive⟩⟩
    have : Nonempty (Fin (2048*(100*q)^2)) := ⟨⟨0,pos⟩⟩
    change (0:ℚ)<1/(Fintype.card (Lax641446.ResamplingTemplate.Draw
      (2048*(100*q)^2) (E F).publicSeeds.count (scales H).length):ℚ)
    positivity
  · intro F G g mg
    unfold Lax641446.ResamplingLaw.formula U
    rw [Lax641446.ResamplingTemplate.realized _ _ _ _ _ _ _ _ mg,Lax641446.ResamplingTemplate.realized _ _ _ _ _ _ _ _ mg]

theorem historyReader (D : Shared I E M) (H : Plan (A.funding hq) A.common.queries)
    {a R m : ℕ} (fit : Fintype.card (Slots (Copies H.history) (Option I) × Fin A.common.queries)≤a) :
    ∃ (P : Samples a R m) (U : ∀ F, Scheme (E F).bits a), Readable P U ∧
      ∀ F g, Lax641446.FiniteLaws.Test g → total H (Lax641446.HistoryPrices.original H (E F).sampler) g=(U F).raw g := by
  obtain ⟨T,eq⟩ := Lax641446.MatchedPrices.numerical H D fit
  obtain ⟨C,read⟩ := Lax641446.ProgramBank.build M _ fit
  let Z := experiment M (Copies H.history) fit C
  obtain ⟨P,hP⟩ := Lax641446.UniformComparison.sampler Z read T R m
  refine ⟨P,Lax641446.UniformComparison.scheme Z T,fun F => ⟨hP F,?_⟩,?_⟩
  · intro s
    change (0:ℚ)<1/(Z.index.count F:ℚ)
    have := Z.pos F
    positivity
  · exact fun F g mg => (eq F g mg).trans (Lax641446.HistoryKernel.integral M _ fit T C F g).symm

theorem assembled (D : Shared I E M) (H : Plan (A.funding hq) A.common.queries) :
    ∃ (W : ℕ) (X : Formula → Source), Writers (fun F => (X F).tables.core q) ∧
      (∀ F, (X F).comparison.average (fun _ _ => 1)≤(W:ℝ)) ∧
      (∀ F, Satisfiable F → Lax641446.TruthSlots.Positive (X F)) ∧
      (∀ F, ¬Satisfiable F → Lax641446.AnalyticSoundness.Negative (X F) q) := by
  obtain ⟨V,raw⟩ := ScoreWriters.verified_raw H E
  obtain ⟨G,ga,_,gm⟩ := V.grids []
  have hm : 0<V.m := gm ▸ G.coding.positive
  let a := V.a+Fintype.card (Slots (Copies H.history) (Option I) × Fin A.common.queries)
  have large : V.a≤a := Nat.le_add_right _ _
  have room : (scales H).length*A.common.queries≤a := G.fit.trans (ga.trans_le large)
  obtain ⟨S,U,hU,u⟩ := refresh D (R:=V.R) hm room
  obtain ⟨T,Y,hY,y⟩ := historyReader D H (a:=a) (R:=V.R) (m:=V.m) (Nat.le_add_left _ _)
  obtain ⟨P,Z,hZ,e⟩ := merge S T U Y hU hY
  have same (F : Formula) : Lax641446.ComparisonTransfer.Same (V.scheme F) (Z F) := by
    intro g mg bg
    obtain ⟨J,rep⟩ := raw F
    rw [e F g mg,rep g ⟨mg,bg⟩]
    exact congrArg₂ (· + ·) (u F J g mg) (y F g ⟨mg,bg⟩)
  exact ⟨V.W,Lax641446.ComparisonTransfer.assemble V a large Z same (fun F => (hZ F).2)
    (M.reader none false) P D.primary (fun F => (hZ F).1)⟩

/--
---
conclusion: Lax641446.CompiledInstances.analytic_experiments
---
Fix the requested gap and choose the uniform public menu and funded
history. The numerical tables for the history and refresh comparisons
give the exact verified raw integrals. The polynomial-time writers for
their common grid thus produce the replicated graph and threshold,
with the same mass bound, witness estimates and soundness inequality.
-/
theorem analytic_experiments (q : ℕ) (hq : 0 < q) :
    ∃ (κ : ℕ) (W : ℚ) (X : Formula → Source), q ≤ κ ∧
      Writers (fun F => (X F).tables.core κ) ∧
      (∀ F, (X F).comparison.average (fun _ _ => 1)≤(W:ℝ)) ∧
      (∀ F, Satisfiable F → Lax641446.TruthSlots.Positive (X F)) ∧
      (∀ F, ¬Satisfiable F → Lax641446.AnalyticSoundness.Negative (X F) κ) := by
  obtain ⟨A,E,I,inst,M,⟨D⟩⟩ := Lax641446.CommonMenu.family q hq 1 zero_lt_one
  obtain ⟨H⟩ := Lax641446.FundedHistory.exists_plan (A.funding hq) A.common.queries
  obtain ⟨W,X,writes,bound,yes,no⟩ := assembled D H
  refine ⟨q,W,X,le_rfl,writes,fun F => ?_,yes,no⟩
  exact_mod_cast bound F

end
end Lax641446Proofs.CompiledInstances
