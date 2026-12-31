import Lax641446.FormulaDemand
import Lax641446Proofs.FormulaSchedule
import Lax641446Proofs.DemandTemplate
import Lax641446Proofs.KeyEnumeration
import Lax641446Proofs.DemandSlots
import Lax641446Proofs.ScoreMoments

namespace Lax641446Proofs.FormulaDemand
open MeasureTheory Lax641446.ScoreKeys Lax641446.RoundedScores Lax641446.ScoreTestParameters
open Lax641446.FormulaSchedule Lax641446.FundedHistory Lax641446.PrimaryScoreLaw Lax641446.FormulaDemand
open Lax641446.GapReduction Lax641446.NumericalExperiments Lax641446.PrimitiveFamily Lax641446.PrefixLaws
open scoped Classical
noncomputable section

/--
---
conclusion: Lax641446.FormulaDemand.grids
---
Use one grid large enough for the summed amplitudes and the supplied
comparison radius. Choose the mesh above both the comparison mass and
eight. The executable enumeration of the local truth functions gives
the polynomial key count at these common grid dimensions.
-/
theorem grids (k : ℕ) (ss : List ℝ) (extraArity extraRadius : ℕ) (W : ℝ) :
    ∃ (a R m : ℕ), extraArity≤a ∧ extraRadius≤R ∧ ∀ b, ∃ G : Grid b k ss,
      G.coding.arity=a ∧ G.coding.radius=R ∧ G.coding.mesh=m ∧ 2*G.coding.error*W≤1 := by
  let a := max extraArity (ss.length*k)
  let R := max extraRadius (⌈radius ss⌉₊+1)
  let m := max 9 (⌈W⌉₊+1)
  have m9 : 9≤m := le_max_left _ _
  have mp : 0<m := by omega
  have rp : 0<R := (Nat.succ_pos _).trans_le (le_max_right _ _)
  have mr : (0:ℝ)<m := by exact_mod_cast mp
  have cap : W≤(m:ℝ) := (Nat.le_ceil W).trans (by exact_mod_cast (Nat.le_succ _).trans (le_max_right 9 _))
  refine ⟨a,R,m,le_max_left _ _,le_max_left _ _,fun b => ?_⟩
  obtain ⟨two,C,arity,rad,mesh,_⟩ := Lax641446.KeyEnumeration.grid b a R m rp mp
  have count := Lax641446.KeyEnumeration.enumeration b a (0 : Fin (2*R*m+1))
  have kc := count.2.1.trans_eq count.1
  have fine : C.error<1/16 := by
    unfold Coding.error; rw [mesh]; apply (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr
    have r9 : (9:ℝ)≤m := by exact_mod_cast m9
    linarith
  have cr : radius ss≤(C.radius:ℝ) := by
    rw [rad]
    exact (Nat.le_ceil (radius ss)).trans (by exact_mod_cast (Nat.le_succ _).trans (le_max_right extraRadius _))
  let G : Grid b k ss := ⟨_,two,C,by rw [arity]; exact le_max_right _ _,cr,fine,by simpa [arity,rad,mesh] using kc⟩
  refine ⟨G,arity,rad,mesh,?_⟩
  change 2*C.error*W≤1
  unfold Coding.error; rw [mesh]
  field_simp
  linarith

theorem predicate {C : Common} {mix lo up bd : ℝ} {F : Formula} (E : Presentation C mix lo up bd F) :
    Lax641446.DemandTemplate.predicateLaw E.publicSeeds.positive E.publicSeeds.primary =
      Lax641446.TruthSlots.repeated E.D C.length := by
  have original := E.sampler.primary_law
  rw [←E.publicSeeds.primary_eq] at original
  let U := Lax641446.FourCalibration.uniform (Fin E.publicSeeds.count) ⟨⟨0,E.publicSeeds.positive⟩⟩
  have eq : Lax641446.DemandTemplate.predicateLaw E.publicSeeds.positive E.publicSeeds.primary =
      mapLaw (mapLaw U E.publicSeeds.primary) Lax641446.ScoreCells.Program.eval := by
    apply Lax641446Proofs.PrimitivePrograms.law_eq
    intro f
    simp [U,Lax641446.DemandTemplate.predicateLaw,Lax641446Proofs.PrefixLaws.mean_map]
  refine eq.trans (original.trans ?_)
  change productLaw (mixture E.M.system) (E.M.context+1) = productLaw (mixture (system E.D)) C.length
  rw [E.source,E.length_eq]

/--
---
conclusion: Lax641446.FormulaDemand.law
---
The public seed pushes forward to the full primary program distribution.
Its evaluation therefore has the repeated mixed conjunction law. Apply
the numerical demand template with this law at the specified assignment.
-/
theorem law {C : Common} {mix lo up bd : ℝ} {F : Formula} (E : Presentation C mix lo up bd F)
    {ss : List ℝ} (G : Grid E.bits C.queries ss) (w : Assignment E.bits) (g : ℝ → ℝ) (mg : Measurable g)
    (bounded : Lax641446.DemandSlots.BoundedOnIntervals g) :
    (template E G).average (fun s x => g (score E G s x w)) =
      Lax641446.TruthSlots.stack (Lax641446.TruthSlots.repeated E.D C.length) ss (fun B => g (B w)) 0 := by
  rw [←predicate E]
  exact Lax641446.DemandTemplate.evaluated G.coding ss E.publicSeeds.positive E.publicSeeds.primary G.fit w g mg bounded

/--
---
conclusion: Lax641446.FormulaDemand.tails
---
Encode the satisfying field oracle as masked bits. Its calibrated
conjunction rate and the admissible stage scales give the second and
fourth moments and symmetry for the actual numerical template. The
two-sided moment bound gives both tails at this same assignment.
-/
theorem tails {q : ℕ} (hq : 0<q) (A : Calibration q) (H : Plan (A.funding hq) A.common.queries) {mix : ℝ} {F : Formula}
    (E : Presentation A.common mix (lower q) (upper q) (clip q) F) (G : Grid E.bits A.common.queries (scales H))
    (sat : Satisfiable F) : BalancedDemand E G := by
  obtain ⟨f,lines,ordinary⟩ := E.yes sat
  let w := E.D.questions.encode E.D.walk.bit f
  have perfect : Perfect E.D w := by
    refine ⟨E.D.questions.parity E.D.walk.bit f lines,?_⟩
    intro j e pos
    apply Lax641446.FieldQuestions.encode_accepts _ _ E.D.walk.nontrivial_bit _ f e
    revert e
    exact Fin.cases (Lax641446.FieldQuestions.line_accepts _ f lines) (fun j e _ => ordinary j e) j
  let X := template E G
  let z := fun (s : Fin X.seeds) (v : Fin X.dimension → ℝ) => score E G s v w
  have rate : (system E.D).honest^A.common.length = A.common.hit := by
    rw [←E.hit_eq,Lax641446.ExteriorSelection.Tests.p,E.source,E.length_eq]
  have scalar (g : ℝ → ℝ) (m : Measurable g) (bd : Lax641446.DemandSlots.BoundedOnIntervals g) :
      X.average (fun s v => g (z s v)) = Lax641446.DemandSlots.average A.common.hit (scales H) g 0 := by
    rw [show X.average (fun s v => g (z s v)) = _ from Lax641446.FormulaDemand.law E G w g m bd,
      Lax641446Proofs.TruthSlots.evaluate_stack,Lax641446Proofs.TruthSlots.truth_rate E.D _ w perfect,rate]
    rfl
  have ad := (Lax641446.FundedHistory.stages H).2.1
  have stats := Lax641446Proofs.DemandSlots.template_moments X z A.common.hit (Lax641446.FrozenScoreExperiment.stages H.history) ad scalar
  have loc (s : Fin X.seeds) := Lax641446.DemandTemplate.local_score G.coding (scales H) E.publicSeeds.primary G.fit G.room
    (Lax641446.DemandTemplate.decodeSeed E.publicSeeds.count (scales H).length s)
  have norm := (Lax641446.DemandTemplate.counts G.coding (scales H) E.publicSeeds.positive E.publicSeeds.primary G.fit).2.2.2.2.2
  exact ⟨w,perfect,Lax641446Proofs.ScoreMoments.template_tails X z
    (fun s => (measurable_pi_apply w).comp (loc s).1) G.coding.radius
    (fun s => (loc s).2.mono fun _ h => h.2 w) norm stats.1 stats.2.1 stats.2.2⟩

/--
---
conclusion: Lax641446.FormulaDemand.family
---
Fix one funded schedule, choose its common grid, and then instantiate
the query programs for each formula. The resulting demand is normalized
and satisfies both tail bounds for every satisfiable input.
-/
theorem family (q : ℕ) (hq : 0<q) (mix : ℝ) (hm : 0<mix) (extraArity extraRadius : ℕ) (W : ℝ) :
    ∃ (A : Calibration q) (H : Plan (A.funding hq) A.common.queries) (a R m : ℕ),
      extraArity≤a ∧ extraRadius≤R ∧ ∀ F, ∃ (E : Presentation A.common mix (lower q) (upper q) (clip q) F)
        (G : Grid E.bits A.common.queries (scales H)),
        G.coding.arity=a ∧ G.coding.radius=R ∧ G.coding.mesh=m ∧ 2*G.coding.error*W≤1 ∧
        Lax641446.FiniteWeights.total (template E G).experiment.law=1 ∧ (Satisfiable F → BalancedDemand E G) := by
  obtain ⟨A,⟨H⟩,instances⟩ := Lax641446.FormulaSchedule.family q hq mix hm
  obtain ⟨a,R,m,ha,hR,grid⟩ := Lax641446.FormulaDemand.grids A.common.queries (scales H) extraArity extraRadius W
  refine ⟨A,H,a,R,m,ha,hR,fun F => ?_⟩
  obtain ⟨E⟩ := instances F
  obtain ⟨G,ar,rad,mesh,cost⟩ := grid E.bits
  have norm := (Lax641446.DemandTemplate.counts G.coding (scales H) E.publicSeeds.positive E.publicSeeds.primary G.fit).2.2.2.2.2
  exact ⟨E,G,ar,rad,mesh,cost,norm,Lax641446.FormulaDemand.tails hq A H E G⟩

end
end Lax641446Proofs.FormulaDemand
