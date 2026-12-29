import Lax641446.ScoreWriters
import Lax641446Proofs.ComparisonWriters
import Lax641446Proofs.FormulaSoundness

namespace Lax641446Proofs.ScoreWriters
open MeasureTheory Lax641446.ScoreTestParameters Lax641446.FormulaSchedule Lax641446.FundedHistory
open Lax641446.FormulaDemand Lax641446.GapReduction Lax641446.ComparisonTemplates Lax641446.RoundedScores
open Lax641446.FiniteWeights Lax641446.CompiledInstances Lax641446.ScoreWriters
open Lax641446Proofs.MatrixEncoding Lax641446.DemandWriters Lax641446.KeyWriters
open Lax323828Proofs.PCPFoundation.Complexity
noncomputable section
variable {q : ℕ} {hq : 0 < q} {A : Calibration q} {mix : ℝ}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem verified_raw (H : Plan (A.funding hq) A.common.queries) (E : Tests A mix) :
    ∃ V : Verified H E, ∀ F, ∃ G : Grid (E F).bits A.common.queries (scales H),
      Lax641446.HistoryPrices.Accounts (V.scheme F) (fun g =>
        (Lax641446.ResamplingLaw.formula hq A H (E F) G).raw g +
        Lax641446.HistoryPrices.total H (Lax641446.HistoryPrices.original H (E F).sampler) g) := by
  obtain ⟨a,R,m,W,all⟩ := Lax641446Proofs.FormulaComparisons.family_raw hq A H
  have each (F : Formula) : ∃ U : Scheme (E F).bits a,
      (∃ G : Grid (E F).bits A.common.queries (scales H),
        G.coding.arity=a ∧ G.coding.radius=R ∧ G.coding.mesh=m) ∧
      (∃ G : Grid (E F).bits A.common.queries (scales H),
        Lax641446.HistoryPrices.Accounts U (fun g =>
          (Lax641446.ResamplingLaw.formula hq A H (E F) G).raw g +
          Lax641446.HistoryPrices.total H (Lax641446.HistoryPrices.original H (E F).sampler) g)) ∧
      U.bounded R ∧ 2*(1/(2*(m:ℝ)))*U.raw (fun _ _ => 1)≤1 ∧ U.raw (fun _ _ => 1)≤W ∧
      (∀ w, Lax641446.PrimitiveFamily.Perfect (E F).D w → U.raw (fun X Y => |X w-Y w|)<4) ∧
      ∀ (G : Grid (E F).bits A.common.queries (scales H)) (h : Score (E F).bits → Bool), Measurable h →
      U.raw (fun X Y => disagree (h X) (h Y))≤T q*Lax641446.FormulaHistory.variance (E F) G h →
      Lax641446.FormulaComparisons.Estimates H (E F) h (Lax641446.FormulaHistory.variance (E F) G h) := by
    obtain ⟨G,U,D,fine,rep,ar,rad,mesh,mass,truth,_,low⟩ := all (E F)
    subst a R m
    refine ⟨U,⟨G,rfl,rfl,rfl⟩,⟨G,rep⟩,?_,fine,mass,truth,fun _ => low⟩
    intro s
    filter_upwards [D.pair_local s] with v pair
    rintro (_|_) w
    · exact pair.1.2 w
    · exact pair.2.2 w
  choose U grid rp bound fine mass truth estimates using each
  exact ⟨⟨a,R,m,W,U,grid,bound,fine,mass,truth,estimates⟩,rp⟩

/--
---
conclusion: Lax641446.ScoreWriters.verified
---
Apply the comparison construction to the given formula tests. The
certificate gives both endpoint bounds on the same set of full measure.
Before rounding, the demand variance only depends on the formula tests
and the scale list. Its lookup estimates thus apply on every numbering
of these grids.
-/
theorem verified (H : Plan (A.funding hq) A.common.queries) (E : Tests A mix) :
    Nonempty (Verified H E) := by
  obtain ⟨V,_⟩ := verified_raw H E
  exact ⟨V⟩

variable {H : Plan (A.funding hq) A.common.queries} {E : Tests A mix}

private theorem number_size {b n a R m : ℕ} (C : Lax641446.ScoreKeys.Coding b n)
    (ar : C.arity=a) (rad : C.radius=R) (mesh : C.mesh=m) (B : Reader a (2*R*m+1)) :
    B.size b=n := by
  subst a R m
  simpa using Fintype.card_congr ((B.number b).symm.trans C.number)

private theorem grid_data (V : Verified H E) (B : Reader V.a (2*V.R*V.m+1)) :
    0<V.m ∧ (scales H).length*A.common.queries≤V.a ∧
    Lax641446.PrimaryScoreLaw.radius (scales H)≤V.R ∧ 1/(2*(V.m:ℝ))<1/16 ∧
    ∀ F, 2≤B.size (E F).bits ∧
      B.size (E F).bits≤((E F).bits+1)^V.a*(2*V.R*V.m+1)^(2^V.a) := by
  obtain ⟨G,ar,rad,mesh⟩ := V.grids []
  refine ⟨mesh ▸ G.coding.positive,ar ▸ G.fit,rad ▸ G.room,?_,?_⟩
  · rw [←mesh]
    exact G.fine
  · intro F
    obtain ⟨J,ja,jr,jm⟩ := V.grids F
    rw [number_size J.coding ja jr jm B]
    exact ⟨J.two,by rw [←ja,←jr,←jm]; exact J.key_count⟩

/--
---
conclusion: Lax641446.ScoreWriters.assemble
---
Install the polynomial-time key numbering in every formula grid.
The two sampler programs give the lower and upper integer tables.
Compute the multiplier from the key count, the product seed count
and the fixed demand denominator. Apply the graph and threshold
writers and the satisfying and unsatisfiable score estimates to the
same experiments.
-/
theorem assemble (V : Verified H E) (P : Algorithms V) :
    ∃ X : Formula → Source, Writers (fun F => (X F).tables.core q) ∧
      (∀ F, (X F).comparison.average (fun _ _ => 1) ≤ (V.W:ℝ)) ∧
      (∀ F, Satisfiable F → Lax641446.TruthSlots.Positive (X F)) ∧
      (∀ F, ¬ Satisfiable F → Lax641446.AnalyticSoundness.Negative (X F) q) := by
  obtain ⟨B⟩ := Lax641446Proofs.KeyWriters.numbering V.a (2*V.R*V.m+1) (Nat.succ_pos _)
  obtain ⟨hm,fit,room,fine,size⟩ := grid_data V B
  let G (F : Formula) : Grid (E F).bits A.common.queries (scales H) :=
    ⟨B.size (E F).bits,(size F).1,coding B hm (E F).bits,fit,room,fine,(size F).2⟩
  let Z : Lax641446.FormulaComparisons.Construction q hq mix :=
    ⟨A,H,E,G,V.scheme,fun F => Lax641446Proofs.FormulaScores.certify (E F) (G F) (V.scheme F) (V.bounded F),V.fine⟩
  refine ⟨Z.source,?_,V.mass,?_,?_⟩
  · let D := P.demand
    obtain ⟨M,S,run,slots,primary⟩ := Lax641446Proofs.DemandWriters.compile D (scales H) B hm fit
    obtain ⟨N,U,run',pairs⟩ := Lax641446Proofs.ComparisonWriters.compile P.comparison B hm D.bits D.bits_time
    let keys (z : BitString) := B.size (D.bits z)
    let mult (z : BitString) := (4*q+1)*keys z + D.count z^(scales H).length*(10^6*(M.slots+1))+1
    have keysTime := B.count_time _ D.bits_time
    have powTime := Lax641446Proofs.KeyWriters.power (unary_of_machine D.count_time) (scales H).length
    have multTime : Polytime id Lax641446.MatrixEncoding.unary mult := machine_of_unary
      ((((UnaryFn.const (4*q+1)).mul (unary_of_machine keysTime)).add
        (powTime.mul (UnaryFn.const (10^6*(M.slots+1))))).add (UnaryFn.const 1))
    apply Lax641446Proofs.SeedTables.writers (fun F => (Z.source F).tables) q M N S U keys mult
      run run' keysTime multTime
    · intro F
      have hb : D.bits (encodeFormula F) = (E F).bits := (P.primary F).bits
      have hc : D.count (encodeFormula F) = (E F).publicSeeds.count := (P.primary F).count
      dsimp only [keys,mult]
      rw [hb,hc,slots]
      exact ⟨rfl,rfl⟩
    · intro F
      exact primary (E F).publicSeeds.positive _ _ (P.primary F)
    · intro F
      exact pairs (V.scheme F) _ (P.primary F).bits (P.pairs F)
  · intro F sat
    exact Lax641446Proofs.FormulaScores.positive hq A H (E F) (G F) (V.scheme F) (Z.checked F)
      (Z.fine F) sat (fun w hw => (V.truth F w hw).le)
  · intro F no
    exact Lax641446Proofs.FormulaSoundness.negative Z F no (V.estimates F (G F))

end
end Lax641446Proofs.ScoreWriters
