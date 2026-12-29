import Lax641446.FormulaComparisons
import Lax641446Proofs.StageComparisons
import Lax641446Proofs.FormulaHistory

namespace Lax641446Proofs.FormulaComparisons
open MeasureTheory Lax641446.ScoreFunding Lax641446.FundedHistory Lax641446.ScoreHistory Lax641446.ScoreTestParameters
open Lax641446.FormulaSchedule Lax641446.GapReduction Lax641446.RoundedScores Lax641446.FiniteWeights
open Lax641446.ExteriorSelection Lax641446.ComparisonTemplates Lax641446.FormulaDemand Lax641446.FormulaComparisons
open scoped Classical
noncomputable section
variable {q k : ℕ} {U : Parameters}

private theorem split (H : Plan U k) (j : Fin U.stages) : H.choices.reverse=before H j++choice H j::afterStage H j := by
  simp only [before,choice,afterStage,List.getElem_cons_drop,List.take_append_drop]

private theorem form_count {b : ℕ} (M : Tests b) : Fintype.card (Lax641446.StageComparisons.Form M)=4+2*Lax641446.ScorePathMenu.modes M := by
  simp only [Lax641446.StageComparisons.Form,Lax641446.ForcedHistory.Request,Lax641446.ScorePathMenu.Mode,Lax641446.ScorePathMenu.modes,Fintype.card_option,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool]
  omega

private theorem bound_sum {n : ℕ} (f : Fin n → ℝ) (C : ℝ) (le : ∀ i, f i≤C) : (∑ i, f i)≤n*C := by
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) fun i _ => le i

theorem family_raw (hq : 0<q) (A : Calibration q) (H : Plan (A.funding hq) A.common.queries) :
    ∃ (a R m W : ℕ), ∀ {mix : ℝ} {F : Formula} (E : Presentation A.common mix (lower q) (upper q) (clip q) F),
      ∃ (G : Grid E.bits A.common.queries (scales H)) (V : Scheme E.bits G.coding.arity)
        (D : Lax641446.FormulaScores.Certificate E G V) (fine : 2*G.coding.error*V.raw (fun _ _ => 1)≤1),
        Lax641446.HistoryPrices.Accounts V (fun g =>
          (Lax641446.ResamplingLaw.formula hq A H E G).raw g +
          Lax641446.HistoryPrices.total H (Lax641446.HistoryPrices.original H E.sampler) g) ∧
      G.coding.arity=a ∧ G.coding.radius=R ∧ G.coding.mesh=m ∧ V.raw (fun _ _ => 1)≤W ∧
        (∀ w, Lax641446.PrimitiveFamily.Perfect E.D w → V.raw (fun X Y => |X w-Y w|)<4) ∧
        (Satisfiable F → Lax641446.TruthSlots.Positive (Lax641446.FormulaScores.source E G V D fine)) ∧
        ∀ h : Score E.bits → Bool, Measurable h →
          V.raw (fun X Y => disagree (h X) (h Y))≤T q*Lax641446.FormulaHistory.variance E G h →
          Estimates H E h (Lax641446.FormulaHistory.variance E G h) := by
  let P := A.funding hq
  let len := endSize A.common.queries 0 H.history
  let t := A.stages-1
  let r₀ := (⌈Lax641446.CumulativeComparison.radius H t⌉₊:ℝ)+H.radius A.stages
  let r (j : Fin A.stages) := ⌈Lax641446.CumulativeComparison.radius H j⌉₊ + Lax641446.StageComparisons.radius H (before H j) (choice H j)
  let R₀ := ⌈r₀⌉₊+Finset.univ.sup r
  let K := Finset.univ.sup (fun j : Fin A.stages => ⌈Lax641446.StageComparisons.capacity H (before H j) (choice H j)⌉₊)
  let N := A.stages*(4+2*A.common.modes)
  let lastMass := (Lax641446.HistoryVariation.cells H t:ℝ)*(15/(8*H.radius A.stages))
  let B : ℝ := Lax641446.FormulaHistory.mass hq A+lastMass+(N:ℝ)*K
  let W := ⌈B⌉₊
  obtain ⟨a,R,m,arity,range,grids⟩ := Lax641446Proofs.FormulaDemand.grids A.common.queries (scales H) (len+len) R₀ (W:ℝ)
  refine ⟨a,R,m,W,?_⟩
  intro mix F E
  obtain ⟨G,ga,gr,gm,mesh⟩ := grids E.bits
  have fit : len+len≤G.coding.arity := ga ▸ arity
  have lastRoom : r₀≤G.coding.radius := (Nat.le_ceil _).trans (by rw [gr]; exact_mod_cast (show ⌈r₀⌉₊≤R by dsimp only [R₀] at range; omega))
  have room (j : Fin A.stages) : r j≤G.coding.radius := by
    rw [gr]; have h := Finset.le_sup (f:=r) (Finset.mem_univ j); dsimp only [R₀] at range; omega
  have cum (j : Fin A.stages) : Lax641446.CumulativeComparison.radius H j≤G.coding.radius := by
    apply (Nat.le_ceil _).trans
    exact_mod_cast (Nat.le_add_right _ _).trans (room j)
  have stageRoom (j : Fin A.stages) : Lax641446.StageComparisons.radius H (before H j) (choice H j)≤G.coding.radius := (Nat.le_add_left _ _).trans (room j)
  obtain ⟨V₀,rp₀,b₀,m₀,tr₀,lo₀⟩ := Lax641446Proofs.FormulaHistory.on_grid_raw hq A H E G fit cum
  obtain ⟨V₁,rp₁,b₁,m₁,tr₁,lo₁⟩ := Lax641446Proofs.HistoryVariation.final_level_raw H E.sampler G.coding.arity G.coding.radius fit lastRoom
  let I := Fin A.stages × Lax641446.StageComparisons.Form E.M
  let e := Fintype.equivFin I
  have num : Fintype.card I=N := by simp only [I,Fintype.card_prod,Fintype.card_fin,form_count,E.modes_eq,N]
  have parts (x : I) := Lax641446Proofs.StageComparisons.realized_raw hq A H E (before H x.1) (choice H x.1) (afterStage H x.1) (split H x.1) x.2 G.coding.arity G.coding.radius fit (stageRoom x.1)
  choose Z rpz bz mz trz loz using parts
  let n := Fintype.card I
  let S : Fin (n+2) → Scheme E.bits G.coding.arity := Fin.cases V₀ (Fin.cases V₁ (fun i => Z (e.symm i)))
  have nh : 0<n+2 := Nat.succ_pos _
  let V := combine nh S
  have bd : V.bounded G.coding.radius := Lax641446Proofs.ComparisonTemplates.bounded_sum nh S _ <| Fin.cases b₀ (Fin.cases b₁ (fun i => bz (e.symm i)))
  have total (g : Score E.bits → Score E.bits → ℝ) (mg : Measurable (Function.uncurry g)) :
      V.raw g = V₀.raw g+(V₁.raw g + (∑ i, (Z (e.symm i)).raw g)) := by
    rw [Lax641446Proofs.ComparisonTemplates.sum nh S g mg,Fin.sum_univ_succ,Fin.sum_univ_succ]
    rfl
  have mass : V.raw (fun _ _ => 1)≤W := by
    rw [total _ measurable_const,m₀]
    have each (i : Fin n) : (Z (e.symm i)).raw (fun _ _ => 1)≤K := by
      apply (mz _).trans (le_trans (Nat.le_ceil _) ?_)
      exact_mod_cast Finset.le_sup (f:=fun j : Fin A.stages => ⌈Lax641446.StageComparisons.capacity H (before H j) (choice H j)⌉₊) (Finset.mem_univ (e.symm i).1)
    apply le_trans _ (Nat.le_ceil B)
    have sum := bound_sum _ (K:ℝ) each
    change n=N at num
    rw [show (n:ℝ)=N by exact_mod_cast num] at sum
    change _≤Lax641446.FormulaHistory.mass hq A+lastMass+(N:ℝ)*K
    change V₁.raw _≤lastMass at m₁
    linarith only [m₁,sum]
  have witness (w : Assignment E.bits) (ok : Lax641446.PrimitiveFamily.Perfect E.D w) : V.raw (fun X Y => |X w-Y w|)<4 := by
    let g (X Y : Score E.bits) := |X w-Y w|
    have mg : Measurable (Function.uncurry g) := continuous_abs.measurable.comp (((measurable_pi_apply w).comp measurable_fst).sub ((measurable_pi_apply w).comp measurable_snd))
    change V.raw g<4
    rw [total g mg,tr₁]
    have tail := bound_sum (fun i : Fin n => (Z (e.symm i)).raw g) P.budget (fun i => trz _ w ok)
    change n=N at num
    rw [show (n:ℝ)=N by exact_mod_cast num] at tail
    have paid := (Lax641446Proofs.ScoreFunding.total P).2
    have nonneg : 0≤P.budget := by unfold Parameters.budget; positivity
    have cheaper : (N:ℝ)*P.budget<1 := by
      refine lt_of_le_of_lt ?_ paid
      apply mul_le_mul_of_nonneg_right _ nonneg
      change (A.stages*(4+2*A.common.modes):ℕ)≤(A.stages:ℝ)*(5+2*(A.common.modes:ℝ))
      push_cast
      nlinarith [Nat.cast_nonneg (α:=ℝ) A.stages]
    have small := tr₀ w ok
    change V₀.raw g<2 at small
    linarith only [tail,cheaper,small]
  have data := Lax641446Proofs.FormulaScores.certify E G V bd
  have fine : 2*G.coding.error*V.raw (fun _ _ => 1)≤1 := (mul_le_mul_of_nonneg_left mass (mul_nonneg (by norm_num) (by unfold Lax641446.ScoreKeys.Coding.error; positivity))).trans mesh
  have integral : Lax641446.HistoryPrices.Accounts V (fun g =>
      (Lax641446.ResamplingLaw.formula hq A H E G).raw g +
      Lax641446.HistoryPrices.total H (Lax641446.HistoryPrices.original H E.sampler) g) := by
    intro g mg
    rw [total g mg.1,rp₀ g mg,rp₁ g mg,add_assoc]
    have rename : (∑ i, (Z (e.symm i)).raw g) = ∑ x, (Z x).raw g := e.symm.sum_comp (fun x => (Z x).raw g)
    rw [rename]
    simp_rw [fun i => rpz i g mg]
    rfl
  refine ⟨G,V,data,fine,integral,ga,gr,gm,mass,witness,fun sat => Lax641446Proofs.FormulaScores.positive hq A H E G V data fine sat (fun w good => (witness w good).le),?_⟩
  intro h mh low
  let g := fun X Y : Score E.bits => disagree (h X) (h Y)
  have mg : Measurable (Function.uncurry g) := (measurable_of_finite (Function.uncurry disagree)).comp ((mh.comp measurable_fst).prodMk (mh.comp measurable_snd))
  have each (i : Fin (n+2)) := (Lax641446Proofs.FormulaHistory.components nh S i g mg (fun _ _ => Lax641446Proofs.FiniteWeights.disagree_nonneg _ _)).trans low
  refine ⟨lo₀ h mh (each 0),(lo₁ h mh).trans (each (0:Fin (n+1)).succ),?_⟩
  intro j form
  let x : I := (j,form)
  have localCost : (Z x).raw g≤T q*Lax641446.FormulaHistory.variance E G h := by
    have i := each (e x).succ.succ
    change (Z (e.symm (e x))).raw g≤_ at i
    simpa only [Equiv.symm_apply_apply] using i
  exact loz x h mh _ localCost

/--
---
conclusion: Lax641446.FormulaComparisons.family
---
Take a common upper bound on all stage radii and numerical masses,
then choose the grid. Combine the refresh and cumulative forms, the
final variation and all remaining stage forms. There are four plus
twice the mode count of these remaining forms per stage. Their total
witness cost is below one. Nonnegativity of all the comparison costs
transfers a low-cost lookup to every required individual estimate.
-/
theorem family (hq : 0<q) (A : Calibration q) (H : Plan (A.funding hq) A.common.queries) :
    ∃ (a R m W : ℕ), ∀ {mix : ℝ} {F : Formula} (E : Presentation A.common mix (lower q) (upper q) (clip q) F),
      ∃ (G : Grid E.bits A.common.queries (scales H)) (V : Scheme E.bits G.coding.arity)
        (D : Lax641446.FormulaScores.Certificate E G V) (fine : 2*G.coding.error*V.raw (fun _ _ => 1)≤1),
        G.coding.arity=a ∧ G.coding.radius=R ∧ G.coding.mesh=m ∧ V.raw (fun _ _ => 1)≤W ∧
        (∀ w, Lax641446.PrimitiveFamily.Perfect E.D w → V.raw (fun X Y => |X w-Y w|)<4) ∧
        (Satisfiable F → Lax641446.TruthSlots.Positive (Lax641446.FormulaScores.source E G V D fine)) ∧
        ∀ h : Score E.bits → Bool, Measurable h →
          V.raw (fun X Y => disagree (h X) (h Y))≤T q*Lax641446.FormulaHistory.variance E G h →
          Estimates H E h (Lax641446.FormulaHistory.variance E G h) := by
  obtain ⟨a,R,m,W,all⟩ := family_raw hq A H
  refine ⟨a,R,m,W,?_⟩
  intro mix F E
  obtain ⟨G,V,D,fine,_,rest⟩ := all E
  exact ⟨G,V,D,fine,rest⟩

/--
---
conclusion: Lax641446.FormulaComparisons.instances
---
First choose the calibration and schedule, then the common grid and
mass bound. Choose the formula presentations and the numerical schemes
provided on this grid. Reading the comparisons and the demand of their
actual score sources gives the witness and lookup estimates for every
input formula with this single rational bound.
-/
theorem instances (q : ℕ) (hq : 0<q) (mix : ℝ) (hm : 0<mix) :
    ∃ (Z : Construction q hq mix) (W : ℚ) (a R m : ℕ),
      (∀ F, (Z.grid F).coding.arity=a ∧ (Z.grid F).coding.radius=R ∧ (Z.grid F).coding.mesh=m) ∧
      (∀ F, (Z.source F).comparison.average (fun _ _ => 1)≤(W:ℝ)) ∧
      (∀ F, Satisfiable F → Lax641446.TruthSlots.Positive (Z.source F)) ∧
      ∀ F, ∀ h : Score (Z.tests F).bits → Bool, Measurable h →
        let X := Z.source F
        let m₀ := X.demand.average (fun s v => indicator (h (X.demandScore s v)))
        let ν := m₀*(1-m₀)
        X.comparison.average (fun s v => disagree (h (X.first s v)) (h (X.second s v)))≤100*q*ν →
          Estimates Z.plan (Z.tests F) h ν := by
  obtain ⟨A,⟨H⟩,inputs⟩ := Lax641446Proofs.FormulaSchedule.family q hq mix hm
  let E (F : Formula) := (inputs F).some
  obtain ⟨a,R,m,W,all⟩ := family hq A H
  choose G V D fine ar rad mesh mass truth yes low using (fun F => all (E F))
  let Z : Construction q hq mix := ⟨A,H,E,G,V,D,fine⟩
  refine ⟨Z,W,a,R,m,fun F => ⟨ar F,rad F,mesh F⟩,?_,yes,?_⟩
  · intro F
    change (V F).raw (fun _ _ => 1) ≤ ((W:ℚ):ℝ)
    exact_mod_cast mass F
  · intro F h mh
    exact low F h mh

end
end Lax641446Proofs.FormulaComparisons
