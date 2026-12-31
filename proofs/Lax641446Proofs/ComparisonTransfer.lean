import Lax641446.ComparisonTransfer
import Lax641446Proofs.ScoreWriters

namespace Lax641446Proofs.ComparisonTransfer
open MeasureTheory Lax641446.RoundedScores Lax641446.ComparisonTemplates
open Lax641446.ScoreWriters Lax641446.FundedHistory Lax641446.FormulaSchedule
open Lax641446.ComparisonTransfer Lax641446.FormulaDemand Lax641446.FiniteWeights
open Lax641446.CompiledInstances Lax641446.GapReduction Lax641446.ScoreKeys
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

private def bad {b : ℕ} (R : ℕ) (side : Bool) (w : Assignment b) (X Y : Score b) :=
  if |(if side then Y else X) w|≤R then (0:ℝ) else 1

private theorem facts {b : ℕ} (R : ℕ) (side : Bool) (w : Assignment b) :
    Measurable (Function.uncurry (bad R side w)) ∧
    ∀ X Y, 0≤bad R side w X Y ∧ |bad R side w X Y|≤1 := by
  constructor
  · change Measurable (fun p : Score b × Score b =>
      if |(if side then p.2 else p.1) w|≤R then (0:ℝ) else 1)
    apply Measurable.ite _ measurable_const measurable_const
    exact measurableSet_le (continuous_abs.measurable.comp
      (show Measurable (fun p : Score b × Score b => (if side then p.2 else p.1) w) by
        cases side <;> simp <;> fun_prop)) measurable_const
  intro X Y
  unfold bad
  split_ifs <;> norm_num

/--
---
conclusion: Lax641446.ComparisonTransfer.bounded
---
For each assignment and endpoint, test membership outside the
allowed interval. Its old integral is zero. All new contributions
are nonnegative and their weights are positive, so this event is
null under each conditional law. Intersect over the finite set of
assignments and both endpoints.
-/
theorem bounded {b a d R : ℕ} (U : Scheme b a) (V : Scheme b d) (h : Same U V)
    (pos : ∀ s, 0<V.weight s) (old : U.bounded R) : V.bounded R := by
  intro s
  apply ae_all_iff.mpr
  intro side
  apply ae_all_iff.mpr
  intro w
  let f := bad R side w
  obtain ⟨mf,range⟩ := facts R side w
  have nil : U.raw f=0 := by
    apply Finset.sum_eq_zero
    intro t _
    rw [show (∫ z, f (U.score false t z) (U.score true t z) ∂U.law (U.pattern t)) = 0 from ?_,
      mul_zero]
    rw [←integral_zero (μ:=U.law (U.pattern t)) (G:=ℝ)]
    apply integral_congr_ae
    filter_upwards [old t] with z good
    cases side
    · exact if_pos (good false w)
    · exact if_pos (good true w)
  rw [h f mf ⟨1,fun X Y => (range X Y).2⟩] at nil
  have term (t : Fin V.seeds) (_ : t ∈ Finset.univ) :
      0≤(V.weight t:ℝ)*∫ z, f (V.score false t z) (V.score true t z) ∂V.law (V.pattern t) :=
    mul_nonneg (by exact_mod_cast (pos t).le) (integral_nonneg fun _ => (range _ _).1)
  have van := (Finset.sum_eq_zero_iff_of_nonneg term).mp nil s (Finset.mem_univ _)
  have ne : (V.weight s:ℝ)≠0 := by exact_mod_cast (pos s).ne'
  have m (i : Bool) : Measurable (V.score i s) := measurable_pi_lambda _ (fun _ => V.measurable _ _ _)
  have := V.finite (V.pattern s)
  have hi : Integrable (fun z => f (V.score false s z) (V.score true s z)) (V.law (V.pattern s)) :=
    Integrable.of_bound (mf.comp ((m false).prodMk (m true))).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun _ => by rw [Real.norm_eq_abs]; exact (range _ _).2))
  have ae := (integral_eq_zero_iff_of_nonneg (fun _ => (range _ _).1) hi).mp
    ((mul_eq_zero.mp van).resolve_left ne)
  filter_upwards [ae] with z hz
  change f _ _ = 0 at hz
  cases side <;> simpa [f,bad] using hz

theorem diff {b a d R : ℕ} (U : Scheme b a) (V : Scheme b d) (h : Same U V)
    (hu : U.bounded R) (hv : V.bounded R) (w : Assignment b) :
    U.raw (fun X Y => |X w-Y w|)=V.raw (fun X Y => |X w-Y w|) := by
  let f (X Y : Score b) := min |X w-Y w| (R+R:ℝ)
  have mf : Measurable (Function.uncurry f) := by unfold Function.uncurry f; fun_prop
  have eq {k : ℕ} (S : Scheme b k) (bnd : S.bounded R) : S.raw (fun X Y => |X w-Y w|)=S.raw f := by
    apply Finset.sum_congr rfl
    intro s _
    apply congrArg (_ * ·)
    apply integral_congr_ae
    filter_upwards [bnd s] with z hz
    exact (min_eq_left ((abs_sub _ _).trans (add_le_add (hz false w) (hz true w)))).symm
  rw [eq U hu,eq V hv]
  apply h f mf
  refine ⟨R+R,fun X Y => ?_⟩
  unfold f
  rw [abs_of_nonneg (by positivity)]
  exact min_le_right _ _

theorem enlarge {b k a : ℕ} {ss : List ℝ} (G : Grid b k ss) (fit : G.coding.arity≤a) :
    ∃ J : Grid b k ss, J.coding.arity=a ∧ J.coding.radius=G.coding.radius ∧
      J.coding.mesh=G.coding.mesh := by
  have rp : 0<G.coding.radius := by
    by_contra! h
    have r := Nat.eq_zero_of_le_zero h
    have e := G.coding.number
    rw [r,mul_zero,zero_mul] at e
    have two := G.two
    let i : Fin G.keys := ⟨0,by omega⟩
    let j : Fin G.keys := ⟨1,by omega⟩
    have same : i=j := by
      apply e.symm.injective
      apply Subtype.ext
      funext w
      exact Subsingleton.elim (α:=Fin 1) _ _
    exact (by decide : (0:ℕ)≠1) (congrArg Fin.val same)
  obtain ⟨two,C,ar,rad,mesh,_⟩ := Lax641446.KeyEnumeration.grid b a _ _ rp G.coding.positive
  have kc := Lax641446.KeyEnumeration.enumeration b a (0 : Fin (2*G.coding.radius*G.coding.mesh+1))
  refine ⟨⟨_,two,C,?_,?_,?_,?_⟩,ar,rad,mesh⟩
  · rw [ar]; exact G.fit.trans fit
  · rw [rad]; exact G.room
  · simpa only [Coding.error,mesh] using G.fine
  · simpa only [ar,rad,mesh] using kc.2.1.trans_eq kc.1

variable {q : ℕ} {hq : 0<q} {A : Calibration q} {mix : ℝ}
    {H : Plan (A.funding hq) A.common.queries} {E : Tests A mix}

/--
---
conclusion: Lax641446.ComparisonTransfer.assemble
---
Increase the grid arity without changing the radius or mesh.
The common integral identity preserves mass, all lookup costs
and the witness difference, clipping the latter at twice the
radius. Install the new sampler in the verified presentation
and apply the existing replicated graph construction.
-/
theorem assemble (V : Verified H E) (a : ℕ) (large : V.a≤a) (U : ∀ F, Scheme (E F).bits a)
    (same : ∀ F, Same (V.scheme F) (U F)) (pos : ∀ F s, 0<(U F).weight s)
    (D : Lax641446.DemandWriters.Draws A.common.queries)
    (S : Lax641446.ComparisonWriters.Samples a V.R V.m)
    (primary : ∀ F, Lax641446.DemandWriters.Reads D (encodeFormula F) (E F).publicSeeds.primary)
    (pairs : ∀ F, Lax641446.ComparisonWriters.Reads S (encodeFormula F) (U F)) :
    ∃ X : Formula → Source, Writers (fun F => (X F).tables.core q) ∧
      (∀ F, (X F).comparison.average (fun _ _ => 1) ≤ (V.W:ℝ)) ∧
      (∀ F, Satisfiable F → Lax641446.TruthSlots.Positive (X F)) ∧
      (∀ F, ¬ Satisfiable F → Lax641446.AnalyticSoundness.Negative (X F) q) := by
  have grids (F : Formula) : ∃ G : Grid (E F).bits A.common.queries (scales H),
      G.coding.arity=a ∧ G.coding.radius=V.R ∧ G.coding.mesh=V.m := by
    obtain ⟨G,ga,gr,gm⟩ := V.grids F
    obtain ⟨J,ja,jr,jm⟩ := enlarge G (ga.trans_le large)
    exact ⟨J,ja,jr.trans gr,jm.trans gm⟩
  have support (F : Formula) := Lax641446.ComparisonTransfer.bounded _ _ (same F) (pos F) (V.bounded F)
  have mass (F : Formula) := same F (fun _ _ => 1) measurable_const ⟨1,by simp⟩
  have data : ∃ W : Verified H E, W.a=a ∧ W.R=V.R ∧ W.m=V.m ∧ W.W=V.W ∧ HEq W.scheme U := by
    refine ⟨⟨a,V.R,V.m,V.W,U,grids,support,?_,?_,?_,?_⟩,rfl,rfl,rfl,rfl,HEq.rfl⟩
    · intro F
      rw [←mass]
      exact V.fine F
    · intro F
      rw [←mass]
      exact V.mass F
    · intro F w good
      rw [←diff _ _ (same F) (V.bounded F) (support F) w]
      exact V.truth F w good
    · intro F G h mh low
      apply V.estimates F G h mh
      have mg : Measurable (Function.uncurry (fun X Y => disagree (h X) (h Y))) :=
        (measurable_of_finite (Function.uncurry disagree)).comp
          ((mh.comp measurable_fst).prodMk (mh.comp measurable_snd))
      rw [same F _ mg ⟨1,fun X Y => by unfold disagree; split <;> norm_num⟩]
      exact low
  obtain ⟨W,wa,wr,wm,ww,he⟩ := data
  subst a
  have e := eq_of_heq he
  subst U
  have samples : ∃ B : Lax641446.ComparisonWriters.Samples W.a W.R W.m,
      ∀ F, Lax641446.ComparisonWriters.Reads B (encodeFormula F) (W.scheme F) := by
    rw [wr,wm]
    exact ⟨S,pairs⟩
  obtain ⟨B,hB⟩ := samples
  rw [←ww]
  exact Lax641446.ScoreWriters.assemble W ⟨D,B,primary,hB⟩

end
end Lax641446Proofs.ComparisonTransfer
