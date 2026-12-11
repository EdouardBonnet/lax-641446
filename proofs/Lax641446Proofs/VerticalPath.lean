import Lax641446.VerticalPath
import Lax641446Proofs.ForcedDecrease
import Lax641446Proofs.VerticalMatch

namespace Lax641446Proofs.VerticalPath
open MeasureTheory Lax641446.ScoreHistory Lax641446.ScoreFunding Lax641446.FundedHistory
open Lax641446.PresentedTrials Lax641446.ExteriorSelection Lax641446.RoundedScores
open Lax641446.ForcedProjections Lax641446.GradientChain Lax641446.ScorePathMenu Lax641446.AdaptiveSlot
open Lax641446.AdaptiveEndpoints Lax641446.ForcedPathLaw Lax641446.TimedSlot Lax641446.WidthThreshold Lax641446.FiniteWeights
open Lax641446.ScoreCells Lax641446.HistoryMarks Lax641446.MatchedGradients
open Lax641446.VerticalMatch Lax641446Proofs.ScoreErasureProduct
noncomputable section
open scoped Classical Interval
variable {b k : ℕ} {M : Tests b} {U : Parameters} {H : Plan U k}

/--
---
conclusion: Lax641446.VerticalPath.speed
---
Retiming preserves the fine address of every assignment. In an occupied
cell use its representative at the new time to read the vertical
endpoints at the old time. Both use the same fresh program. Their
difference has magnitude twice its hit indicator, for either sign.
An empty cell has zero velocity.
-/
theorem speed (D : Test H M) (v : Vertical M) (σ : History H M → Descriptor D) (x : Lax641446.ForcedPathLaw.Sample D) (u : ℝ)
    (c : Fin (count k H.history (D.pre.length+1))) :
    let y := rebuild D (.inl v) σ x
    let yu := rebuild D (.inl v) σ (retime D x u)
    |velocity D x.1.2 y c|≤2*indicator (Lax641446.VerticalMatch.hit D x.1.2 yu c) := by
  let i := x.1.2
  let y := rebuild D (.inl v) σ x
  let yu := rebuild D (.inl v) σ (retime D x u)
  let addr := Lax641446.HistoryPath.address (M:=M) (k:=k) H.history (D.pre.length+1)
  let w := representative D yu c
  let o := previous Fin.elim0 D.pre D.stage D.post (D.split ▸ y.2)
  have at_u (w') : addr yu w'=addr y w' := by
    rw [show yu=Lax641446.TimedSlot.curve D i y u from (Lax641446Proofs.ForcedVelocity.curve D (.inl v) σ x u).symm]
    exact (Lax641446Proofs.TimedSlot.change D i y u u).2.2 w'
  change |velocity D i y c|≤2*indicator (hit D i yu c)
  by_cases occupied : ∃ a, addr yu a=c
  · have at_w : addr yu w=c := by
      dsimp only [addr] at occupied
      simpa only [addr,w,representative,dif_pos occupied] using occupied.choose_spec
    have old : addr y w=c := (at_u w).symm.trans at_w
    have cell_speed : velocity D i y c=slope D i y w := old ▸ Lax641446Proofs.TimedSlot.cells D i y w
    have tagged : (Lax641446.SharedSlotPath.sample D i y).2=(some (.inl v,σ x.1.1,true),x.2) := Lax641446Proofs.SharedConditioning.sample_redraw D i _
    have retagged : (Lax641446.SharedSlotPath.sample D i yu).2=(some (.inl v,σ x.1.1,true),(retime D x u).2) :=
      Lax641446Proofs.SharedConditioning.sample_redraw D i _
    have bit : hit D i yu c=x.2.1.1.eval w := by unfold Lax641446.VerticalMatch.hit; rw [retagged]; rfl
    have eq := Lax641446Proofs.ForcedVelocity.jump o _ (.inl v) (σ x.1.1) x.2 tagged w
    rw [cell_speed,show slope D i y w=_ from eq,bit]
    change |sign (σ x.1.1 (cell o w))*indicator (x.2.1.1.eval w)-
      -sign (σ x.1.1 (cell o w))*indicator (x.2.1.1.eval w)|≤2*indicator (x.2.1.1.eval w)
    cases σ x.1.1 (cell o w) <;> cases x.2.1.1.eval w <;> norm_num [sign,indicator]
  · have no : ¬∃ w', addr y w'=c := fun ⟨a,ha⟩ => occupied ⟨a,(at_u a).trans ha⟩
    rw [show velocity D i y c=0 from dif_neg no,abs_zero]
    exact mul_nonneg (by norm_num) (Lax641446Proofs.FiniteWeights.indicator_nonneg _)

/--
---
conclusion: Lax641446.VerticalPath.change
---
Differentiate the fine lookup along the rebuilt path, bound each
cell's absolute contribution by its hit-weighted gradient, and apply
the fundamental theorem of calculus. The triangle inequality adds
the two coarse-to-fine endpoint errors.
-/
theorem change (D : Test H M) (P : Sampler M k) (v : Vertical M) (σ : History H M → Descriptor D) (ms : Measurable σ)
    (h : Score b → Bool) (mh : Measurable h) (sc : 0≤D.stage.scale) (x : Lax641446.ForcedPathLaw.Sample D) :
    let y := fun u => rebuild D (.inl v) σ (retime D x u)
    let f := Lax641446.ForcedDecrease.lookup D (.inl v) σ h D.pre.length x
    |f 1-f 0|≤difference H D.pre.length h (y 0)+difference H D.pre.length h (y 1)+
      2*D.stage.scale*(∫ u, Lax641446.VerticalMatch.mass D x.1.2 h (y u) ∂time) := by
  let s := D.stage.scale
  let t := D.pre.length+1
  let y := fun u => rebuild D (.inl v) σ (retime D x u)
  let y₀ := rebuild D (.inl v) σ x
  let f := Lax641446.ForcedDecrease.lookup D (.inl v) σ h D.pre.length x
  let F := Lax641446.ForcedDecrease.lookup D (.inl v) σ h t x
  let K := fun u => vector (M:=M) H h t (y u)
  let V := velocity D x.1.2 y₀
  let g := fun u => s*∑ c, V c*K u c
  let mass := fun u => Lax641446.VerticalMatch.mass D x.1.2 h (y u)
  have my : Measurable y := (Lax641446Proofs.ForcedPathLaw.rebuild_m D P (.inl v) _ ms).comp
    ((Lax641446Proofs.ForcedPathLaw.retime_m D).comp (measurable_const.prodMk measurable_id))
  have rk c : Regular (fun u => K u c) := (Lax641446Proofs.GradientChain.vector_regular H P h mh t c).comp my
  have rg : Regular g := (Lax641446Proofs.ScoreMarginals.reg_sum Finset.univ _ (fun c _ => (rk c).scale (V c))).scale s
  have rm : Regular mass := (Lax641446Proofs.VerticalMatch.mass_regular D P x.1.2 h mh).comp my
  have pt (u) : |g u|≤2*s*mass u := by
    have bd (c) := mul_le_mul_of_nonneg_right (speed D v σ x u c) (abs_nonneg (K u c))
    change |s*∑ c, V c*K u c|≤2*s*∑ c, |K u c| *indicator (hit D x.1.2 (y u) c)
    rw [abs_mul,abs_of_nonneg sc,mul_comm 2 s,mul_assoc,Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun c _ => ?_)) sc
    rw [abs_mul]
    exact (bd c).trans_eq (by ring)
  have deriv (u : ℝ) : HasDerivAt F (g u) u := by
    have path := Lax641446Proofs.TimedSlot.derivative D x.1.2 y₀ h mh u
    have eq (a) : Lax641446.TimedSlot.curve D x.1.2 y₀ a=y a := Lax641446Proofs.ForcedVelocity.curve D (.inl v) σ x a
    simp only [eq] at path
    exact path
  have gi : IntervalIntegrable g volume 0 1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (rg.integrable time)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=F) (f':=g) (fun u _ => deriv u) gi
  rw [intervalIntegral.integral_of_le zero_le_one] at eq
  have net : |F 1-F 0|≤2*s*∫ u, mass u ∂time := by
    change (∫ u, g u ∂time)=_ at eq
    rw [←eq,←integral_const_mul]
    exact abs_integral_le_integral_abs.trans (integral_mono (rg.integrable time).abs ((rm.integrable time).const_mul _) pt)
  change |f 1-f 0|≤|f 0-F 0|+|f 1-F 1|+2*s*(∫ u, mass u ∂time)
  calc
    _ = |(f 1-F 1)+(F 1-F 0)-(f 0-F 0)| := by congr 1; ring
    _ ≤ |(f 1-F 1)+(F 1-F 0)|+|f 0-F 0| := abs_sub _ _
    _ ≤ (|f 1-F 1|+|F 1-F 0|)+|f 0-F 0| := add_le_add_left (abs_add_le ..) _
    _ ≤ _ := by linarith
end
end Lax641446Proofs.VerticalPath
