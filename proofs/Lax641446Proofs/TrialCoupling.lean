import Lax641446.TrialCoupling
import Lax641446Proofs.CommonDraws

namespace Lax641446Proofs.TrialCoupling
open MeasureTheory Lax641446.ScoreCells Lax641446.PresentedTrials
open Lax641446.ScorePathMenu Lax641446.PrimaryScoreLaw Lax641446.ExteriorSelection
open Lax641446.WidthThreshold Lax641446.ScoreKeys Lax641446.ConditionalSlot
open Lax641446.FiniteLaws Lax641446.CommonDraws
noncomputable section
open scoped Classical ENNReal
open Lax641446.TrialCoupling
set_option backward.isDefEq.respectTransparency false

open Lax641446Proofs.ConditionalSlot
variable {b d k J : ℕ} {M : Tests b} {N : Tests d}

def latent (M : Tests b) (J : ℕ) (α : ℝ) (h0 : 0≤α) (h1 : α≤1) :=
  ∑ c : Option (Tag M J), ENNReal.ofReal ((labels M J α h0 h1).weight c) •
    (amplitude.prod time).map (Prod.mk c)

instance lf (M : Tests b) (J : ℕ) (α : ℝ) (h0 : 0≤α) (h1 : α≤1) :
    IsFiniteMeasure (latent M J α h0 h1) := by
  constructor
  rw [latent,Measure.finsetSum_apply]
  apply ENNReal.sum_lt_top.mpr
  intro c _
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

def inject (e : Option (Tag M J) ≃ Option (Tag N J)) (v : Mode N → Program d k × Program d k)
    (z : Option (Tag M J) × ℝ × ℝ) : Option (Tag N J) × Fresh d k :=
  (e z.1,v (chosen (e z.1)),z.2)

theorem send (α : ℝ) (h0 : 0≤α) (h1 : α≤1)
    (e : Option (Tag M J) ≃ Option (Tag N J)) (v : Mode N → Program d k × Program d k)
    (hw : ∀ c, (labels M J α h0 h1).weight c=(labels N J α h0 h1).weight (e c)) :
    MeasurePreserving (inject e v) (latent M J α h0 h1) (tagged J α h0 h1 v) := by
  have mi : Measurable (inject e v) :=
    ((measurable_of_finite e).comp measurable_fst).prodMk
      (((measurable_of_finite (fun c => v (chosen (e c)))).comp measurable_fst).prodMk measurable_snd)
  refine ⟨mi,?_⟩
  ext s hs
  rw [Measure.map_apply mi hs,latent,tagged,←e.sum_comp,Measure.finsetSum_apply,Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro c _
  have ms : Measurable (Prod.mk (e c) : Fresh d k → _) := measurable_const.prodMk measurable_id
  simp only [Measure.smul_apply,hw,fixedFresh,Measure.dirac_prod]
  have m₁ : Measurable (Prod.mk c : ℝ × ℝ → _) := measurable_const.prodMk measurable_id
  have m₂ : Measurable (Prod.mk (v (chosen (e c))) : ℝ × ℝ → _) := measurable_const.prodMk measurable_id
  rw [Measure.map_apply m₁ (mi hs),Measure.map_apply ms hs,Measure.map_apply m₂ (ms hs)]
  rfl

theorem chosen_map (r : Relabel M N) (c : Option (Tag M J)) :
    chosen (tagMap r J c)=modesMap r (chosen c) := by
  cases c <;> rfl

theorem payload (R : Cube b → Cube d → Prop)
    (u : Program b k × Program b k) (v : Program d k × Program d k)
    (h : Reads R u.1 v.1 ∧ Reads R u.2 v.2) :
    Coupled (fixedFresh u) (fixedFresh v) (Payload R) := by
  unfold fixedFresh
  rw [Measure.dirac_prod,Measure.dirac_prod]
  exact CommonDraws.map (CommonDraws.identical _) (measurable_const.prodMk measurable_id)
    (measurable_const.prodMk measurable_id) (fun _ _ e => ⟨h.1,h.2,e⟩)

/--
---
conclusion: Lax641446.TrialCoupling.trials
---
First couple the labels, then insert the prescribed program pair
and keep the same continuous data. The weights are unchanged by
the relabelling. Finally use an independent common primary amplitude.
-/
theorem trials (r : Relabel M N) (R : Cube b → Cube d → Prop)
    (J : ℕ) (α : ℝ) (h0 : 0≤α) (h1 : α≤1)
    (x : Program b k) (y : Program d k) (u : Mode M → Program b k × Program b k)
    (v : Mode N → Program d k × Program d k) (h : Reads R x y)
    (pairs : ∀ m, Reads R (u m).1 (v (modesMap r m)).1 ∧ Reads R (u m).2 (v (modesMap r m)).2) :
    Coupled (conditional J α h0 h1 x u) (conditional J α h0 h1 y v) (Linked r R) := by
  have ht : Coupled (tagged J α h0 h1 u) (tagged J α h0 h1 v)
      (fun a b => tagMap r J a.1=b.1 ∧ Payload R a.2 b.2) := by
    have weights (c : Option (Tag M J)) :
        (labels M J α h0 h1).weight c=(labels N J α h0 h1).weight (tagMap r J c) := by
      cases c
      · rfl
      · change α/Fintype.card (Tag M J)=α/Fintype.card (Tag N J)
        rw [Fintype.card_congr (Equiv.prodCongr (modesMap r) (Equiv.refl ((Fin J → Bool) × Bool)))]
    refine ⟨_,_,latent M J α h0 h1,inferInstance,_,_,send α h0 h1 (Equiv.refl _) u (fun _ => rfl),
      send α h0 h1 _ v weights,?_⟩
    intro z
    refine ⟨rfl,?_⟩
    simp only [inject,Equiv.refl_apply,Payload,chosen_map]
    exact ⟨(pairs _).1,(pairs _).2,trivial⟩
  have hp : Coupled ((Measure.dirac x).prod amplitude) ((Measure.dirac y).prod amplitude)
      (fun a b => Reads R a.1 b.1 ∧ a.2=b.2) := by
    rw [Measure.dirac_prod,Measure.dirac_prod]
    exact CommonDraws.map (CommonDraws.identical _) (measurable_const.prodMk measurable_id)
      (measurable_const.prodMk measurable_id) (fun _ _ e => ⟨h,e⟩)
  exact CommonDraws.weaken (Lax641446.CommonDraws.pair hp ht) (fun _ _ t => ⟨t.1.1,t.1.2,t.2⟩)

end
end Lax641446Proofs.TrialCoupling
