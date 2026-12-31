import Lax641446.ScoreAmplitudeBounds
import Lax641446Proofs.PrimaryScoreCoordinates

namespace Lax641446Proofs.ScoreAmplitudeBounds
open MeasureTheory ProbabilityTheory Filter
open Lax641446.ScoreFreezing Lax641446.ScoreMarginals Lax641446.ScoreCapture Lax641446.ScoreAmplitudeBounds
open Lax641446.EntropyRounding Lax641446.PrimaryScoreCoordinates Lax641446.PrimaryScoreLaw
open Lax641446.ExteriorSelection Lax641446.RoundedScores Lax641446.FiniteWeights Lax641446.ScoreNoiseSpectrum
open Lax641446Proofs.ScoreErasureProduct Lax641446Proofs.ScoreMarginals Lax641446Proofs.PrefixLaws
open scoped Classical
noncomputable section
variable {M : ℕ} {h : Fin M → ℕ}
variable {X : Coord h → Type} [∀ c, MeasurableSpace (X c)] (μ : (c : Coord h) → Measure (X c))
variable [∀ c, IsProbabilityMeasure (μ c)]

private theorem splice_at (S : Finset (Coord h)) (x : (i : Coord h) → X i) : Measurable (splice S x) :=
  (measurable_splice S).comp (measurable_const.prodMk measurable_id)

/--
---
conclusion: Lax641446.ScoreAmplitudeBounds.tower
---
Averaging a conditional increment keeps the intersection of the two
revealed sets. In the first term this retains the whole distinguished
slot. In the second term it retains only that slot's presentation in
addition to the frozen slots.
-/
theorem tower (F : Finset (Slot h)) (i : Slot h) (f : ((c : Coord h) → X c) → ℝ)
    (mf : Measurable f) (C : ℝ) (cap : ∀ x, |f x| ≤ C) (x : (c : Coord h) → X c) :
    reveal μ (both F i) (basic μ F i f) x = reveal μ (both F i) f x - reveal μ (present F i) f x := by
  let A := both F i
  let B := background F
  let T := insert (i,true) B
  have inter : A ∩ T = A := by
    ext c
    obtain ⟨j,d⟩ := c
    cases d <;> simp [A,T,B,both,present,background,presentations]
    all_goals tauto
  have prior : A ∩ B = present F i := by
    ext c
    obtain ⟨j,d⟩ := c
    cases d <;> simp [A,B,both,present,background,presentations]
    all_goals tauto
  have reg : Regular f := ⟨mf,C,cap⟩
  have r (S) := (regular_reveal μ S reg).comp (splice_at A x)
  change (∫ y, (reveal μ T f (splice A x y)-reveal μ B f (splice A x y)) ∂Measure.pi μ) = _
  rw [integral_sub ((r T).integrable _) ((r B).integrable _)]
  change reveal μ A (reveal μ T f) x - reveal μ A (reveal μ B f) x = _
  rw [Lax641446.ScoreMarginals.commute μ A T f mf C cap,Lax641446.ScoreMarginals.commute μ A B f mf C cap,inter,prior]

private theorem first_order (g : ((c : Coord h) → X c) → ℝ) (reg : Regular g) :
    (∑ i : Slot h, ∫ x, (reveal μ {(i,true)} g x - ∫ y, g y ∂Measure.pi μ)^2 ∂Measure.pi μ) ≤
      (∫ x, (g x)^2 ∂Measure.pi μ) - (∫ y, g y ∂Measure.pi μ)^2 := by
  obtain ⟨mg,C,cap⟩ := reg
  let E := Lax641446.ScoreNoiseSpectrum.mass μ g
  let single : Slot h ↪ Finset (Coord h) := ⟨fun i => {(i,true)},fun _ _ eq => congrArg Prod.fst (Finset.singleton_injective eq)⟩
  have bottom (x) : reveal μ ∅ g x = ∫ y, g y ∂Measure.pi μ  := by
    have eq (y : (c : Coord h) → X c) : splice ∅ x y = y := by funext c; simp [splice]
    simp [reveal,eq]
  have top (x) : reveal μ Finset.univ g x = g x  := by
    have eq (y : (c : Coord h) → X c) : splice Finset.univ x y = x := by funext c; simp [splice]
    simp [reveal,eq]
  have zero := Lax641446.ScoreMarginals.energy μ ∅ g mg C cap
  simp only [bottom,integral_const,Finset.powerset_empty,Finset.sum_singleton] at zero
  have e0 : (∫ y, g y ∂Measure.pi μ)^2 = E ∅ := by simpa [E,Lax641446.ScoreNoiseSpectrum.mass] using zero
  have all := Lax641446.ScoreMarginals.energy μ Finset.univ g mg C cap
  simp only [top,Finset.powerset_univ] at all
  have one (i : Slot h) : (∫ x, (reveal μ {(i,true)} g x - ∫ y, g y ∂Measure.pi μ)^2 ∂Measure.pi μ) = E (single i) := by
    have step := Lax641446.ScoreMarginals.increment μ ∅ {(i,true)} (Finset.empty_subset _) g mg C cap
    rw [Lax641446.ScoreMarginals.energy μ _ g mg C cap,Lax641446.ScoreMarginals.energy μ _ g mg C cap] at step
    have ps : ({(i,true)} : Finset (Coord h)).powerset = {∅,{(i,true)}} := by
      simpa using Finset.powerset_insert (∅ : Finset (Coord h)) (i,true)
    change _ = ∫ x, (component μ g {(i,true)} x)^2 ∂Measure.pi μ
    simpa [bottom,ps] using step
  simp_rw [one]
  rw [all,e0,le_sub_iff_add_le]
  calc
    _ = ∑ t ∈ insert ∅ (Finset.univ.map single), E t := by
      rw [Finset.sum_insert,Finset.sum_map,add_comm]
      intro mem
      obtain ⟨i,_,eq⟩ := Finset.mem_map.mp mem
      exact Finset.singleton_ne_empty (i,true) eq
    _ ≤ ∑ t, E t := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun t _ _ => integral_nonneg fun _ => sq_nonneg _

private theorem local_bound (F : Finset (Slot h)) (f : ((c : Coord h) → X c) → ℝ) (reg : Regular f)
    (x : (c : Coord h) → X c) : localEnergy μ F f x ≤ reveal μ (background F) (fun y => (f y)^2) x -
      (reveal μ (background F) f x)^2 := by
  let B := background F
  let g := fun y => f (splice B x y)
  have frozen (y z : (c : Coord h) → X c) : splice B (splice B x y) z = splice B x z := by
    funext c
    by_cases hc : c ∈ B <;> simp [splice,hc]
  have merge (i : Slot h) (y z : (c : Coord h) → X c) :
      splice (insert (i,true) B) (splice B x y) z = splice B x (splice {(i,true)} y z) := by
    funext c
    by_cases hc : c ∈ B <;> by_cases eq : c = (i,true) <;> simp [splice,hc,eq] at *
  have point (i : Slot h) (y) : basic μ F i f (splice B x y) =
      reveal μ {(i,true)} g y - ∫ z, g z ∂Measure.pi μ := by
    change (∫ z, f (splice (insert (i,true) B) (splice B x y) z) ∂Measure.pi μ) -
      (∫ z, f (splice B (splice B x y) z) ∂Measure.pi μ) = _
    simp only [merge,frozen,g,reveal]
  change (∑ i : Slot h, ∫ y, (basic μ F i f (splice B x y))^2 ∂Measure.pi μ) ≤ _
  simp only [point]
  exact first_order μ g (reg.comp (splice_at B x))

private theorem boolean_reg (H : ((c : Coord h) → X c) → Bool) (mH : Measurable H) :
    Regular (fun y => indicator (H y)) :=
  ⟨(measurable_of_finite indicator).comp mH,1,fun x => by cases hy : H x <;> simp [hy,indicator]⟩

/--
---
conclusion: Lax641446.ScoreAmplitudeBounds.conditional
---
After fixing the background, use the orthogonal singleton components
of the remaining lookup. Their total energy is bounded by the
conditional variance of a Boolean variable, which is at most a quarter.
-/
theorem conditional (F : Finset (Slot h)) (H : ((c : Coord h) → X c) → Bool)
    (mH : Measurable H) (x : (c : Coord h) → X c) :
    localEnergy μ F (fun y => indicator (H y)) x ≤ 1/4 := by
  let f := fun y => indicator (H y)
  have sq (y) : (f y)^2 = f y := by cases hy : H y <;> simp [f,hy,indicator]
  have le := local_bound μ F f (boolean_reg H mH) x
  simp only [sq] at le
  nlinarith only [le,sq_nonneg (reveal μ (background F) f x-1/2)]

private theorem regular_local (F : Finset (Slot h)) (f : ((c : Coord h) → X c) → ℝ) (reg : Regular f) :
    Regular (localEnergy μ F f) := by
  let B := background F
  have each i := regular_reveal μ B (((regular_reveal μ (insert (i,true) B) reg).sub (regular_reveal μ B reg)).sq)
  choose C cap using fun i => (each i).2
  refine ⟨Finset.measurable_fun_sum _ (fun i _ => (each i).1), ∑ i, C i,fun x => ?_⟩
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => cap i x)

theorem fixed_mean (F : Finset (Slot h)) (H : ((c : Coord h) → X c) → Bool) (mH : Measurable H) :
    let f := fun y => indicator (H y)
    let m := ∫ x, f x ∂Measure.pi μ
    (∫ x, localEnergy μ F f x ∂Measure.pi μ)≤m*(1-m) := by
  let f := fun y => indicator (H y)
  let m := ∫ x, f x ∂Measure.pi μ
  let B := background F
  have reg : Regular f := boolean_reg H mH
  have r := regular_reveal μ B reg
  have sq (y) : (f y)^2 = f y := by cases hy : H y <;> simp [f,hy,indicator]
  have point (x) : localEnergy μ F f x ≤ reveal μ B f x - (reveal μ B f x)^2 := by
    simpa only [sq] using local_bound μ F f reg x
  have bound := integral_mono ((regular_local μ F f reg).integrable (Measure.pi μ)) ((r.sub r.sq).integrable (Measure.pi μ)) point
  rw [integral_sub (r.integrable _) (r.sq.integrable _),expectation μ B reg] at bound
  obtain ⟨mr,C,cap⟩ := r
  have lp : MemLp (reveal μ B f) 2 (Measure.pi μ) := .of_bound mr.aestronglyMeasurable C (Eventually.of_forall cap)
  have nonnegative := variance_nonneg (reveal μ B f) (Measure.pi μ)
  rw [variance_eq_sub lp,expectation μ B reg] at nonnegative
  change 0 ≤ (∫ x, (reveal μ B f x)^2 ∂Measure.pi μ) - (∫ x, f x ∂Measure.pi μ)^2 at nonnegative
  change (∫ x, localEnergy μ F f x ∂Measure.pi μ) ≤ m*(1-m)
  dsimp [m]
  nlinarith only [bound,nonnegative]

/--
---
conclusion: Lax641446.ScoreAmplitudeBounds.average
---
Integrating conditional variance over the exterior preserves the
uncentered second moment. The squared conditional mean has integral
at least the squared mean, giving the unconditional variance bound.
-/
theorem average (H : ((c : Coord h) → X c) → Bool) (mH : Measurable H) :
    let f := fun y => indicator (H y)
    let m := ∫ x, f x ∂Measure.pi μ
    mean (freezeLaw h) (fun u => ∫ x, localEnergy μ (frozen u) f x ∂Measure.pi μ) ≤ m*(1-m) := by
  let f := fun y => indicator (H y)
  let m := ∫ x, f x ∂Measure.pi μ
  change mean (freezeLaw h) _ ≤ m*(1-m)
  rw [← mean_const (freezeLaw h) (m*(1-m))]
  apply mean_mono
  intro u
  exact fixed_mean μ (frozen u) H mH

private theorem reveal_sub (S : Finset (Coord h)) (f g : ((c : Coord h) → X c) → ℝ)
    (hf : Regular f) (hg : Regular g) (x : (c : Coord h) → X c) :
    reveal μ S (fun y => f y-g y) x = reveal μ S f x - reveal μ S g x :=
  integral_sub ((hf.comp (splice_at S x)).integrable _) ((hg.comp (splice_at S x)).integrable _)

/--
---
conclusion: Lax641446.ScoreAmplitudeBounds.perturbation
---
Take the difference of the two observables before taking the centered
amplitude projections. Conditional Bessel bounds their total squared
norm by the conditional second moment. Integrate the background and
discard the nonnegative contributions outside the selected stage.
-/
theorem perturbation (F S : Finset (Slot h)) (f g : ((c : Coord h) → X c) → ℝ)
    (mf : Measurable f) (mg : Measurable g) (C D : ℝ) (hf : ∀ x, |f x|≤C) (hg : ∀ x, |g x|≤D) :
    (∑ i ∈ S, ∫ x, (basic μ F i f x - basic μ F i g x)^2 ∂Measure.pi μ) ≤ ∫ x, (f x-g x)^2 ∂Measure.pi μ := by
  let d := fun x => f x-g x
  let B := background F
  have rf : Regular f := ⟨mf,C,hf⟩
  have rg : Regular g := ⟨mg,D,hg⟩
  have reg : Regular d := rf.sub rg
  have delta (i : Slot h) (x) : basic μ F i f x-basic μ F i g x = basic μ F i d x := by
    dsimp only [d,basic]
    rw [reveal_sub μ _ f g rf rg,reveal_sub μ _ f g rf rg]
    ring
  let z (i : Slot h) x := (basic μ F i d x)^2
  have zr i : Regular (z i) := ((regular_reveal μ (insert (i,true) B) reg).sub (regular_reveal μ B reg)).sq
  have eq : (∫ x, localEnergy μ F d x ∂Measure.pi μ) = ∑ i, ∫ x, z i x ∂Measure.pi μ := by
    change (∫ x, ∑ i, reveal μ B (z i) x ∂Measure.pi μ) = _
    rw [integral_finsetSum _ (fun i _ => (regular_reveal μ B (zr i)).integrable _)]
    exact Finset.sum_congr rfl fun i _ => expectation μ B (zr i)
  have point (x) : localEnergy μ F d x ≤ reveal μ B (fun y => (d y)^2) x :=
    (local_bound μ F d reg x).trans (sub_le_self _ (sq_nonneg _))
  have le := integral_mono ((regular_local μ F d reg).integrable (Measure.pi μ)) ((regular_reveal μ B reg.sq).integrable (Measure.pi μ)) point
  rw [eq,expectation μ B reg.sq] at le
  simp_rw [delta]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => integral_nonneg fun x => sq_nonneg (basic μ F i d x))).trans le

/--
---
conclusion: Lax641446.ScoreAmplitudeBounds.shared_projection
---
The two spliced inputs to the replaced branch agree off the distinguished
amplitude, so that branch contributes zero to the centered projection.
Linearity of integration leaves the shared branch with its original weight.
-/
theorem shared_projection (F : Finset (Slot h)) (i : Slot h)
    (shared replaced : ((c : Coord h) → X c) → ℝ) (ms : Measurable shared) (mr : Measurable replaced)
    (C D : ℝ) (hs : ∀ x, |shared x|≤C) (hr : ∀ x, |replaced x|≤D) (ignores : Ignores i replaced) (α : ℝ) :
    basic μ F i (fun x => (1-α)*shared x+α*replaced x) = fun x => (1-α)*basic μ F i shared x := by
  funext x
  let B := background F
  let T := insert (i,true) B
  have rs : Regular shared := ⟨ms,C,hs⟩
  have rr : Regular replaced := ⟨mr,D,hr⟩
  have lin (U : Finset (Coord h)) : reveal μ U (fun y => (1-α)*shared y+α*replaced y) x =
      (1-α)*reveal μ U shared x+α*reveal μ U replaced x := by
    unfold reveal
    rw [integral_add (((rs.comp (splice_at U x)).integrable _).const_mul (1-α)) (((rr.comp (splice_at U x)).integrable _).const_mul α),
      integral_const_mul,integral_const_mul]
  have same : reveal μ T replaced x = reveal μ B replaced x := by
    apply integral_congr_ae
    filter_upwards with y
    apply ignores
    intro c hc
    simp [T,splice,hc]
  change reveal μ T _ x - reveal μ B _ x = (1-α)*(reveal μ T shared x-reveal μ B shared x)
  rw [lin,lin,same]
  ring

/--
---
conclusion: Lax641446.ScoreAmplitudeBounds.amplitude
---
Apply the conditional and unconditional variance bounds to the actual
Boolean score lookup. The tower identity expresses the amplitude signal
captured by half-freezing as the squared norm of the second projection
of the basic responses.
-/
theorem amplitude {b : ℕ} (P : Law (Predicate b)) (ss : List ℝ) (e : Slot h ≃ Fin ss.length)
    (H : Score b → Bool) (mH : Measurable H) (k : ℕ) (room : ∀ j, 2*k ≤ h j)
    (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (large : 1 ≤ k*ρ) :
    let m := ∫ Y, indicator (H Y) ∂demand P ss
    let ν := m*(1-m)
    let f := fun v => indicator (H (score ss e v))
    let μ := entry (h := h) P
    noise μ (slotNumber h) ρ h0 h1 f ≤ ν/16 →
      (mean (freezeLaw h) (fun u => ∫ x, localEnergy μ (frozen u) f x ∂Measure.pi μ) ≤ ν) ∧
      (∀ F x, localEnergy μ F f x ≤ 1/4) ∧
      (1/4:ℝ)^(k+2)*ν ≤ mean (freezeLaw h) (fun u => ∑ i : Slot h,
        ∫ x, (reveal μ (both (frozen u) i) (basic μ (frozen u) i f) x)^2 ∂Measure.pi μ) := by
  dsimp only
  intro raw
  let J := fun v : Sample b h => H (score ss e v)
  have mJ : Measurable J := mH.comp (Lax641446Proofs.PrimaryScoreCoordinates.score_m ss e)
  let slotLaw := entry (h := h) P
  let f := fun v : Sample b h => indicator (J v)
  have mF : Measurable (fun y => indicator (H y)) := (measurable_of_finite indicator).comp mH
  have cap (y) : |indicator (H y)| ≤ 1 := by cases H y <;> simp [indicator]
  have center := Lax641446.PrimaryScoreCoordinates.demand_law P ss e _ mF 1 cap
  have avg := Lax641446.ScoreAmplitudeBounds.average slotLaw J mJ
  dsimp only at avg
  rw [show (∫ v, indicator (J v) ∂Measure.pi slotLaw) = _ from center] at avg
  refine ⟨avg,fun F x => Lax641446.ScoreAmplitudeBounds.conditional slotLaw F J mJ x,?_⟩
  have gain := Lax641446.PrimaryScoreCoordinates.amplitude_signal P ss e H mH k room ρ h0 h1 large raw
  have mf : Measurable f := (measurable_of_finite indicator).comp mJ
  change _ ≤ mean (freezeLaw h) (fun u => ∑ i : Slot h,
    ∫ x, (reveal slotLaw (both (frozen u) i) (basic slotLaw (frozen u) i f) x)^2 ∂Measure.pi slotLaw)
  simp only [Lax641446.ScoreAmplitudeBounds.tower slotLaw _ _ f mf 1 (fun v => cap (score ss e v))]
  exact gain

end
end Lax641446Proofs.ScoreAmplitudeBounds
