import Lax641446.ScoreCapture
import Lax641446Proofs.ScoreFreezing
import Lax641446Proofs.ScoreNoiseSpectrum

namespace Lax641446Proofs.ScoreCapture
open MeasureTheory Lax641446.ScoreFreezing Lax641446.ScoreMarginals Lax641446.ScoreNoiseSpectrum
open Lax641446.ScoreCapture Lax641446.EntropyRounding Lax641446Proofs.PrefixLaws
open scoped Classical
noncomputable section
variable {M : ℕ} {h : Fin M → ℕ}
variable {X : Coord h → Type} [∀ i, MeasurableSpace (X i)] (μ : (i : Coord h) → Measure (X i))
variable [∀ i, IsProbabilityMeasure (μ i)]

private theorem local_energy (F : Finset (Slot h)) (i : Slot h) (f : ((i : Coord h) → X i) → ℝ)
    (mf : Measurable f) (C : ℝ) (cap : ∀ x, |f x| ≤ C) :
    (∫ x, (reveal μ (both F i) f x - reveal μ (present F i) f x)^2 ∂Measure.pi μ) =
      ∑ s : Finset (Coord h), (if hit F i s then 1 else 0)*mass μ f s := by
  have inc : present F i ⊆ both F i := Finset.subset_insert _ _
  have form (S : Finset (Coord h)) : S.powerset = Finset.univ.filter (· ⊆ S) := by ext; simp
  rw [Lax641446.ScoreMarginals.increment μ _ _ inc f mf C cap,
    Lax641446.ScoreMarginals.energy μ _ f mf C cap,Lax641446.ScoreMarginals.energy μ _ f mf C cap,
    form,form,Finset.sum_filter,Finset.sum_filter,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases small : s ⊆ present F i
  · simp [hit,small,small.trans inc,mass]
  · by_cases big : s ⊆ both F i <;> simp [hit,small,big,mass]

/--
---
conclusion: Lax641446.ScoreCapture.projection
---
For each fixed exterior, the difference of two nested projection
energies picks out the supported components that need the distinguished
amplitude. Summing over slots and averaging gives the stated identity.
-/
theorem projection (f : ((i : Coord h) → X i) → ℝ)
    (mf : Measurable f) (C : ℝ) (cap : ∀ x, |f x| ≤ C) :
    captured μ f = ∑ s, (mean (freezeLaw h) (fun u => ∑ i : Slot h,
      if hit (frozen u) i s then 1 else 0))*mass μ f s := by
  simp only [captured,local_energy μ _ _ f mf C cap,mean,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  simp only [mul_assoc]

private def fiber (V : Finset (Slot h)) (j : Fin M) : Finset (Fin (2*h j)) :=
  Finset.univ.filter fun l => Sigma.mk j l ∈ V

private theorem fiber_card (V : Finset (Slot h)) : ∑ j, (fiber V j).card = V.card := by
  rw [← Finset.card_sigma]
  congr 1
  ext a
  simp [fiber]

private theorem distinguish (k : ℕ) (room : ∀ j, 2*k ≤ h j) (s : Finset (Coord h)) (hs : active k s) :
    (1/4:ℝ)^k ≤ mean (freezeLaw h) (fun u => ∑ i : Slot h, if hit (frozen u) i s then 1 else 0) := by
  obtain ⟨⟨i,hi⟩,size⟩ := hs
  let V := s.image Prod.fst
  have mem : i ∈ V := Finset.mem_image_of_mem Prod.fst hi
  let on := fiber (V.erase i)
  let off := fiber ({i} : Finset (Slot h))
  have separate j : Disjoint (on j) (off j) := by
    apply Finset.disjoint_left.mpr
    intro l hl hr
    have neq : Sigma.mk j l ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hl).2).1
    exact neq (Finset.mem_singleton.mp (Finset.mem_filter.mp hr).2)
  have total : (∑ j, ((on j).card+(off j).card)) = V.card := by
    rw [Finset.sum_add_distrib,fiber_card,fiber_card,Finset.card_singleton,Finset.card_erase_add_one mem]
  have small j : 2*((on j).card+(off j).card) ≤ h j := by
    have le := Finset.single_le_sum (f := fun j => (on j).card+(off j).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    rw [total] at le
    exact (Nat.mul_le_mul_left 2 (le.trans size)).trans (room j)
  have pre := Lax641446.ScoreFreezing.capture h on off separate small
  rw [total] at pre
  refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) size).trans (pre.trans ?_)
  apply mean_mono
  intro u
  by_cases ok : ∀ j, fits (on j) (off j) (u j).val
  · rw [if_pos ok]
    have live : i ∉ frozen u := by
      intro base
      have forb : i.2 ∈ off i.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp⟩
      exact Finset.disjoint_left.mp (ok i.1).2 forb (Finset.mem_filter.mp base).2
    have kept {a : Slot h} (inV : a ∈ V) (neq : a ≠ i) : a ∈ frozen u := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,(ok a.1).1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨neq,inV⟩⟩)⟩
    have hit_i : hit (frozen u) i s := by
      constructor
      · intro c hc
        obtain ⟨a,b⟩ := c
        by_cases eqi : a = i
        · subst a
          cases b <;> simp [both,present]
        · have keep := kept (Finset.mem_image_of_mem Prod.fst hc) eqi
          simp [both,present,keep]
      · intro inc
        have miss : (i,true) ∉ present (frozen u) i := by simp [present,live]
        exact miss (inc hi)
    calc
      (1:ℝ) = (if hit (frozen u) i s then 1 else 0) := (if_pos hit_i).symm
      _ ≤ _ := Finset.single_le_sum (f := fun l : Slot h => if hit (frozen u) l s then (1:ℝ) else 0)
        (fun _ _ => by positivity) (Finset.mem_univ i)
  · rw [if_neg ok]
    positivity

/--
---
conclusion: Lax641446.ScoreCapture.signal
---
Choose an active amplitude in each low-degree component. Freezing the
other active slots and leaving its slot unfrozen makes that component
appear in the corresponding increment. Its energy is nonnegative, so
one distinguished contribution per component gives the lower bound.
-/
theorem signal (k : ℕ) (room : ∀ j, 2*k ≤ h j)
    (f : ((i : Coord h) → X i) → ℝ) (mf : Measurable f) (C : ℝ) (cap : ∀ x, |f x| ≤ C) :
    (1/4:ℝ)^k*(∑ s : Finset (Coord h) with active k s, mass μ f s) ≤ captured μ f := by
  rw [Lax641446.ScoreCapture.projection μ f mf C cap,Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  have nn : 0 ≤ mass μ f s := integral_nonneg fun _ => sq_nonneg _
  by_cases yes : active k s
  · rw [if_pos yes]
    exact mul_le_mul_of_nonneg_right (distinguish k room s yes) nn
  · rw [if_neg yes,mul_zero]
    exact mul_nonneg (Finset.sum_nonneg fun u _ => mul_nonneg ((freezeLaw h).nonnegative u)
      (Finset.sum_nonneg fun i _ => by positivity)) nn

/--
---
conclusion: Lax641446.ScoreCapture.from_noise
---
The projection on all presentations deletes precisely the components
with an active amplitude. The resampling spectrum bounds the high-degree
part of their energy. Capturing the remaining terms gives the stated
constant for the exterior projection.
-/
theorem from_noise (k : ℕ) (room : ∀ j, 2*k ≤ h j)
    (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (large : 1 ≤ k*ρ)
    (f : ((i : Coord h) → X i) → ℝ) (mf : Measurable f) (C : ℝ) (cap : ∀ x, |f x| ≤ C)
    (ν : ℝ) (positive : 0 ≤ ν)
    (erasure : ν/2 ≤ (∫ x, (f x)^2 ∂Measure.pi μ)-(∫ x, (reveal μ (presentations h) f x)^2 ∂Measure.pi μ))
    (resampling : noise μ (slotNumber h) ρ h0 h1 f ≤ ν/16) :
    (1/4:ℝ)^(k+2)*ν ≤ captured μ f := by
  let e := mass μ f
  have high := (Lax641446.ScoreNoiseSpectrum.tail μ (slotNumber h) ρ h0 h1 k large f mf C cap).trans resampling
  have degree (s : Finset (Coord h)) : (s.image (slotNumber h)).card = (s.image Prod.fst).card := by
    change (s.image (Fintype.equivFin (Slot h) ∘ Prod.fst)).card = _
    rw [← Finset.image_image,Finset.card_image_of_injective _ (Fintype.equivFin _).injective]
  simp_rw [degree] at high
  have full (x : (i : Coord h) → X i) : reveal μ Finset.univ f x = f x := by
    have sp (y : (i : Coord h) → X i) : splice Finset.univ x y = x := by funext i; simp [splice]
    simp [reveal,sp]
  have all := Lax641446.ScoreMarginals.energy μ Finset.univ f mf C cap
  simp only [full,Finset.powerset_univ] at all
  have noamp (s : Finset (Coord h)) : s ⊆ presentations h ↔ ¬ ∃ i, (i,true) ∈ s := by
    constructor
    · rintro inc ⟨i,hi⟩
      simpa [presentations] using inc hi
    · intro none c hc
      obtain ⟨i,b⟩ := c
      cases b
      · simp [presentations]
      · exact False.elim (none ⟨i,hc⟩)
  have forms : (presentations h).powerset = Finset.univ.filter (· ⊆ presentations h) := by ext; simp
  rw [all,Lax641446.ScoreMarginals.energy μ _ f mf C cap,forms,Finset.sum_filter,←Finset.sum_sub_distrib] at erasure
  have diff : (∑ s : Finset (Coord h), (e s - (if s ⊆ presentations h then e s else 0))) ≤
      (∑ s : Finset (Coord h) with active k s, e s) + (∑ s : Finset (Coord h) with k < (s.image Prod.fst).card, e s) := by
    rw [Finset.sum_filter,Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro s _
    have nn : 0 ≤ e s := integral_nonneg fun _ => sq_nonneg _
    by_cases yes : ∃ i, (i,true) ∈ s <;> by_cases small : (s.image Prod.fst).card ≤ k <;>
      simp [active,noamp,yes,small,lt_iff_not_ge,nn]
  have total := erasure.trans diff
  have captured_bound := Lax641446.ScoreCapture.signal μ k room f mf C cap
  apply le_trans _ captured_bound
  rw [pow_add]
  have lower : ν/16 ≤ ∑ s : Finset (Coord h) with active k s, e s := by linarith only [total,high,positive]
  nlinarith only [mul_le_mul_of_nonneg_left lower (by positivity : (0:ℝ) ≤ (1/4:ℝ)^k)]

end
end Lax641446Proofs.ScoreCapture
