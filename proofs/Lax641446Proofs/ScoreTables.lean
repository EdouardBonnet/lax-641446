import Lax641446.ScoreTables
import Mathlib.Tactic

namespace Lax641446Proofs.ScoreTables

open Lax641446.FiniteCuts Lax641446.Clusters Lax641446.FiniteWeights Lax641446.RationalTables
open Lax641446.ThresholdCuts Lax641446.KeyGraphs Lax641446.KeyExpansion Lax641446.ScoreTables
open Lax641446.WeightReplication Lax641446.WeightNormalization Lax641446.WeightReplacement

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
variable (T : Tables)

private def lower (i : Fin T.keys) : ℝ := T.demand.lower (10^6) i

private theorem retained_cast (i : Fin T.keys) : (T.retained i : ℝ) = normalized (lower T) i := by
  simp [Tables.retained,normalized,total,lower]

private theorem lower_pos : 0 < total (lower T) := by
  have h := (bounds T.demand (10^6) (by decide)).2.1
  rw [T.norm] at h
  change 1-total (lower T) ≤ 1/((10^6 : ℕ) : ℝ) at h
  norm_num at h
  linarith

private def demandPopulation (κ : ℕ) : Population (T.core κ) where
  keys := T.keys
  key := (T.blocks κ).key
  on_clusters := fun u => (T.blocks κ).key_center _
  demand := T.demand
  normalized_mass := T.norm
  seedScale := T.seedScale
  seedScale_pos := T.positive
  positive_seeds := T.seeds
  multiplier := T.multiplier κ
  multiplier_pos := Nat.zero_lt_succ _
  enough_keys := by
    change T.keys ≤ (4*κ+1)*T.keys + T.seedScale*T.demand.denominator (10^6) + 1
    nlinarith only [Nat.zero_le (κ*T.keys),Nat.zero_le (T.seedScale*T.demand.denominator (10^6))]
  enough_precision := by unfold Tables.multiplier; omega
  fiber_size i := by
    exact ((T.blocks κ).fiber_size i).trans (congrArg (copies (T.multiplier κ)) (retained_cast T i))

private theorem auxiliary_cast (κ : ℕ) (i : Fin T.keys) :
    (T.auxiliary κ i : ℝ) = auxiliaryWeights (countingWeights (T.multiplier κ) (normalized (lower T)))
        (normalized (lower T)) i := by
  simp only [Tables.auxiliary,auxiliaryWeights,apply_ite Rat.cast,Rat.cast_zero,Rat.cast_div,Rat.cast_natCast]
  rw [← retained_cast]
  by_cases h : T.retained i = 0
  · simp only [h,if_true]
    unfold countingWeights population
    change ((T.blocks κ).count i : ℝ) / ((∑ j, (T.blocks κ).count j : ℕ) : ℝ) = _
    simp only [Tables.blocks,retained_cast,Rat.cast_zero,if_true]
  · have r : (T.retained i : ℝ) ≠ 0 := by exact_mod_cast h
    simp [h,r]

private theorem tether_cast (κ : ℕ) (i j : Fin T.keys) :
    (T.tether κ i j : ℝ) = tethers (demandPopulation T κ) κ i j := by
  simp only [Tables.tether,Rat.cast_mul,Rat.cast_add,Rat.cast_ofNat,Rat.cast_natCast,auxiliary_cast,retained_cast]
  rfl

private theorem tether_total (κ : ℕ) (hk : 0 < κ) : matrixTotal (fun i j => (T.tether κ i j : ℝ)) ≤ 1/2 := by
  let r := normalized (lower T)
  let a := auxiliaryWeights (countingWeights (T.multiplier κ) r) r
  have rpos (i) : 0 ≤ r i := by
    change 0 ≤ normalized (lower T) i
    rw [← retained_cast]
    exact_mod_cast T.retained_nonneg i
  have rn : total r = 1 := normalized_total (lower_pos T)
  have large : 4*(κ : ℝ)*Fintype.card (Fin T.keys) ≤ T.multiplier κ := by
    simp only [Fintype.card_fin]
    exact_mod_cast (show 4*κ*T.keys ≤ T.multiplier κ by
      unfold Tables.multiplier
      rw [Nat.add_mul]; omega)
  have ar := auxiliary_counting_bound (T.multiplier κ) (Nat.zero_lt_succ _) rpos rn
    (show (0:ℝ) < κ by exact_mod_cast hk) large
  have bounds : total a * (4*κ) ≤ 1 := (le_div_iff₀ (by positivity)).mp ar
  have swap : (∑ i, ∑ j, a j*r i) = ∑ i, ∑ j, a i*r j := Finset.sum_comm
  simp only [matrixTotal,Tables.tether,Rat.cast_mul,Rat.cast_add,Rat.cast_ofNat,Rat.cast_natCast,retained_cast,auxiliary_cast]
  change (∑ i, ∑ j, 2*(κ:ℝ)*(a i*r j+a j*r i))/2 ≤ 1/2
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,swap]
  rw [show (∑ i, r i) = 1 from rn]
  simp only [mul_one]
  change 2*(κ:ℝ)*(total a+total a)/2 ≤ 1/2
  nlinarith only [bounds]

private theorem pair_sum (x : Fin (T.keys*T.keys) → ℝ) :
    ∑ i : Fin T.keys, ∑ j : Fin T.keys, x (finProdFinEquiv (i,j)) = total x := by
  unfold total
  have h := Equiv.sum_comp (finProdFinEquiv (m := T.keys) (n := T.keys)) x
  simpa only [Fintype.sum_prod_type] using h

private theorem combine_le {x : Fin (T.keys*T.keys) → ℝ} (hx : ∀ j, 0 ≤ x j) :
    matrixTotal (T.combine x) ≤ total x := by
  let w (i j : Fin T.keys) := x (finProdFinEquiv (i,j))
  have entry (i j) : T.combine x i j ≤ w i j + w j i := by
    by_cases h : i = j
    · simp [Tables.combine,h,w,hx]
    · simp [Tables.combine,h,w]
  have swap : (∑ i, ∑ j, w j i) = ∑ i, ∑ j, w i j := Finset.sum_comm
  have cap := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Finset.sum_le_sum (s := Finset.univ) fun j _ => entry i j)
  simp only [Finset.sum_add_distrib,swap] at cap
  have sumW : (∑ i, ∑ j, w i j) = total x := pair_sum T x
  rw [sumW] at cap
  unfold matrixTotal
  linarith

private theorem upper_cast (i j : Fin T.keys) : (T.upper i j : ℝ) =
    T.combine (fun z => (T.comparison.upper 1 z : ℝ)) i j := by
  by_cases eq : i = j <;> simp [Tables.upper,Tables.combine,eq]

private theorem raw_le_upper (i j : Fin T.keys) : T.raw i j ≤ (T.upper i j : ℝ) := by
  have le (z) := ((bounds T.comparison 1 (by decide)).1 z).2.2
  rw [upper_cast]
  by_cases eq : i = j
  · simp [Tables.raw,Tables.combine,eq]
  · simpa [Tables.raw,Tables.combine,eq] using add_le_add (le (finProdFinEquiv (i,j))) (le (finProdFinEquiv (j,i)))

private theorem compare_error : matrixTotal (fun i j => (T.upper i j : ℝ)-T.raw i j) ≤ 1 := by
  let d (z : Fin (T.keys*T.keys)) := (T.comparison.upper 1 z : ℝ) - T.comparison.law z
  have same (i j : Fin T.keys) : (T.upper i j : ℝ)-T.raw i j = T.combine d i j := by
    rw [upper_cast]
    by_cases h : i = j <;> simp [h,Tables.raw,Tables.combine,d]
    ring
  simp_rw [same]
  have b := (bounds T.comparison 1 (by decide)).2.2
  have sumD : total d = total (fun j => (T.comparison.upper 1 j : ℝ))-total T.comparison.law := by
    simp [total,d,Finset.sum_sub_distrib]
  exact (combine_le T (fun z => sub_nonneg.mpr (((bounds T.comparison 1 (by decide)).1 z).2.2))).trans
    (by simpa [sumD,d] using b)

private theorem total_add (a b : Fin T.keys → Fin T.keys → ℝ) :
    matrixTotal (fun i j => a i j + b i j) = matrixTotal a + matrixTotal b := by
  simp [matrixTotal,Finset.sum_add_distrib,add_div]

private theorem representative {A : Type} [Zero A] (κ : ℕ) (w : Fin T.keys → Fin T.keys → A) (i j : Fin T.keys) :
    (T.blocks κ).lift w ((T.blocks κ).center i) ((T.blocks κ).center j) = w i j := by
  simp only [Blocks.lift,Blocks.place,(T.blocks κ).key_center i,(T.blocks κ).key_center j,if_true]

/--
---
conclusion: Lax641446.ScoreTables.Tables.sound_model
---
Use the first vertex of each block as its center. The two orientations of the upper comparison
table dominate the raw cost, and the rational tether equals its real normalized-demand formula.
-/
theorem sound_model (κ : ℕ) (negative : T.No κ) : Nonempty (SoundModel (T.core κ) κ) := by
  refine ⟨{ population := demandPopulation T κ, center := (T.blocks κ).center, key_center := (T.blocks κ).key_center,
            cluster := fun _ => rfl, raw := T.raw, raw_nonneg := ?_, capacities := ?_, score_gap := negative }⟩
  · intro i j
    unfold Tables.raw Tables.combine
    split <;> first | exact le_rfl | exact add_nonneg (Tables.law_nonneg _ _) (Tables.law_nonneg _ _)
  · intro i j
    change T.raw i j + tethers (demandPopulation T κ) (κ:ℝ) i j ≤ (((T.blocks κ).lift (fun u v => T.upper u v + T.tether κ u v) ((T.blocks κ).center i) ((T.blocks κ).center j) : ℚ) : ℝ)
    rw [representative,← tether_cast,Rat.cast_add]
    exact add_le_add (raw_le_upper T i j) (le_refl _)

private theorem extra (κ : ℕ) (hk : 0 < κ) :
    matrixTotal (fun i j => ((T.upper i j + T.tether κ i j : ℚ) : ℝ)-T.raw i j) ≤ 3/2 := by
  have eq (i j) : ((T.upper i j + T.tether κ i j : ℚ) : ℝ)-T.raw i j =
      ((T.upper i j : ℝ)-T.raw i j)+(T.tether κ i j : ℝ) := by push_cast; ring
  simp_rw [eq]
  rw [total_add]
  linarith [compare_error T,tether_total T κ hk]

/--
---
conclusion: Lax641446.ScoreTables.Tables.profile
---
The same scores and demand law live on the numbered blocks. Lifting a matrix to representatives
preserves its truth cost. Upper rounding and tethers together add at most $3/2$ to total capacity.
-/
theorem profile (κ : ℕ) (hk : 0 < κ) (truth : T.Yes) : Nonempty (Profile (T.core κ)) := by
  obtain ⟨y,high,low,cost⟩ := truth
  let B := T.blocks κ
  refine ⟨{ population := demandPopulation T κ
            keyScore := y
            high := high
            low := low
            raw := B.lift T.raw
            raw_nonnegative := ?_
            upper_capacity := ?_
            truth_cost := ?_
            extra_capacity := ?_ }⟩
  · intro u v
    have nn (i j) : 0 ≤ T.raw i j := by unfold Tables.raw Tables.combine; split <;> first | exact le_rfl | exact add_nonneg (Tables.law_nonneg _ _) (Tables.law_nonneg _ _)
    by_cases x : B.center (B.key u) = u <;> by_cases z : B.center (B.key v) = v <;> simp [Blocks.lift,Blocks.place,x,z,nn]
  · intro u v
    change B.lift T.raw u v ≤ ((B.lift (fun i j => T.upper i j+T.tether κ i j) u v : ℚ) : ℝ)
    by_cases x : B.center (B.key u) = u <;> by_cases z : B.center (B.key v) = v <;> simp [Blocks.lift,Blocks.place,x,z]
    have tether_nn (i j : Fin T.keys) : 0 ≤ T.tether κ i j := by
      have a (t : Fin T.keys) : 0 ≤ T.auxiliary κ t := by unfold Tables.auxiliary; split <;> positivity
      exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (a _) (T.retained_nonneg _)) (mul_nonneg (a _) (T.retained_nonneg _)))
    linarith [raw_le_upper T (B.key u) (B.key v),show (0:ℝ) ≤ T.tether κ (B.key u) (B.key v) by exact_mod_cast tether_nn _ _]
  · have id (u v : Fin B.order) : B.lift T.raw u v * |y (B.key u)-y (B.key v)| =
        B.lift (fun i j => T.raw i j*|y i-y j|) u v := by
      by_cases x : B.center (B.key u) = u <;> by_cases z : B.center (B.key v) = v <;> simp [Blocks.lift,Blocks.place,x,z]
    change (∑ u, ∑ v, B.lift T.raw u v * |y (B.key u)-y (B.key v)|)/2 ≤ 5
    simp_rw [id]
    rw [Blocks.sum_lift]
    exact cost
  · have id (u v : Fin B.order) : ((B.lift (fun i j => T.upper i j+T.tether κ i j) u v : ℚ) : ℝ)-B.lift T.raw u v =
        B.lift (fun i j => ((T.upper i j+T.tether κ i j : ℚ) : ℝ)-T.raw i j) u v := by
      by_cases x : B.center (B.key u) = u <;> by_cases z : B.center (B.key v) = v <;> simp [Blocks.lift,Blocks.place,x,z]
    change (∑ u, ∑ v, (((B.lift (fun i j => T.upper i j+T.tether κ i j) u v : ℚ) : ℝ)-B.lift T.raw u v))/2 ≤ _
    simp_rw [id]
    rw [Blocks.sum_lift]
    exact extra T κ hk

/--
---
conclusion: Lax641446.ScoreTables.Tables.weight_bound
---
The symmetric off-diagonal raw matrix has total capacity at most the mass of the ordered comparison
experiment. The same $3/2$ bound accounts for upper rounding and all tethers.
-/
theorem weight_bound (κ : ℕ) (hk : 0 < κ) : (totalWeight (T.core κ).graph : ℝ) ≤ total T.comparison.law+3/2 := by
  change (((∑ u, ∑ v, (T.blocks κ).lift (fun i j => T.upper i j+T.tether κ i j) u v)/2 : ℚ) : ℝ) ≤ _
  rw [Blocks.sum_lift]
  change (((∑ i : Fin T.keys, ∑ j : Fin T.keys, (T.upper i j+T.tether κ i j))/2 : ℚ) : ℝ) ≤ _
  let U := matrixTotal (fun i j => ((T.upper i j+T.tether κ i j : ℚ) : ℝ))
  have diff : U - matrixTotal T.raw ≤ 3/2 := by
    simpa only [U,matrixTotal,Finset.sum_sub_distrib,sub_div] using extra T κ hk
  have small : matrixTotal T.raw ≤ total T.comparison.law := combine_le T (Tables.law_nonneg T.comparison)
  have cost : U ≤ total T.comparison.law+3/2 := by linarith only [diff,small]
  simpa only [U,matrixTotal,Rat.cast_div,Rat.cast_sum,Rat.cast_ofNat] using! cost

end
end Lax641446Proofs.ScoreTables
