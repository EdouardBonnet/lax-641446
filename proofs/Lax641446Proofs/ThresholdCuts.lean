import Lax641446.ThresholdCuts
import Lax641446Proofs.WeightNormalization
import Lax641446Proofs.WeightReplication
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

namespace Lax641446Proofs.ThresholdCuts

open Lax641446.FiniteCuts Lax641446.Clusters Lax641446.ThresholdCuts
open Lax641446.FiniteWeights Lax641446.WeightNormalization Lax641446.WeightReplication
open MeasureTheory Set
noncomputable section
open scoped Classical

theorem lower_nonneg {K : Core} (p : Population K) (i : Fin p.keys) : 0 ≤ p.lower i := by
  unfold Population.lower
  exact_mod_cast ((Lax641446.RationalTables.bounds p.demand (10^6) (by decide)).1 i).1

theorem lower_le {K : Core} (p : Population K) (i : Fin p.keys) : p.lower i ≤ p.original i :=
  ((Lax641446.RationalTables.bounds p.demand (10^6) (by decide)).1 i).2.1

theorem retained_mass {K : Core} (p : Population K) : 1 - 1/(10^6 : ℝ) ≤ total p.lower := by
  have h := (Lax641446.RationalTables.bounds p.demand (10^6) (by decide)).2.1
  rw [p.normalized_mass] at h
  change 1 - total p.lower ≤ 1 / (((10^6 : ℕ) : ℝ)) at h
  norm_num at h ⊢
  linarith

theorem enough_copies {K : Core} (p : Population K) (i : Fin p.keys) (hi : 0 < normalized p.lower i) :
    1 ≤ (p.multiplier : ℝ) * normalized p.lower i := by
  have hL : 0 < total p.lower := by linarith [retained_mass p]
  have hL' : total p.lower ≤ 1 := by
    rw [← p.normalized_mass]
    exact Finset.sum_le_sum fun j _ => lower_le p j
  have positive : (0:ℚ) < p.demand.lower (10^6) i := by
    change 0 < p.lower i / total p.lower at hi
    have base : 0 < p.lower i := by simpa using (lt_div_iff₀ hL).mp hi
    exact_mod_cast (show (0:ℝ) < (p.demand.lower (10^6) i : ℝ) from base)
  let D := p.demand.denominator (10^6)
  have hd : (0:ℚ) < D := by
    exact_mod_cast Nat.mul_pos (by decide : 0 < 10^6) (Nat.succ_pos p.demand.slots)
  have hs : (0:ℚ) < p.seedScale := by exact_mod_cast p.seedScale_pos
  have bound := Lax641446.RationalTables.positive_lower p.demand (10^6) (by decide) _ p.positive_seeds i positive
  change (1 : ℚ) / p.seedScale / D ≤ _ at bound
  rw [div_div] at bound
  have unit := (div_le_iff₀ (mul_pos hs hd)).mp bound
  have unit' : (1 : ℝ) ≤ p.lower i * (p.seedScale * (D : ℝ)) := by
    change (1 : ℝ) ≤ (p.demand.lower (10^6) i : ℝ) * (p.seedScale * (D : ℝ))
    exact_mod_cast unit
  have scaled := unit'.trans (mul_le_mul_of_nonneg_left
    (show (p.seedScale : ℝ) * D ≤ p.multiplier by exact_mod_cast p.enough_precision) (lower_nonneg p i))
  rw [mul_comm] at scaled
  apply scaled.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (le_div_iff₀ hL).mpr (by simpa using mul_le_mul_of_nonneg_left hL' (lower_nonneg p i))

theorem event_weight {K : Core} (p : Population K) (E : Finset (Fin p.keys)) :
    (∑ i ∈ E, countingWeights p.multiplier (normalized p.lower) i) =
      ((Finset.univ.filter (fun u => p.key u ∈ E)).card : ℝ) / K.graph.n := by
  have fibers (s : Finset (Fin p.keys)) :
      ∑ i ∈ s, copies p.multiplier (normalized p.lower i) =
        (Finset.univ.filter (fun u => p.key u ∈ s)).card := by
    have counts (i) : (Finset.univ.filter (fun u => p.key u = i)).card =
        copies p.multiplier (normalized p.lower i) := p.fiber_size i
    simp_rw [← counts]
    exact Finset.sum_card_fiberwise_eq_card_filter _ _ _
  have size : population p.multiplier (normalized p.lower) = K.graph.n := by
    simpa [population] using fibers Finset.univ
  simp only [countingWeights,← Finset.sum_div,size,← Nat.cast_sum,fibers]

private theorem tail_count {K : Core} (p : Population K) (y : Fin p.keys → ℝ)
    (P : ℝ → Prop) (h : 1/10000 ≤ ∑ i ∈ tail y P, p.original i) :
    K.graph.n ≤ 40000 * (tail (fun u => y (p.key u)) P).card := by
  let E := tail y P
  have tails : (∑ i ∈ E, countingWeights p.multiplier (normalized p.lower) i) =
      ((tail (fun u => y (p.key u)) P).card : ℝ) / K.graph.n := by
    simpa [E,tail] using event_weight p E
  have hL : 0 < total p.lower := by linarith [retained_mass p]
  have nonneg := Lax641446Proofs.WeightNormalization.normalized_nonneg (lower_nonneg p) hL
  have each (i : Fin p.keys) :
      normalized p.lower i / 2 ≤ countingWeights p.multiplier (normalized p.lower) i := by
    by_cases hi : 0 < normalized p.lower i
    · exact (counting_bounds _ p.multiplier_pos nonneg (normalized_total hL)
        (by simpa using p.enough_keys) (enough_copies p) i hi).1
    · rw [le_antisymm (le_of_not_gt hi) (nonneg i),zero_div]
      exact Lax641446Proofs.WeightReplication.counting_nonneg _ _ _
  have sum := Finset.sum_le_sum (s := E) (fun i _ => each i)
  rw [← Finset.sum_div,tails] at sum
  have retained := normalized_event_lower (lower_nonneg p) (lower_le p) p.normalized_mass
    (by norm_num : (1:ℝ)/10^6 ≤ 1/2) (retained_mass p) E
  have mass : (1:ℝ)/40000 ≤ ((tail (fun u => y (p.key u)) P).card : ℝ) / K.graph.n := by
    change 1/10000 ≤ ∑ i ∈ E, p.original i at h
    linarith only [sum,retained,h]
  have npos : (0:ℝ) < K.graph.n := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) K.graph.two_le
  have final := (le_div_iff₀ npos).mp mass
  exact_mod_cast (show (K.graph.n : ℝ) ≤ 40000 * (tail (fun u => y (p.key u)) P).card by linarith)

private def clip (x : ℝ) : ℝ := min 1 (max (4*x+1/2) 0)

private theorem clip_bounds (x : ℝ) : 0 ≤ clip x ∧ clip x ≤ 1 :=
  ⟨le_min (by norm_num) (le_max_right _ _),min_le_left _ _⟩

private theorem clip_distance (x y : ℝ) : |clip x-clip y| ≤ 4*|x-y| := by
  have h := abs_min_sub_min_le_max (1:ℝ) (max (4*x+1/2) 0) 1 (max (4*y+1/2) 0)
  have contraction := abs_max_sub_max_le_abs (4*x+1/2) (4*y+1/2) 0
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg (max (4*x+1/2) 0-max (4*y+1/2) 0))] at h
  apply (h.trans contraction).trans_eq
  rw [show 4*x+1/2-(4*y+1/2) = 4*(x-y) by ring,abs_mul]
  norm_num

private def side {n : ℕ} (z : Fin n → ℝ) (t : ℝ) := tail z (fun a => t ≤ a)

private theorem crossing_sum (G : Graph) (z : Fin G.n → ℝ) (t : ℝ) :
    (G.cutCapacity (side z t) : ℝ) =
      ∑ u, ∑ v, (Ioc (z v) (z u)).indicator (fun _ => (G.capacity u v : ℝ)) t := by
  classical
  let S := side z t
  have compl : Finset.univ \ S = Finset.univ.filter (fun v => z v < t) := by
    ext v
    simp [S, side,tail,not_le]
  change ((∑ u ∈ S, ∑ v ∈ Finset.univ \ S, G.capacity u v : ℚ) : ℝ) = _
  rw [compl]
  simp only [Rat.cast_sum,S,side,tail,Finset.sum_filter,Set.indicator,
    Set.mem_Ioc, ite_and]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : t ≤ z u <;> simp [h]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : z v < t <;> simp [hv]

private theorem mean_cut (G : Graph) (z : Fin G.n → ℝ) (range : ∀ u, 0 ≤ z u ∧ z u ≤ 1) :
    IntegrableOn (fun t => (G.cutCapacity (side z t) : ℝ)) (Ioc 0 1) volume ∧
    ∫ t in Ioc (0:ℝ) 1, (G.cutCapacity (side z t) : ℝ) =
      matrixTotal (fun u v => (G.capacity u v : ℝ)*|z u-z v|) := by
  let f (u v : Fin G.n) := (Ioc (z v) (z u)).indicator (fun _ => (G.capacity u v : ℝ))
  have each (u v) : IntegrableOn (f u v) (Ioc 0 1) volume :=
    (integrableOn_const (μ := volume) (s := Ioc (0:ℝ) 1) (C := (G.capacity u v : ℝ))
      (by simp [Real.volume_Ioc])).indicator measurableSet_Ioc
  have row (u) : IntegrableOn (fun t => ∑ v, f u v t) (Ioc 0 1) volume :=
    integrable_finsetSum _ fun v _ => each u v
  have w (t : ℝ) : (G.cutCapacity (side z t) : ℝ) = ∑ u, ∑ v, f u v t := crossing_sum G z t
  simp_rw [w]
  refine ⟨integrable_finsetSum _ (fun u _ => row u),?_⟩
  rw [integral_finsetSum _ (fun u _ => row u)]
  have area (u v) : (∫ t in Ioc (0:ℝ) 1, f u v t) = (G.capacity u v : ℝ)*max (z u-z v) 0 := by
    unfold f
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (Ioc_subset_Ioc (range v).1 (range u).2),
      setIntegral_const,Real.volume_real_Ioc,smul_eq_mul,mul_comm]
  simp_rw [integral_finsetSum _ (fun v _ => each _ v),area]
  let term (u v : Fin G.n) := (G.capacity u v : ℝ)*max (z u-z v) 0
  have pair (u v) : term u v + term v u = (G.capacity u v : ℝ)*|z u-z v| := by
    unfold term
    rw [G.symmetric v u,← mul_add,← neg_sub (z u) (z v),max_zero_add_max_neg_zero_eq_abs_self]
  have swap : (∑ u, ∑ v, term v u) = ∑ u, ∑ v, term u v := Finset.sum_comm
  change (∑ u, ∑ v, term u v) = _
  unfold matrixTotal
  simp_rw [← pair,Finset.sum_add_distrib]
  rw [swap]
  ring

/--
---
conclusion: Lax641446.ThresholdCuts.balanced_cut
---
Scale the interval of thresholds to $(0,1]$ and clip each score to it. Integrating a crossing indicator gives the distance between its clipped endpoints. The expected raw contribution is at most 20 and the extra capacity contributes at most $3/2$. Both tails stay intact for every threshold.
-/
theorem balanced_cut (K : Core) (p : Profile K) :
    ∃ S, rounded K S = S ∧ Balanced S ∧ K.graph.cutCapacity S ≤ 22 := by
  let z (u : Fin K.graph.n) := clip (p.score u)
  have range (u) := clip_bounds (p.score u)
  obtain ⟨integrable,mean⟩ := mean_cut K.graph z range
  let extra (u v : Fin K.graph.n) := (K.graph.capacity u v : ℝ)-p.raw u v
  have each (u v) : (K.graph.capacity u v : ℝ)*|z u-z v| ≤
      4*(p.raw u v*|p.score u-p.score v|)+extra u v := by
    have hd : |z u-z v| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [(range u).2,(range v).1],
      by linarith [(range v).2,(range u).1]⟩
    have raw := mul_le_mul_of_nonneg_left (clip_distance (p.score u) (p.score v)) (p.raw_nonnegative u v)
    have ex := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr (p.upper_capacity u v))
    change (K.graph.capacity u v : ℝ)*|clip (p.score u)-clip (p.score v)| ≤ _
    dsimp [z,extra] at ex ⊢
    nlinarith only [raw,ex]
  have sum := Finset.sum_le_sum (s := Finset.univ) fun u _ => Finset.sum_le_sum (s := Finset.univ) fun v _ => each u v
  have bound : matrixTotal (fun u v => (K.graph.capacity u v : ℝ)*|z u-z v|) ≤ 43/2 := by
    simp only [Finset.sum_add_distrib,← Finset.mul_sum] at sum
    have raw := p.truth_cost
    have add := p.extra_capacity
    unfold matrixTotal at raw add ⊢
    dsimp only [extra,Profile.score] at sum
    linarith only [sum,raw,add]
  obtain ⟨t,ht,cost⟩ : ∃ t ∈ Ioc (0:ℝ) 1, (K.graph.cutCapacity (side z t) : ℝ) ≤ 22 := by
    by_contra! all
    have lower := setIntegral_mono_on (f := fun _ : ℝ => (22:ℝ))
      (integrableOn_const (μ := volume) (s := Ioc (0:ℝ) 1) (by simp [Real.volume_Ioc])) integrable measurableSet_Ioc
      (fun t ht => (all t ht).le)
    rw [setIntegral_const,Real.volume_real_Ioc_of_le (by norm_num),mean] at lower
    norm_num at lower
    linarith
  let S := side z t
  refine ⟨S,?_,?_,by exact_mod_cast cost⟩
  · apply Finset.ext
    intro u
    have member (v : Fin K.graph.n) : v ∈ S ↔ t ≤ z v :=
      Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
    rw [rounded,Finset.mem_filter,and_iff_right (Finset.mem_univ _),member,member]
    change t ≤ clip (p.keyScore (p.population.key (K.rep u))) ↔ t ≤ clip (p.keyScore (p.population.key u))
    rw [p.population.on_clusters]
  · have high : tail p.score (fun x => 1/8 ≤ x) ⊆ S := by
      intro u hu
      have h : 1/8 ≤ p.score u := (Finset.mem_filter.mp hu).2
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,le_min ht.2 ((by linarith [ht.2] : t ≤ 4*p.score u+1/2).trans (le_max_left _ _))⟩
    have low : tail p.score (fun x => x ≤ -(1/8)) ⊆ Finset.univ \ S := by
      intro u hu
      have h : p.score u ≤ -(1/8) := (Finset.mem_filter.mp hu).2
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      have zero : z u = 0 := by
        dsimp [z,clip]
        rw [max_eq_right (by linarith)]
        norm_num
      intro member
      exact ht.1.not_ge (zero ▸ (Finset.mem_filter.mp member).2)
    have lo := (tail_count p.population p.keyScore _ p.low).trans (Nat.mul_le_mul_left 40000 (Finset.card_le_card low))
    refine ⟨(tail_count p.population p.keyScore _ p.high).trans (Nat.mul_le_mul_left _ (Finset.card_le_card high)),?_⟩
    simpa [Finset.card_sdiff_of_subset (Finset.subset_univ S)] using lo

end
end Lax641446Proofs.ThresholdCuts
