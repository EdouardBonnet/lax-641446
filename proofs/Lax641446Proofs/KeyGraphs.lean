import Lax641446.KeyGraphs
import Lax641446Proofs.ThresholdCuts

namespace Lax641446Proofs.KeyGraphs

open Lax641446.FiniteCuts Lax641446.Clusters Lax641446.ThresholdCuts Lax641446.KeyGraphs
open Lax641446.FiniteWeights Lax641446.WeightNormalization Lax641446.WeightReplacement Lax641446.WeightReplication
open scoped Classical
noncomputable section

private theorem forward_nonneg (a b : Bool) : 0 ≤ forward a b := by
  cases a <;> cases b <;> norm_num [forward]

private theorem tether_cost {K : Core} (p : Population K) (κ : ℝ) (h : Fin p.keys → Bool) :
    keyCut (tethers p κ) h = 2 * κ * disagreement
      (auxiliaryWeights (countingWeights p.multiplier (normalized p.lower)) (normalized p.lower))
      (normalized p.lower) h := by
  let r := normalized p.lower
  let a := auxiliaryWeights (countingWeights p.multiplier r) r
  let term (i j : Fin p.keys) := a i * r j * forward (h j) (h i)
  have swap : (∑ i, ∑ j, term j i) = ∑ i, ∑ j, term i j := Finset.sum_comm
  have both (b c : Bool) : forward b c + forward c b = disagree b c := by
    cases b <;> cases c <;> norm_num [forward,disagree]
  unfold keyCut
  change (∑ i, ∑ j, (2 * κ * (a i * r j + a j * r i)) * forward (h i) (h j)) = _
  simp only [mul_assoc, ← Finset.mul_sum]
  congr 1
  congr 1
  simp only [add_mul,Finset.sum_add_distrib]
  change (∑ i, ∑ j, a i * r j * forward (h i) (h j)) + (∑ i, ∑ j, term j i) = _
  rw [swap,← Finset.sum_add_distrib]
  unfold disagreement
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change a i * r j * forward (h i) (h j) + a i * r j * forward (h j) (h i) =
    a i * (r j * disagree (h i) (h j))
  rw [← mul_add,both,mul_assoc]

private theorem subset_sum {a b : ℕ} (e : Fin a ↪ Fin b) (f : Fin b → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ i, f (e i)) ≤ ∑ x, f x := by
  rw [← Finset.sum_map Finset.univ e f]
  exact Finset.sum_le_univ_sum_of_nonneg hf

private theorem graph_cut (G : Graph) (S : Finset (Fin G.n)) :
    keyCut (fun u v => (G.capacity u v : ℝ)) (fun u => decide (u ∈ S)) =
      (G.cutCapacity S : ℝ) := by
  let B := Finset.univ \ S
  have side : Finset.univ.filter (fun u : Fin G.n => u ∈ S) = S := by ext; simp
  have other : Finset.univ.filter (fun v : Fin G.n => v ∉ S) = B := by ext; simp [B]
  change (∑ u, ∑ v, (G.capacity u v : ℝ) * forward (decide (u ∈ S)) (decide (v ∈ S))) =
    ((∑ u ∈ S, ∑ v ∈ B, G.capacity u v : ℚ) : ℝ)
  simp only [Rat.cast_sum]
  conv_rhs => rw [← side,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : u ∈ S
  · simp only [hu,if_true]
    rw [← other,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : v ∈ S <;> simp [forward,hv]
  · simp [hu,forward]

/--
---
conclusion: Lax641446.KeyGraphs.sound_cut
---
Color each key by its representative. Count its copies for the mass identity. Sum the two orientations of the tether weight to recover Boolean disagreement, then embed the representative crossings into the graph cut.
-/
theorem sound_cut {K : Core} {κ : ℝ} (p : SoundModel K κ) (hκ : 0 ≤ κ)
    (S : Finset (Fin K.graph.n)) (fixed : rounded K S = S) :
    let r := normalized p.population.lower
    let w := countingWeights p.population.multiplier r
    ∃ h : Fin p.population.keys → Bool, (S.card : ℝ) / K.graph.n = mass w h ∧
      2 * κ * disagreement (auxiliaryWeights w r) r h ≤ K.graph.cutCapacity S ∧
      keyCut p.raw h ≤ K.graph.cutCapacity S := by
  let P := p.population
  let r := normalized P.lower
  let w := countingWeights P.multiplier r
  let f (u : Fin K.graph.n) := decide (u ∈ S)
  let h (i : Fin P.keys) := f (p.center i)
  let E := Finset.univ.filter (fun i => h i = true)
  have preimage : Finset.univ.filter (fun u => P.key u ∈ E) = S := by
    apply Finset.ext
    intro u
    simp only [E,h,f,Finset.mem_filter,Finset.mem_univ,true_and,decide_eq_true_eq]
    rw [← p.cluster u]
    calc
      K.rep u ∈ S ↔ u ∈ rounded K S := by simp [rounded]
      _ ↔ u ∈ S := by rw [fixed]
  have weights := Lax641446Proofs.ThresholdCuts.event_weight P E
  rw [preimage] at weights
  refine ⟨h,weights.symm.trans ?_,?_,?_⟩
  · unfold E mass
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by cases h i <;> simp [indicator,P]
  all_goals
    let e : Fin P.keys ↪ Fin K.graph.n := ⟨p.center,Function.LeftInverse.injective p.key_center⟩
    let cost (u v : Fin K.graph.n) := (K.graph.capacity u v : ℝ) * forward (f u) (f v)
    have cost_nonneg (u v) : 0 ≤ cost u v :=
      mul_nonneg (by exact_mod_cast K.graph.nonnegative u v) (forward_nonneg _ _)
    have emb : (∑ i, ∑ j, cost (e i) (e j)) ≤ (K.graph.cutCapacity S : ℝ) := by
      calc
        _ ≤ ∑ i, ∑ v, cost (e i) v := Finset.sum_le_sum fun i _ => subset_sum e _ (cost_nonneg _)
        _ ≤ ∑ u, ∑ v, cost u v := subset_sum e _ (fun u => Finset.sum_nonneg fun v _ => cost_nonneg u v)
        _ = _ := graph_cut K.graph S
  · rw [← tether_cost P κ h]
    apply le_trans _ emb
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (p.raw_nonneg i j)).trans (p.capacities i j)) (forward_nonneg _ _)
  · have hL : 0 < total P.lower := by linarith [Lax641446Proofs.ThresholdCuts.retained_mass P]
    have hr := Lax641446Proofs.WeightNormalization.normalized_nonneg (Lax641446Proofs.ThresholdCuts.lower_nonneg P) hL
    have hw := Lax641446Proofs.WeightReplication.counting_nonneg P.multiplier r
    have ha := Lax641446Proofs.WeightReplacement.auxiliary_nonneg hw r
    have ht (i j : Fin P.keys) : 0 ≤ tethers P κ i j :=
      mul_nonneg (mul_nonneg (by norm_num) hκ)
        (add_nonneg (mul_nonneg (ha i) (hr j)) (mul_nonneg (ha j) (hr i)))
    apply le_trans _ emb
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (ht i j)).trans (p.capacities i j)) (forward_nonneg _ _)

end
end Lax641446Proofs.KeyGraphs
