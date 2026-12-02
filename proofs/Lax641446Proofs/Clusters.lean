import Lax641446.Clusters

namespace Lax641446Proofs.Clusters

open Lax641446.FiniteCuts Lax641446.Clusters

private theorem rectangle (G : Graph) (S : Finset (Fin G.n)) :
    G.cutCapacity S = ∑ u, ∑ v, if u ∈ S ∧ v ∉ S then G.capacity u v else 0 := by
  classical
  have hS : Finset.univ.filter (fun u : Fin G.n => u ∈ S) = S := by ext; simp
  have hB : Finset.univ.filter (fun v : Fin G.n => v ∉ S) = Finset.univ \ S := by ext; simp
  unfold Graph.cutCapacity
  rw [← hB]
  conv_lhs => arg 2; intro u; rw [Finset.sum_filter]
  conv_lhs => rw [← hS, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : u ∈ S <;> simp only [hu, true_and, false_and, if_true, if_false, Finset.sum_const_zero, hS]


private theorem core_cut (K : Core) (S : Finset (Fin K.graph.n)) :
    K.graph.cutCapacity S = K.graph.cutCapacity (rounded K S) := by
  rw [rectangle, rectangle]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases zero : K.graph.capacity u v = 0
  · simp [zero]
  · obtain ⟨hu,hv⟩ := K.supported u v zero
    simp [rounded, hu, hv]

private theorem arcs_to (K : Core) (u : Fin K.graph.n) (B : Finset (Fin K.graph.n))
    (hu : u ∉ B) :
    ∑ v ∈ B, arc K u v = if K.rep u ∈ B then 1 else 0 := by
  classical
  calc
    _ = ∑ v ∈ B, if v = K.rep u then (1 : ℚ) else 0 := by
      apply Finset.sum_congr rfl
      intro v hv
      have h : u ≠ v := fun e => hu (e ▸ hv)
      simp [arc,h,eq_comm]
    _ = _ := by simp

private theorem arcs_across (K : Core) (A B : Finset (Fin K.graph.n)) (h : Disjoint A B) :
    ∑ u ∈ A, ∑ v ∈ B, arc K u v = ((A.filter fun u => K.rep u ∈ B).card : ℚ) := by
  classical
  calc
    _ = ∑ u ∈ A, if K.rep u ∈ B then (1 : ℚ) else 0 := by
      exact Finset.sum_congr rfl fun u hu => arcs_to K u B (Finset.disjoint_left.mp h hu)
    _ = _ := by simp [Finset.sum_boole]

/--
---
conclusion: Lax641446.Clusters.cut_formula
---
An intercluster edge sees only the representatives. Each mismatched vertex contributes exactly its own star edge.
-/
theorem cut_formula (K : Core) (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (S : Finset (Fin K.graph.n)) :
    (attach K a b ha hb).cutCapacity S =
      a * K.graph.cutCapacity (rounded K S) + b * moved K S := by
  classical
  let B := Finset.univ \ S
  have hd : Disjoint S B := Finset.disjoint_sdiff
  have h₁ : (S.filter fun v => K.rep v ∈ B) = S \ rounded K S := by ext; simp [B,rounded]
  have h₂ : (B.filter fun v => K.rep v ∈ S) = rounded K S \ S := by ext; simp [B,rounded,and_comm]
  have back : (∑ u ∈ S, ∑ v ∈ B, arc K v u) =
      ∑ v ∈ B, ∑ u ∈ S, arc K v u := Finset.sum_comm
  change (∑ u ∈ S, ∑ v ∈ B, (a * K.graph.capacity u v + b * (arc K u v + arc K v u))) = _
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [back, arcs_across K S B hd, arcs_across K B S hd.symm, h₁, h₂, ← core_cut]
  simp [moved,Graph.cutCapacity,B]

/--
---
conclusion: Lax641446.Clusters.total_bound
---
A vertex sends at most one star edge to its representative. Summing both orientations counts each such edge twice.
-/
theorem total_bound (K : Core) (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    totalWeight (attach K a b ha hb) ≤ a * totalWeight K.graph + b * K.graph.n := by
  classical
  have row (u : Fin K.graph.n) : ∑ v, arc K u v ≤ 1 := by
    calc
      _ ≤ ∑ v : Fin K.graph.n, if v = K.rep u then (1 : ℚ) else 0 := by
        apply Finset.sum_le_sum
        intro v _
        by_cases h : K.rep u = v <;> simp [arc,h] <;> split <;> norm_num
      _ = 1 := by simp
  have allArcs : (∑ u, ∑ v, arc K u v) ≤ (K.graph.n : ℚ) := by
    simpa using Finset.sum_le_sum (fun u (_ : u ∈ Finset.univ) => row u)
  have back : (∑ u, ∑ v, arc K v u) = ∑ v, ∑ u, arc K v u := Finset.sum_comm
  unfold totalWeight
  change (∑ u, ∑ v, (a * K.graph.capacity u v + b * (arc K u v + arc K v u))) / 2 ≤ _
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, back]
  nlinarith only [mul_le_mul_of_nonneg_left allArcs hb]

end Lax641446Proofs.Clusters
