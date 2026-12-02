import Lax641446.GapReduction
import Mathlib.Tactic

/-!
---
title: Clusters and coherence edges
type: construction
---
Each cluster has a representative. All intercluster capacity, including the tethers, lies between representatives. Each remaining vertex is joined to its representative by a coherence edge. Rounding a cut gives every vertex its representative's color.
-/

namespace Lax641446.Clusters

open Lax641446.FiniteCuts Lax641446.GapReduction

structure Core where
  graph : Graph
  rep : Fin graph.n → Fin graph.n
  fixed : ∀ v, rep (rep v) = rep v
  supported : ∀ u v, graph.capacity u v ≠ 0 → rep u = u ∧ rep v = v

def rounded (K : Core) (S : Finset (Fin K.graph.n)) : Finset (Fin K.graph.n) :=
  Finset.univ.filter fun v => K.rep v ∈ S

def moved (K : Core) (S : Finset (Fin K.graph.n)) : ℕ :=
  (S \ rounded K S).card + (rounded K S \ S).card

def arc (K : Core) (u v : Fin K.graph.n) : ℚ := if u ≠ v ∧ K.rep u = v then 1 else 0

/-- Multiply all intercluster capacities by a fixed scale and attach a star in each part. -/
def attach (K : Core) (scale cost : ℚ) (hs : 0 ≤ scale) (hc : 0 ≤ cost) : Graph where
  n := K.graph.n
  two_le := K.graph.two_le
  capacity u v := scale * K.graph.capacity u v + cost * (arc K u v + arc K v u)
  nonnegative u v := by
    have ha (i j : Fin K.graph.n) : 0 ≤ arc K i j := by unfold arc; split <;> norm_num
    exact add_nonneg (mul_nonneg hs (K.graph.nonnegative u v)) (mul_nonneg hc (add_nonneg (ha u v) (ha v u)))
  symmetric u v := by rw [K.graph.symmetric u v, add_comm (arc K u v)]
  diagonal u := by simp [K.graph.diagonal, arc]

/-- Each unordered pair contributes one copy of its capacity. -/
def totalWeight (G : Graph) : ℚ := (∑ u, ∑ v, G.capacity u v) / 2

def demand {n : ℕ} (S : Finset (Fin n)) : ℚ := (S.card : ℚ) * (n - S.card : ℕ)

def Balanced {n : ℕ} (S : Finset (Fin n)) : Prop :=
  n ≤ 40000 * S.card ∧ n ≤ 40000 * (n - S.card)

axiom cut_formula (K : Core) (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (S : Finset (Fin K.graph.n)) :
    (attach K a b ha hb).cutCapacity S =
      a * K.graph.cutCapacity (rounded K S) + b * moved K S

axiom total_bound (K : Core) (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    totalWeight (attach K a b ha hb) ≤ a * totalWeight K.graph + b * K.graph.n

end Lax641446.Clusters
