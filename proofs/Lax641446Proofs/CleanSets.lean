import Lax641446.CleanSets
import Mathlib.Tactic

namespace Lax641446Proofs.CleanSets
open Lax641446.LineSupport Lax641446.ExteriorSelection
open scoped Classical BigOperators
noncomputable section
variable {V : Type} [AddCommGroup V] [Fintype V]

theorem step_nonneg (D : Law V) (s : Finset V) (x : V) : 0 ≤ stepMass D.weight s x :=
  Finset.sum_nonneg fun h _ => by split <;> first | exact D.nonnegative h | exact le_rfl

theorem step_mono (D : Law V) {s t : Finset V} (incl : s ⊆ t) (x : V) :
    stepMass D.weight s x ≤ stepMass D.weight t x := by
  apply Finset.sum_le_sum; intro h _
  by_cases yes : x+h∈s
  · simp [yes,incl yes]
  · simp only [yes,ite_false]; split <;> first | exact D.nonnegative _ | exact le_rfl

theorem density_mono {s t : Finset V} (incl : s ⊆ t) : density s ≤ density t :=
  div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card incl) (by positivity)

theorem density_double {s t : Finset V} (ds : s.card ≤ 2*t.card) : density s ≤ 2*density t := by
  have h : (s.card:ℝ) ≤ 2*t.card := by exact_mod_cast ds
  exact (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (Fintype.card V:ℝ))).trans_eq (by unfold density; ring)

/--
---
conclusion: Lax641446.CleanSets.close
---
Maximize the cardinality of an enlargement for which each added point is
paid for by at least γ in the total internal edge mass. A set of double the
original cardinality would violate the internal-edge estimate. Every outside
point of large entry probability could therefore be added one more time.
-/
theorem close (D : Law V) (δ μ γ : ℝ) (hγ : 0 < γ) (small : 2*δ+μ < γ/2) (mix : InternalEdgeBound D.weight μ)
    (s₀ : Finset V) (rare : density s₀ ≤ δ) :
    ∃ s : Finset V, s₀ ⊆ s ∧ density s ≤ 2*δ ∧ ∀ x ∉ s, stepMass D.weight s x < γ := by
  by_cases empty : s₀=∅
  · subst s₀
    have z : 0 ≤ δ := by simpa [density] using rare
    refine ⟨∅,by simp,by simp [density]; linarith,?_⟩
    intro x _; simpa [stepMass] using hγ
  let total (s : Finset V) := ∑ x ∈ s, stepMass D.weight s x
  let valid (s : Finset V) := s₀ ⊆ s ∧ s.card ≤ 2*s₀.card ∧ ((s.card:ℝ)-s₀.card)*γ ≤ total s
  let allowed := Finset.univ.filter valid
  have start : s₀∈allowed := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.Subset.rfl,by omega,
    by simpa using Finset.sum_nonneg (s:=s₀) (fun x _ => step_nonneg D s₀ x)⟩
  obtain ⟨s,mem,maximal⟩ := allowed.exists_max_image Finset.card ⟨s₀,start⟩
  obtain ⟨incl,count,paid⟩ := (Finset.mem_filter.mp mem).2
  have dens := (density_double count).trans (mul_le_mul_of_nonneg_left rare (by norm_num))
  have room : s.card < 2*s₀.card := by
    by_contra! tight
    have eq := le_antisymm count tight
    have card : (s.card:ℝ)=2*s₀.card := by exact_mod_cast eq
    have positive : 0 < (s₀.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
    have rate : density s+μ < γ/2 := by linarith only [dens,small]
    have cap := mix s ((Finset.nonempty_iff_ne_empty.mpr empty).mono incl)
    have bound := mul_lt_mul_of_pos_left rate (show 0 < (s.card:ℝ) by linarith only [card,positive])
    dsimp [total] at paid
    rw [card] at cap bound paid
    nlinarith only [cap,bound,paid]
  refine ⟨s,incl,dens,?_⟩
  intro x outside; by_contra! entry
  let t := insert x s
  have plus : t.card=s.card+1 := Finset.card_insert_of_notMem outside
  have inc : s ⊆ t := Finset.subset_insert _ _
  have growth : total s+γ ≤ total t := by
    rw [show total t = stepMass D.weight t x + ∑ y ∈ s, stepMass D.weight t y from Finset.sum_insert outside]
    exact (add_le_add (Finset.sum_le_sum (fun y _ => step_mono D inc y)) (entry.trans (step_mono D inc x))).trans_eq (add_comm ..)
  have member : t ∈ allowed := by
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,incl.trans inc,by omega,?_⟩
    rw [plus,Nat.cast_add,Nat.cast_one]; linarith only [paid,growth]
  have deny := maximal t member; omega

/--
---
conclusion: Lax641446.CleanSets.peel
---
The average entry probability of a nonempty exceptional set is at most its
density plus the walk parameter. Thus at least one point can be filled within
the stated entry budget.
-/
theorem peel (D : Law V) (μ γ : ℝ) (mix : InternalEdgeBound D.weight μ) (s : Finset V) (hs : s.Nonempty)
    (small : density s + μ ≤ γ) : ∃ x ∈ s, stepMass D.weight s x ≤ γ := by
  by_contra! all
  have lo := Finset.sum_lt_sum_of_nonempty hs (fun x hx => all x hx)
  simp only [Finset.sum_const,nsmul_eq_mul] at lo
  exact (not_lt_of_ge ((mix s hs).trans (mul_le_mul_of_nonneg_left small (by positivity)))) lo

end
end Lax641446Proofs.CleanSets
