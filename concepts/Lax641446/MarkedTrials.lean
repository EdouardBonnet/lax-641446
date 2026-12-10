import Lax641446.PresentedForcing
import Lax641446.ScoreMarking
import Lax641446.ScoreFunding

/-!
---
title: Marking the honest cell in the presented replacement experiment
type: lemma
---
The match, vertical hit and shared hit indicators read the actual tag
and the corresponding fresh or primary query program. Their one-slot
means use the specified conjunction probability. Across the independent
slots the empirical counts give the marked-cell witness bound.
-/
namespace Lax641446.MarkedTrials
open MeasureTheory Lax641446.PresentedTrials Lax641446.ScorePathMenu Lax641446.ExteriorSelection
open Lax641446.WidthThreshold Lax641446.FiniteWeights Lax641446.RoundedScores
open Lax641446.EntropyRounding Lax641446.PrimitiveFamily Lax641446.ScoreMarking
open scoped Classical
noncomputable section
variable {b k J : ℕ} {M : Tests b}

def beta (M : Tests b) (J : ℕ) (α : ℝ) := α/(2*modes M*2^J)
def tagMatch (m : Mode M) (d : Fin J → Bool) (z : Sample M k J) := decide (z.2.1=some (m,d,true))
def verticalHit (v : Vertical M) (d : Fin J → Bool) (w : Assignment b) (z : Sample M k J) :=
  tagMatch (.inl v) d z && z.2.2.1.1.eval w
def sharedHit (w : Assignment b) (z : Sample M k J) := z.2.1.isNone && z.1.1.eval w

axiom rates (D : BitSystem b) (same : M.system=system D) (w : Assignment b) (good : Perfect D w) :
    ∀ v, mean (vertical M v) (fun r => indicator (r w)) = target M v

axiom means (P : Sampler M k) (J : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (w : Assignment b) (honest : ∀ v, mean (vertical M v) (fun r => indicator (r w))=target M v) :
    let ρ := sampleLaw P J α h0 h1
    (∀ m d, (∫ z, indicator (tagMatch m d z) ∂ρ) = beta M J α) ∧
    (∀ v d, (∫ z, indicator (verticalHit v d w z) ∂ρ) = beta M J α*target M v) ∧
    (∫ z, indicator (sharedHit w z) ∂ρ) = (1-α)*M.p

abbrev Family (M : Tests b) (J : ℕ) := Mode M × (Fin J → Bool)
def event {n : ℕ} {Y : Type} (hit : Y → Bool) (a : ℝ) : Set (Fin n → Y) :=
  {x | 2*n*a < count (fun _ => hit) x}
def front {Y : Type} (n r : ℕ) (x : Fin (n+r) → Y) (i : Fin n) := x (Fin.castAdd r i)

def marked (M : Tests b) (k J n r : ℕ) (α : ℝ) (w : Assignment b) : Set (Fin (n+r) → Sample M k J) :=
  (⋃ a : Family M J, front n r ⁻¹' event (tagMatch a.1 a.2) (beta M J α)) ∪
  (⋃ a : Family M J, match a.1 with
    | .inl v => front n r ⁻¹' event (verticalHit v a.2 w) (beta M J α*target M v)
    | .inr _ => ∅) ∪ event (sharedHit w) M.p

axiom witness (P : Sampler M k) (D : BitSystem b) (same : M.system=system D) (w : Assignment b) (good : Perfect D w)
    (J n r : ℕ) (hn : 0 < n) (α least : ℝ) (h0 : 0 < α) (h1 : α ≤ 1)
    (hl : 0 < least) (hu : least ≤ 1) (floor : ∀ v, 0 < target M v → least ≤ target M v) :
    (Measure.pi (fun _ : Fin (n+r) => sampleLaw P J α h0.le h1)).real (marked M k J n r α w) ≤
      2*(modes M:ℝ)*2^J/(n*beta M J α*least)+1/((n+r:ℕ)*M.p)

open Lax641446.ScoreCells Lax641446.ScoreKeys

/-- On a formal label the hit tests read the stored answer blocks. -/
def cellMarked {l : ℕ} (M : Tests b) (k n r : ℕ) (α : ℝ)
    (x : Fin (n+r) → Sample M k (2^l)) (z : Fin (2^(l+(n+r)*(3*k)))) : Prop :=
  (∃ a : Family M (2^l), front n r x ∈ event (tagMatch a.1 a.2) (beta M (2^l) α)) ∨
  (∃ (v : Vertical M) (d : Fin (2^l) → Bool), 2*n*(beta M (2^l) α*target M v) <
    ∑ j : Fin n, let i := j.castAdd r
                 indicator (tagMatch (.inl v) d (x i) && (x i).2.2.1.1.test (answers z i 1))) ∨
    2*(n+r:ℕ)*M.p < ∑ i, indicator ((x i).2.1.isNone && (x i).1.1.test (answers z i 0))

def marks {l : ℕ} (M : Tests b) (k n r : ℕ) (α : ℝ) (old : Names b l)
    (x : Fin (n+r) → Sample M k (2^l)) : Finset (Fin (2^(l+(n+r)*(3*k)))) :=
  Finset.univ.filter fun z => (∃ w, cell (refine old (fun i => questions (x i))) w = z) ∧
    cellMarked M k n r α x z

axiom cell_event {l : ℕ} (M : Tests b) (k n r : ℕ) (α : ℝ) (old : Names b l)
    (x : Fin (n+r) → Sample M k (2^l)) (w : Assignment b) :
    cell (refine old (fun i => questions (x i))) w ∈ marks M k n r α old x ↔ x ∈ marked M k (2^l) n r α w

axiom funded {l : ℕ} (P : Sampler M k) (D : BitSystem b) (same : M.system=system D)
    (w : Assignment b) (good : Perfect D w) (old : Names b l) (U : Lax641446.ScoreFunding.Parameters)
    (S : Lax641446.ScoreFunding.StageChoice) {Λ : ℝ} (paid : U.Funded (2^l) Λ S)
    (hm : U.modes=modes M) (hp : U.p=M.p) (hu : U.least ≤ 1)
    (floor : ∀ v, 0 < target M v → U.least ≤ target M v) :
    let r := S.slots/2-S.batch
    let rate : ℝ := S.replacement
    let ρ := sampleLaw P (2^l) rate (by dsimp [rate]; exact_mod_cast paid.rate_pos.le) (le_trans paid.rate_half (by norm_num))
    U.T/(U.marked (2^l) S) * (Measure.pi (fun _ : Fin (S.batch+r) => ρ)).real
      {x | cell (refine old (fun i => questions (x i))) w ∈ marks M k S.batch r rate old x} ≤ U.budget

open Lax641446.CellSmoothing

/-- The raw comparison for the marked coordinates of any finite partition. -/
def markedRaw (ξ : ℝ) : {n : ℕ} → Finset (Fin n) → Vec n → (Vec n → ℝ) → ℝ
  | 0, _, _, _ => 0
  | _+1, A, u, F => ∑ i ∈ A, raw ξ i u F

axiom raw_bound {n : ℕ} (ξ : ℝ) (pos : 0 < ξ) (A : Finset (Fin n)) (u : Vec n) (F : Vec n → ℝ)
    (mf : Measurable F) (C : ℝ) (cap : ∀ v, |F v| ≤ C) :
    ∑ i ∈ A, |gradient ξ F u i| ≤ markedRaw ξ A u F

axiom raw_witness {l : ℕ} (M : Tests b) (k n r : ℕ) (α ξ : ℝ) (pos : 0 < ξ) (old : Names b l)
    (w : Assignment b) (μ : Measure (Fin (n+r) → Sample M k (2^l)))
    (base : (Fin (n+r) → Sample M k (2^l)) → ℝ)
    (shift : (Fin (n+r) → Sample M k (2^l)) → Vec (2^(l+(n+r)*(3*k)))) :
    (∫ x, markedRaw ξ (marks M k n r α old x) (shift x)
      (fun v => base x+v (cell (refine old (fun i => questions (x i))) w)) ∂μ) =
        μ.real (marked M k (2^l) n r α w)

end
end Lax641446.MarkedTrials
