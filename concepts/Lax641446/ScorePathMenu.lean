import Lax641446.ScoreAmplitudeBounds
import Lax641446.WidthThreshold

/-!
---
title: Sampling the replacement path menu
type: construction
---
A replacement chooses a vertical path, one of two ordered paths, or
one of two amplitude paths. Its descriptor is uniform over every
labelled parent cell, and its sign is independent and fair. Fresh
path data use the prescribed predicate coupling, a half-erased
amplitude, and uniform time.
-/

namespace Lax641446.ScorePathMenu
open MeasureTheory Lax641446.ExteriorSelection Lax641446.RoundedScores Lax641446.FiniteWeights
open Lax641446.WidthThreshold Lax641446.PrefixLaws Lax641446.PrimaryScoreLaw
open scoped Classical
noncomputable section
variable {b : ℕ}

abbrev Mode (M : Tests b) := Vertical M ⊕ ((Ordered M × Bool) ⊕ Bool)
abbrev Tag (M : Tests b) (J : ℕ) := Mode M × (Fin J → Bool) × Bool
instance labelSpace (M : Tests b) (J : ℕ) : MeasurableSpace (Option (Tag M J)) := ⊤

instance labelDiscrete (M : Tests b) (J : ℕ) : DiscreteMeasurableSpace (Option (Tag M J)) := ⟨fun _ => trivial⟩

abbrev Data (b : ℕ) := (Predicate b × Predicate b) × ℝ × ℝ

def modes (M : Tests b) := Fintype.card (Vertical M)+2*Fintype.card (Ordered M)+2

def draw (M : Tests b) : Mode M → Law (Predicate b × Predicate b)
  | .inl v => mapLaw (vertical M v) fun r => (r,r)
  | .inr (.inl (j,_)) => ordered M j
  | .inr (.inr _) => mapLaw (vertical M none) fun r => (r,r)

def time : Measure ℝ := volume.restrict (Set.Ioc (0:ℝ) 1)

def dataLaw (M : Tests b) (m : Mode M) : Measure (Data b) :=
  (pmf (draw M m)).toMeasure.prod (amplitude.prod time)

def sign (d : Bool) : ℝ := if d then 1 else -1

def endpoints (M : Tests b) (m : Mode M) (σ : Bool) (x : Data b) (w : Assignment b) : ℝ × ℝ :=
  let s := sign σ
  let r₀ := indicator (x.1.1 w)
  let r₁ := indicator (x.1.2 w)
  match m with
  | .inl _ => (-s*r₀,s*r₀)
  | .inr (.inl (_,true)) => (s*r₀,s*r₁)
  | .inr (.inl (_,false)) => (-s*r₁,-s*r₀)
  | .inr (.inr true) => (-s*r₀,x.2.1*r₀)
  | .inr (.inr false) => (x.2.1*r₀,s*r₀)

def path (M : Tests b) (m : Mode M) (σ : Bool) (x : Data b) (w : Assignment b) :=
  let y := endpoints M m σ x w
  (1-x.2.2)*y.1 + x.2.2*y.2

def labels (M : Tests b) (J : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) : Law (Option (Tag M J)) where
  weight c := match c with
    | none => 1-α
    | some _ => α/Fintype.card (Tag M J)
  nonnegative c := by cases c <;> simp only <;> positivity
  total := by
    have : Nonempty (Tag M J) := ⟨.inr (.inr false),fun _ => false,false⟩
    have ne : (Fintype.card (Tag M J):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [Fintype.sum_option]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    field_simp
    ring

def payload (M : Tests b) (J : ℕ) : Option (Tag M J) → Measure (Data b)
  | none => dataLaw M (.inr (.inr false))
  | some c => dataLaw M c.1

def trial (M : Tests b) (J : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    Measure (Option (Tag M J) × Data b) :=
  ∑ c, ENNReal.ofReal ((labels M J α h0 h1).weight c) •
    (payload M J c).map (fun x => (c,x))

def update (M : Tests b) {J : ℕ} (cell : Assignment b → Fin J) (primary : Score b)
    (z : Option (Tag M J) × Data b) (w : Assignment b) : ℝ :=
  match z.1 with
  | none => primary w
  | some c => sign c.2.2 * path M c.1 (c.2.1 (cell w)) z.2 w

axiom distribution (M : Tests b) (J : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    IsProbabilityMeasure (trial M J α h0 h1) ∧
    ∀ (c : Option (Tag M J)) (A : Set (Data b)), MeasurableSet A →
      trial M J α h0 h1 ({c} ×ˢ A) =
        ENNReal.ofReal ((labels M J α h0 h1).weight c) * payload M J c A

axiom match_probability (M : Tests b) (J : ℕ) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (m : Mode M) (τ : Fin J → Bool) :
    (trial M J α h0 h1).real ({some (m,τ,true)} ×ˢ (Set.univ : Set (Data b))) =
      α/(2*modes M*2^J)

axiom oriented (M : Tests b) (m : Mode M) :
    ∀ᵐ x ∂dataLaw M m, ∀ (σ : Bool) (w : Assignment b),
      let y := endpoints M m σ x w
      |y.1| ≤ 1 ∧ |y.2| ≤ 1 ∧ 0 ≤ sign σ*(y.2-y.1) ∧ |path M m σ x w| ≤ 1

end
end Lax641446.ScorePathMenu
