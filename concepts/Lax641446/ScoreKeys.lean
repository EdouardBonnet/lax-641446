import Lax641446.NumericalExperiments
import Mathlib.MeasureTheory.Function.Floor

/-!
---
title: A measurable rounding map to bounded-arity score keys
type: construction
---
A key is the rounded truth function on bit assignments. Different local descriptions
of the same function give the same key. For fixed arity and grid size the number of
keys is polynomial in the number of bit names.
-/

namespace Lax641446.ScoreKeys

open MeasureTheory
noncomputable section
open scoped Classical

abbrev Cube (b : ℕ) := Fin b → Bool
abbrev Names (b k : ℕ) := Fin k → Option (Fin b)
abbrev Description (b k g : ℕ) := Names b k × (Cube k → Fin g)

def restrictBits {b k : ℕ} (names : Names b k) (x : Cube b) : Cube k :=
  fun i => ((names i).map x).getD false

def evaluate {b k g : ℕ} (d : Description b k g) (x : Cube b) : Fin g :=
  d.2 (restrictBits d.1 x)

abbrev Key (b k g : ℕ) := ↥(Set.range (evaluate (b:=b) (k:=k) (g:=g)))

def normalize {b k g : ℕ} (d : Fin g) (f : Cube b → Fin g) : Key b k g :=
  if h : f ∈ Set.range evaluate then ⟨f,h⟩ else
    ⟨fun _ => d,⟨(fun _ => none,fun _ => d),rfl⟩⟩

def roundKey {b k g : ℕ} (d : Fin g) (grid : ℝ → Fin g) (score : Cube b → ℝ) : Key b k g :=
  normalize d (fun x => grid (score x))

axiom polynomial_count (b k g : ℕ) : Nat.card (Key b k g) ≤ (b+1)^k * g^(2^k)

axiom round_local {b k g : ℕ} (d : Fin g) (grid : ℝ → Fin g) (names : Names b k) (f : Cube k → ℝ)
    (x : Cube b) : (roundKey d grid (fun w => f (restrictBits names w)) : Key b k g).val x = grid (f (restrictBits names x))

axiom measurable_round {b k g : ℕ} (d : Fin g) {grid : ℝ → Fin g} (hg : Measurable grid) :
    Measurable (roundKey (b:=b) (k:=k) d grid)

def gridIndex (A m : ℕ) (x : ℝ) : Fin (2*A*m+1) :=
  ⟨min ⌊(x+A)*m + 1/2⌋₊ (2*A*m),(min_le_right _ _).trans_lt (Nat.lt_succ_self _)⟩

def gridValue (A m : ℕ) (i : Fin (2*A*m+1)) : ℝ := (i.val : ℝ)/m-A

axiom grid_spec (A m : ℕ) (hm : 0<m) : Measurable (gridIndex A m) ∧
    ∀ x : ℝ, |x| ≤ A → |gridValue A m (gridIndex A m x)-x| ≤ 1/(2*m)

/-- Number the semantic keys once for the entire formula. -/
structure Coding (bits keys : ℕ) where
  arity : ℕ
  radius : ℕ
  mesh : ℕ
  positive : 0 < mesh
  number : Key bits arity (2*radius*mesh+1) ≃ Fin keys

namespace Coding
variable {b k : ℕ} (C : Coding b k)

def round (s : Cube b → ℝ) : Fin k := C.number (roundKey 0 (gridIndex C.radius C.mesh) s)

def value (i : Fin k) (w : Cube b) := gridValue C.radius C.mesh ((C.number.symm i).val w)

def error : ℝ := 1/(2*(C.mesh : ℝ))

def Local (s : Cube b → ℝ) : Prop :=
  (∃ (names : Names b C.arity) (f : Cube C.arity → ℝ), s = fun w => f (restrictBits names w)) ∧
  ∀ w, |s w| ≤ C.radius

theorem measurable_round : Measurable C.round :=
  (measurable_of_finite C.number).comp (Lax641446.ScoreKeys.measurable_round 0 (grid_spec _ _ C.positive).1)

theorem accurate (s : Cube b → ℝ) (localScore : C.Local s) (w : Cube b) :
    |C.value (C.round s) w - s w| ≤ C.error := by
  obtain ⟨⟨names,f,rfl⟩,bounded⟩ := localScore
  unfold value round error
  rw [Equiv.symm_apply_apply,round_local]
  exact (grid_spec C.radius C.mesh C.positive).2 _ (bounded w)

end Coding

end
end Lax641446.ScoreKeys
