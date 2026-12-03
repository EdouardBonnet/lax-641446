import Lax641446.MatrixVerifier
import Lax641446.QueryLists

/-!
---
title: The formula-dependent ordinary test samplers
type: construction
---
Each non-line test of the matrix verifier uses at most 22 master queries.
Its base is uniform and independent of the bank or invariance parameters.
The public permutations give uniform individual field questions, and
evaluating the compiled list recovers exactly the tested discrepancy.
-/
namespace Lax641446.MatrixQuestions
open Lax641446.QueryLists Lax641446.MatrixVerifier Lax641446.ClauseOracle Lax641446.ClauseInterpolation
open Lax641446.BlockLayout Lax641446.RankWalk Lax641446.GapReduction Lax641446.ClauseGates
open Lax641446.MaskedParity Lax641446.FieldQuestions
open scoped BigOperators Classical
noncomputable section

abbrev BankTest := {p : Fin 3 × Bool // Required p.1 p.2}

inductive Kind (K : Type) where
  | clause (e : Equation)
  | invariance
  | additive (e : Equation) (bank : BankTest)
  | homogeneous (e : Equation) (bank : BankTest) (a : K)
  deriving DecidableEq, Fintype

variable {K : Type} [Field K] {d m : ℕ} (u : Fin m → Vec K d)
variable (std : ∀ i, ∃ j, u j=Pi.single i 1) (k : Fin d)

instance [Fintype K] : Fintype (span u) := Fintype.ofFinite _

def Parameters : Kind K → Type
  | .clause _ => Unit
  | .invariance => {V : G u // V (addr 0) (addr 0)=0}
  | .additive _ _ => AddressBlocks u × AddressBlocks u
  | .homogeneous _ _ _ => AddressBlocks u

instance [Fintype K] (t : Kind K) : Fintype (Parameters u t) := by cases t <;> dsimp [Parameters] <;> exact Fintype.ofFinite _
instance (t : Kind K) : Nonempty (Parameters u t) := by
  cases t <;> dsimp [Parameters]
  · exact ⟨()⟩
  · exact ⟨⟨0,rfl⟩⟩
  · exact ⟨0⟩
  · exact ⟨0⟩

def changeBy (f : Expr (G u) K) (t : Equiv.Perm (G u)) := (f.atPerm t).join f (·-·)

def fieldExpr (s : Name) : Expr (G u) K := changeBy u (lookup (Equiv.refl _)) (Equiv.addRight (select u std k s))

def mainExpr (F : Formula) (address : ℕ → Finset (Fin d)) (e : Equation) : Expr (G u) K :=
  let x (i : Fin 3) := (fieldExpr u std k .assignment).atPerm (permute u i)
  let bit (a : Pattern) (i : Fin 3) := (x i).map (fun z => matchValue z (a i))
  let y (a : Pattern) := fieldExpr u std k (.gate false a)
  let z (a : Pattern) := fieldExpr u std k (.gate true a)
  match e with
  | .boolean => ((x 0).join (x 0) (·*·)).join (x 0) (·-·)
  | .first a =>
    let table := Lax641446.QueryLists.literal (fun A => publicTable F address a (flatten u (addressData u A)))
    (y a).join (table.join (bit a 0) (·*·)) (·-·)
  | .second a => (z a).join ((bit a 1).join (bit a 2) (·*·)) (·-·)
  | .exclusion a => (y a).join (z a) (·*·)

def slackExpr (e : Equation) : Expr (G u) K :=
  let l (s : Fin 3) := fieldExpr u std k (.slack e s)
  let v := shear u false (offBlocks u std)
  let w := shear u true (diagonalBlocks u std (fun z => z-1))
  let g := shear u false (diagonalBlocks u std (fun z => z^2-z))
  ((changeBy u (l 0) v).join (changeBy u (changeBy u (l 1) w) v) (·+·)).join (changeBy u (l 2) g) (·+·)

def scaleBlock (a : K) (v : AddressBlocks u) : AddressBlocks u := a • v

def expression (F : Formula) (address : ℕ → Finset (Fin d)) :
    (t : Kind K) → Parameters u t → Expr (G u) K
  | .clause e,_ => (mainExpr u std k F address e).join (slackExpr u std k e) (·-·)
  | .invariance,v => changeBy u (fieldExpr u std k .assignment) (Equiv.addRight v.val)
  | .additive e ⟨⟨s,r⟩,_⟩,(v,w) =>
    changeBy u (changeBy u (fieldExpr u std k (.slack e s)) (Equiv.addRight (put u r v))) (Equiv.addRight (put u r w))
  | .homogeneous e ⟨⟨s,r⟩,_⟩ a,v =>
    (changeBy u (fieldExpr u std k (.slack e s)) (Equiv.addRight (put u r (scaleBlock u a v)))).join
      ((changeBy u (fieldExpr u std k (.slack e s)) (Equiv.addRight (put u r v))).map (fun z => a*z)) (·-·)

def errorValue (F : Formula) (address : ℕ → Finset (Fin d)) (P : G u → K) : (t : Kind K) → Parameters u t → G u → K
  | .clause e,_,A => mainValue u std k F address P e A-slackValue u std k P e A
  | .invariance,v,A => fetch u std k P .assignment (A+v.val)-fetch u std k P .assignment A
  | .additive e ⟨⟨s,r⟩,_⟩,(v,w),A => step u (step u (fetch u std k P (.slack e s)) r v) r w A
  | .homogeneous e ⟨⟨s,r⟩,_⟩ a,v,A =>
    step u (fetch u std k P (.slack e s)) r (scaleBlock u a v) A-a*step u (fetch u std k P (.slack e s)) r v A

axiom cost (F : Formula) (address : ℕ → Finset (Fin d)) (t : Kind K) (p : Parameters u t) :
    (expression u std k F address t p).arity≤22

axiom evaluates (F : Formula) (address : ℕ → Finset (Fin d)) (t : Kind K) (p : Parameters u t)
    (P : G u → K) (A : G u) : (expression u std k F address t p).run P A = errorValue u std k F address P t p A

variable {b : ℕ} (p : Presentation b) {d m : ℕ} (v : Fin m → Vec p.K d)
  (h : ∀ i, ∃ j, v j=Pi.single i 1) (i : Fin d) (e : G v ≃ p.space)
  (F : Formula) (address : ℕ → Finset (Fin d)) (t : Kind p.K)

def questions := Lax641446.QueryLists.compile p e (Lax641446.FourCalibration.uniform (Parameters v t) inferInstance)
  (expression v h i F address t) 22

axiom uniform : Uniform p (questions p v h i e F address t)

axiom reject (f : p.space → p.K) : rejection p (questions p v h i e F address t) f =
    𝔼 z : Parameters v t, 𝔼 A : G v, Lax641446.FiniteWeights.indicator
      (decide (errorValue v h i F address (f ∘ e) t z A ≠ 0))

axiom honest (f : p.space → p.K) (ok : Accepts v h i F address (f ∘ e)) :
    ∀ s, (questions p v h i e F address t).check s (fun j => f ((questions p v h i e F address t).query s j))

end
end Lax641446.MatrixQuestions
