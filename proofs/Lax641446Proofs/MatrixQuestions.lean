import Lax641446.MatrixQuestions
import Lax641446Proofs.FourCalibration
import Mathlib.Tactic

namespace Lax641446Proofs.MatrixQuestions
open Lax641446.MatrixQuestions Lax641446.QueryLists Lax641446.MatrixVerifier Lax641446.ClauseOracle Lax641446.ClauseInterpolation
open Lax641446.BlockLayout Lax641446.RankWalk Lax641446.GapReduction Lax641446.ClauseGates
open Lax641446.MaskedParity Lax641446.FieldQuestions
open scoped BigOperators Classical
noncomputable section
variable {K : Type} [Field K] {d m : ℕ} (u : Fin m → Vec K d)
variable (std : ∀ i, ∃ j, u j=Pi.single i 1) (k : Fin d)

private lemma changeValue (f : Expr (G u) K) (g : Equiv.Perm (G u)) (P : G u → K) (A : G u) :
    (changeBy u f g).run P A = f.run P (g A)-f.run P A := Lax641446.QueryLists.join_run ..

private lemma readField (s : Name) (P : G u → K) (A : G u) : (fieldExpr u std k s).run P A=fetch u std k P s A :=
  changeValue u _ _ _ _

private lemma paramEq (r : Bool) (B : AddressBlocks u) (A : G u) : addressData u (A+put u r B)=addressData u A := by
  funext i j; change A (addr i) (addr j)+0=A (addr i) (addr j); exact add_zero _

/--
---
conclusion: Lax641446.MatrixQuestions.cost
---
The main identity uses at most 6 master queries. The three slack
expressions use 4, 8, and 4. The translation and bank tests use at
most 8. These counts include every repeated oracle location.
-/
theorem cost (F : Formula) (address : ℕ → Finset (Fin d)) (t : Kind K) (p : Parameters u t) :
    (expression u std k F address t p).arity≤22 := by
  cases t with
  | clause e => cases e <;> first | exact (by decide : 22≤22) | exact (by decide : 20≤22)
  | invariance => exact (by decide : 4≤22)
  | additive e bank => rcases bank with ⟨⟨s,r⟩,_⟩; rcases p with ⟨v,w⟩; exact (by decide : 8≤22)
  | homogeneous e bank a => rcases bank with ⟨⟨s,r⟩,_⟩; exact (by decide : 8≤22)

/--
---
conclusion: Lax641446.MatrixQuestions.evaluates
---
Evaluate each selector as a difference of translations. Shearing a tag
bank leaves the source address blocks fixed, so the iterated test uses
the same two shears as the mixed difference in the intended identity.
-/
theorem evaluates (F : Formula) (address : ℕ → Finset (Fin d)) (t : Kind K) (p : Parameters u t)
    (P : G u → K) (A : G u) : (expression u std k F address t p).run P A = errorValue u std k F address P t p A := by
  have mr (e : Equation) : (mainExpr u std k F address e).run P A=mainValue u std k F address P e A := by
    cases e <;> simp only [mainExpr,mainValue,Lax641446.QueryLists.join_run]
    all_goals rfl
  have sr (e : Equation) : (slackExpr u std k e).run P A=slackValue u std k P e A := by
    simp only [slackExpr,Lax641446.QueryLists.join_run,changeValue,readField,slackValue,step,shear,Equiv.coe_fn_mk,paramEq]
  cases t with
  | clause e => simp only [expression,errorValue,Lax641446.QueryLists.join_run,mr,sr]
  | invariance => simp only [expression,errorValue,changeValue,readField]; rfl
  | additive e bank =>
    rcases bank with ⟨⟨s,r⟩,_⟩; rcases p with ⟨v,w⟩
    simp only [expression,errorValue,changeValue,readField,step]; rfl
  | homogeneous e bank a =>
    rcases bank with ⟨⟨s,r⟩,_⟩
    simp only [expression,errorValue,Lax641446.QueryLists.join_run,changeValue,readField,step]
    rfl

variable {b : ℕ} (p : Presentation b) {d m : ℕ} (v : Fin m → Vec p.K d)
  (h : ∀ i, ∃ j, v j=Pi.single i 1) (i : Fin d) (e : G v ≃ p.space)
  (F : Formula) (address : ℕ → Finset (Fin d)) (t : Kind p.K)

/--
---
conclusion: Lax641446.MatrixQuestions.uniform
---
For fixed parameters every location in every concrete list is a
permutation of the base, including the data-dependent tag shears.
-/
theorem uniform : Uniform p (questions p v h i e F address t) :=
  Lax641446.QueryLists.uniform p e _ _ 22

/--
---
conclusion: Lax641446.MatrixQuestions.reject
---
A field law fails precisely when the associated expression is nonzero.
Both the auxiliary parameters and the matrix base are uniform.
-/
theorem reject (f : p.space → p.K) : rejection p (questions p v h i e F address t) f =
    𝔼 z : Parameters v t, 𝔼 A : G v, Lax641446.FiniteWeights.indicator
      (decide (errorValue v h i F address (f ∘ e) t z A ≠ 0)) := by
  rw [questions,Lax641446.QueryLists.rejection_eq p e _ _ 22 (Lax641446.MatrixQuestions.cost v h i F address t),Lax641446Proofs.FourCalibration.mean_uniform]
  simp only [Lax641446.MatrixQuestions.evaluates]

/--
---
conclusion: Lax641446.MatrixQuestions.honest
---
The exact verifier laws give zero discrepancy for every kind and seed.
Consequently every compiled field-test list accepts the same oracle.
-/
theorem honest (f : p.space → p.K) (ok : Accepts v h i F address (f ∘ e)) :
    ∀ s, (questions p v h i e F address t).check s (fun j => f ((questions p v h i e F address t).query s j)) := by
  apply Lax641446.QueryLists.accepts p e _ _ 22 (Lax641446.MatrixQuestions.cost v h i F address t)
  intro x A
  rw [Lax641446.MatrixQuestions.evaluates]
  cases t with
  | clause eq => exact sub_eq_zero.mpr (ok.identities eq A)
  | invariance => exact sub_eq_zero.mpr (ok.invariance A x.val x.property)
  | additive eq bank =>
    rcases bank with ⟨⟨s,r⟩,hr⟩; rcases x with ⟨a,b⟩; exact ok.additive eq s r hr a b A
  | homogeneous eq bank a =>
    rcases bank with ⟨⟨s,r⟩,hr⟩; exact sub_eq_zero.mpr (ok.homogeneous eq s r hr a x A)

end
end Lax641446Proofs.MatrixQuestions
