import Lax641446.FormulaTests

/-!
---
title: Formula tests with a prescribed numbering of the masked questions
type: construction
---
Choose any bijection between pairs of a matrix and a nonzero mask
and the positions of the bit oracle. The field laws and rejection
bounds are independent of this numbering.
-/
namespace Lax641446.NumberedTests
open Lax641446.FormulaTests Lax641446.PencilPresentation Lax641446.PrimitiveFamily
open Lax641446.MaskedParity Lax641446.QuadraticLines Lax641446.FormulaAddresses
open Lax641446.GapReduction Lax641446.MatrixQuestions Lax641446.BlockLayout
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {μ : ℝ}
variable (F : Formula) (C : Pencil K (width F) μ) (times : Nonempty (Times K))
    (label : G C.u × Kˣ ≃ Fin (bits C))

abbrev positions : Presentation (bits C) := {position C times with label := label}

def Marginals :=
  let p := positions F C times label
  let k : Fin (width F) := ⟨0,Nat.zero_lt_succ _⟩
  ∀ t : Kind K, Lax641446.FieldQuestions.Uniform p
    (questions p C.u C.standard k (Equiv.refl _) F (address F) t)

def system (mixing : μ≤1/10^6) (bit : K →+ ZMod 2) (nb : ∃ a, bit a≠0)
    (marginals : Marginals F C times label) :
    BitSystem (bits C) :=
  let p := positions F C times label
  let k : Fin (width F) := ⟨0,Nat.zero_lt_succ _⟩
  let ix := Fintype.equivFin (Kind K)
  { bits_pos := Fintype.card_pos
    questions := p
    mixing := μ
    small := mixing
    walk := {walk C times bit nb with directions := rfl}
    extras := Fintype.card (Kind K)
    ordinary := fun j => questions p C.u C.standard k (Equiv.refl _) F (address F) (ix.symm j)
    uniform := fun j => marginals (ix.symm j) }

axiom correct (mixing : μ≤1/10^6) (large : 128≤Fintype.card Kˣ)
    (bit : K →+ ZMod 2) (nb : ∃ a, bit a≠0) :
    ∃ h : Marginals F C times label,
    let D := system F C times label mixing bit nb h
    Lax641446.FiniteSeedLaws.Input D ∧
      (Satisfiable F → ∃ f : D.questions.space → D.questions.K,
        (∀ x h, 0<D.questions.directions.weight h → Line f x h) ∧
        ∀ j e, (D.ordinary j).check e (fun i => f ((D.ordinary j).query e i))) ∧
      (¬Satisfiable F → FieldGap D tolerance)

end
end Lax641446.NumberedTests
