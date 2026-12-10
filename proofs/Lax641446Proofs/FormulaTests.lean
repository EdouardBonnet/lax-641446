import Lax641446.FormulaTests
import Lax641446Proofs.FiniteSeedLaws
import Mathlib.Tactic

namespace Lax641446Proofs.FormulaTests
open Lax641446.FormulaTests Lax641446.PencilPresentation Lax641446.PrimitiveFamily Lax641446.MaskedParity
open Lax641446.QuadraticLines Lax641446.FormulaAddresses Lax641446.GapReduction Lax641446.MatrixQuestions
open Lax641446.MatrixVerifier Lax641446.MatrixStability Lax641446.MatrixSoundness Lax641446.BlockLayout
open scoped BigOperators Classical
noncomputable section

/--
---
conclusion: Lax641446.FormulaTests.with_seeds
---
Use the binary addresses of the actual literal occurrences and all kinds
of ordinary tests with their compiled query lists. The satisfying matrix
oracle passes these lists and all supported lines. For an unsatisfiable
formula, take the common corrected directions and use the estimate on
each concrete rejection rate to force a satisfying assignment, yielding
the required contradiction.
-/
theorem with_seeds {K : Type} [Field K] [Fintype K] [CharP K 2] (F : Formula) (μ : ℝ) (mixing : μ≤1/10^6)
    (large : 128≤Fintype.card Kˣ) (times : Nonempty (Times K)) (bit : K →+ ZMod 2) (nb : ∃ a, bit a≠0)
    (C : Pencil K (width F) μ) :
    ∃ D : BitSystem (bits C), Lax641446.FiniteSeedLaws.Input D ∧ D.mixing=μ ∧ D.B=(Fintype.card Kˣ:ℝ) ∧ D.extras=Fintype.card (Kind K) ∧
      (∀ j, (D.ordinary j).arity=22) ∧
      (Satisfiable F → ∃ f : D.questions.space → D.questions.K,
        (∀ x h, 0<D.questions.directions.weight h → Line f x h) ∧
        ∀ j e, (D.ordinary j).check e (fun i => f ((D.ordinary j).query e i))) ∧
      (¬Satisfiable F → FieldGap D tolerance) := by
  let p := position C times
  let k : Fin (width F) := ⟨0,Nat.zero_lt_succ _⟩
  let ix := Fintype.equivFin (Kind K)
  let tests := questions p C.u C.standard k (Equiv.refl _) F (address F)
  let D : BitSystem (bits C) := {
    bits_pos := Fintype.card_pos
    questions := p
    mixing := μ
    small := mixing
    walk := walk C times bit nb
    extras := Fintype.card (Kind K)
    ordinary := fun j => tests (ix.symm j)
    uniform := fun j => Lax641446.MatrixQuestions.uniform p C.u C.standard k (Equiv.refl _) F (address F) (ix.symm j) }
  have raw : Lax641446.FiniteSeedLaws.Input D := by
    refine ⟨?_,fun _ => ?_⟩
    · exact Lax641446Proofs.FiniteSeedLaws.rational_map (Lax641446Proofs.FiniteSeedLaws.rational_joint
        (Lax641446Proofs.FiniteSeedLaws.rational_uniform _ _) (Lax641446Proofs.FiniteSeedLaws.rational_joint
        (Lax641446Proofs.FiniteSeedLaws.rational_uniform _ _) (Lax641446Proofs.FiniteSeedLaws.rational_uniform _ _))) _
    · exact Lax641446Proofs.FiniteSeedLaws.rational_map (Lax641446Proofs.FiniteSeedLaws.rational_joint
        (Lax641446Proofs.FiniteSeedLaws.rational_uniform _ _) (Lax641446Proofs.FiniteSeedLaws.rational_uniform _ _)) _
  refine ⟨D,raw,rfl,rfl,rfl,fun _ => rfl,?_,?_⟩
  · intro sat
    obtain ⟨a,ah⟩ := (Lax641446.FormulaAddresses.assignment F).mp sat
    obtain ⟨f,ok⟩ := Lax641446.MatrixVerifier.complete C.u C.standard k F (address F) a ah
    refine ⟨f,fun x h good => ?_,fun j => Lax641446.MatrixQuestions.honest p C.u C.standard k (Equiv.refl _) F (address F) (ix.symm j) f ok⟩
    obtain ⟨j,c,e,rfl⟩ := Lax641446.PencilPresentation.support C times h good
    exact ok.lines x j c e
  · intro unsat
    let δ : ℝ := 1/10^6
    let τ := tolerance+2*22*δ
    have size : (128:ℝ)≤Fintype.card Kˣ := by exact_mod_cast large
    have pole : 2/(Fintype.card Kˣ:ℝ)≤2/128 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) size
    have cap : 6/(Fintype.card Kˣ:ℝ)≤6/128 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) size
    refine ⟨δ,by norm_num [δ],by norm_num [tolerance,δ],?_,?_,by norm_num [δ],?_⟩
    · change 2*δ+μ<_; dsimp [δ]; linarith
    · change δ+μ<1-4*(1/1000)-4*δ-2/(Fintype.card Kˣ:ℝ); dsimp [δ]; linarith
    · intro H f _ loss lines
      by_contra! none
      have small : Small C.u C.standard k F (address F) f τ := by
        intro t
        have q := none (ix t)
        change Lax641446.FieldQuestions.rejection p (tests (ix.symm (ix t))) f ≤ tolerance+2*22*δ at q
        rw [Equiv.symm_apply_apply] at q
        rw [show tests t = questions p C.u C.standard k (Equiv.refl _) F (address F) t from rfl,
          Lax641446.MatrixQuestions.reject] at q
        exact q
      obtain ⟨J,geo,hf,perm,rank⟩ := Lax641446.PencilPresentation.commonDirections C times bit nb H δ f loss lines
      apply unsat
      apply Lax641446.MatrixSoundness.corrected C.u C.standard k F (address F) f _ J (3*δ) μ τ geo hf perm rank (by norm_num [τ,tolerance,δ]) _ small
      dsimp [Lax641446.BankAffinity.kappa,τ,tolerance,δ]
      linarith

/--
---
conclusion: Lax641446.FormulaTests.construct
---
Use the formula-specific field and bit system constructed from the pencil
and retain its completeness and soundness properties.
-/
theorem construct {K : Type} [Field K] [Fintype K] [CharP K 2] (F : Formula) (μ : ℝ) (mixing : μ≤1/10^6)
    (large : 128≤Fintype.card Kˣ) (times : Nonempty (Times K)) (bit : K →+ ZMod 2) (nb : ∃ a, bit a≠0)
    (C : Pencil K (width F) μ) :
    ∃ D : BitSystem (bits C), D.mixing=μ ∧ D.B=(Fintype.card Kˣ:ℝ) ∧ D.extras=Fintype.card (Kind K) ∧
      (∀ j, (D.ordinary j).arity=22) ∧
      (Satisfiable F → ∃ f : D.questions.space → D.questions.K,
        (∀ x h, 0<D.questions.directions.weight h → Line f x h) ∧
        ∀ j e, (D.ordinary j).check e (fun i => f ((D.ordinary j).query e i))) ∧
      (¬Satisfiable F → FieldGap D tolerance) := by
  obtain ⟨D,_,ok⟩ := with_seeds F μ mixing large times bit nb C
  exact ⟨D,ok⟩

end
end Lax641446Proofs.FormulaTests
