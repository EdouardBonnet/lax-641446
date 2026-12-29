import Lax641446.UniformComparison
import Lax641446Proofs.ProgramPatterns
import Lax641446Proofs.ComparisonWriters

namespace Lax641446Proofs.UniformComparison
open MeasureTheory Lax641446.GapReduction Lax641446.ScoreKeys Lax641446.KeyWriters
open Lax641446.MatrixEncoding Lax641446.ComparisonTemplates Lax641446.TableWriters
open Lax641446.UniformComparison Lax641446.ComparisonWriters
open Lax641446Proofs.MatrixEncoding Lax641446Proofs.ArrayWriters
open Lax641446Proofs.TowerParameterWriters Lax641446Proofs.FormulaNameWriters
open Lax323828Proofs.PCPFoundation Lax323828Proofs.PCPFoundation.Complexity
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {P : Type} [Fintype P] {a : ℕ} {X : Formula → Type} {b : Formula → ℕ}

/--
---
conclusion: Lax641446.UniformComparison.sampler
---
The seed count gives both the range and the denominator, with
numerator 1 for every seed. Pair the input with a unary seed index.
Use the resulting machines for the pattern and both name lists.
The numerical measures and joint rounding depend only on the
fixed pattern, so one table suffices across formulas.
-/
theorem sampler (D : Indexed X b P a) (h : Read D) (N : Numerical P a) (R m : ℕ) :
    ∃ S : Samples a R m, ∀ F, Reads S (encodeFormula F) (scheme D N F) := by
  let Z := (F : Formula) × X F
  let code : Z → BitString := fun z => oneIndex (encodeFormula z.1,(D.index.num z.1 z.2).val)
  have src : Polytime code encodeFormula Sigma.fst :=
    realize _ _ _ _ payload_fp (fun z => payload_block _ _)
  have number : Lax641446.FiniteIndex.Reads D.index code Sigma.fst (fun z => z.2) := by
    apply Small.machine
    refine ⟨_,UnaryFn.length pop_fp,fun z => ?_⟩
    simp [code,oneIndex,encodePair,unary]
  obtain ⟨key,queries⟩ := h code Sigma.fst src (fun z => z.2) number
  obtain ⟨p,hp,pe⟩ := small key
  choose g hg ge using fun side i => small (queries side i)
  obtain ⟨n,hn,ne⟩ := small D.index.time
  let S : Samples a R m :=
    ⟨n,n,fun _ _ => 1,fun x t => p (oneIndex (x,t)),
      fun x t side i => g side i (oneIndex (x,t)),Fintype.card P,
      massAt R m (scheme D N []),machine_of_unary hn,machine_of_unary hn,
      (Small.const 1).machine,realize _ _ _ _ hp.mem_FP (fun _ => rfl),
      fun side i => realize _ _ _ _ (hg side i).mem_FP (fun _ => rfl)⟩
  refine ⟨S,fun F => ⟨ne F,?_,?_,?_,?_⟩⟩
  · exact (D.pos F).trans_eq (ne F).symm
  · intro s
    change 1/(D.index.count F:ℚ)=(1:ℕ)/(n (encodeFormula F):ℚ)
    rw [ne,Nat.cast_one]
  · intro s side i
    have e := ge side i ⟨F,(D.index.num F).symm s⟩
    simp only [code,Equiv.apply_symm_apply] at e
    exact e
  · intro s
    refine ⟨(scheme D N F).pattern s,?_,fun _ => rfl⟩
    have e := pe ⟨F,(D.index.num F).symm s⟩
    simp only [code,Equiv.apply_symm_apply] at e
    exact e

end
end Lax641446Proofs.UniformComparison
