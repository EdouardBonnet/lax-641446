import Lax641446.ClauseOracle
import Mathlib.Tactic

namespace Lax641446Proofs.ClauseOracle
open Lax641446.ClauseOracle Lax641446.ClauseInterpolation Lax641446.TagFields Lax641446.OraclePacking
open Lax641446.MinorSlack Lax641446.GapReduction Lax641446.ClauseGates
open scoped Classical BigOperators
noncomputable section
variable {I J K : Type} [Field K]

private lemma simpleProduct [DecidableEq I] (f : Mat I K → K) (hf : f ∈ simple I K) (e : I → J) :
    (fun T : Mat J K => f (T.submatrix e e)) ∈ products J K := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨s,rfl⟩ := hf
    let M : Factor J := { indices := s, row := fun i => e i, col := fun i => e i }
    let E : Factor J := { indices := Empty, row := Empty.elim, col := Empty.elim }
    have empty (T : Mat J K) : E.eval T=1 := Matrix.det_isEmpty
    apply Submodule.subset_span
    refine ⟨M,E,funext fun T => ?_⟩
    rw [empty,mul_one]; rfl
  | zero => exact Submodule.zero_mem _
  | add f g _ _ ih jh => exact Submodule.add_mem _ ih jh
  | smul c f _ ih => exact Submodule.smul_mem _ c ih

/--
---
conclusion: Lax641446.ClauseOracle.construct
---
Interpolate all the gates of the assignment, choose three tag-bank
fields separately for each discrepancy, and pack the entire indexed
family into the oracle. The selector identities hold at every base,
including when selectors other than the one being queried are nonzero.
-/
theorem construct [DecidableEq I] [Fintype I] (F : Formula) (address : ℕ → Finset I) (assignment : Finset I → Bool)
    (sat : ∀ c∈F, c.eval (fun n => assignment (address n))=true) : Nonempty (Honest I K F address assignment) := by
  obtain ⟨X,Y,Z,xmem,yzmem,xs,res⟩ := Lax641446.ClauseInterpolation.interpolateGates (K:=K) F address assignment sat
  choose l m n hl hm hn al am bm an eq using fun e => Lax641446.TagFields.realize _ (res e)
  let field : Name → Mat (Addresses I) K → K
    | .assignment => fun A => X (matrixBlock (base A) 0)
    | .gate false a => fun A => Y a (base A)
    | .gate true a => fun A => Z a (base A)
    | .slack e k => ![l e,m e,n e] k
  have mem (s : Name) : field s ∈ products (Addresses I) K := by
    cases s with
    | assignment => exact simpleProduct X xmem (fun j => Sum.inl (0,j))
    | gate b a =>
      cases b
      · exact simpleProduct (Y a) (yzmem a).1 Sum.inl
      · exact simpleProduct (Z a) (yzmem a).2 Sum.inl
    | slack e k => fin_cases k <;> first | exact hl e | exact hm e | exact hn e
  obtain ⟨P,hP,extract⟩ := Lax641446.OraclePacking.pack field mem
  exact ⟨{
    oracle := P
    field := field
    X := X
    Y := Y
    Z := Z
    access := extract
    quadratic := Lax641446.OraclePacking.lines P hP
    values := xs
    assignment_field := fun _ => rfl
    gate_fields := fun _ _ => ⟨rfl,rfl⟩
    shifts := eq
    bank_affine := fun e => ⟨al e,am e,bm e,an e⟩ }⟩

/--
---
conclusion: Lax641446.ClauseOracle.counts
---
There are 8 patterns of 3 bits. Each of the 25 discrepancies has 3
slack fields, in addition to the assignment and the 16 gates.
-/
theorem counts : Fintype.card Equation=25 ∧ Fintype.card Name=92 := by decide +kernel

end
end Lax641446Proofs.ClauseOracle
