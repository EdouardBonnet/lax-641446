import Lax641446.ProgramBank
import Lax641446Proofs.UniformComparison

namespace Lax641446Proofs.ProgramBank
open Lax641446.GapReduction Lax641446.ScoreKeys Lax641446.ScoreCells
open Lax641446.UniformComparison Lax641446.ProgramPatterns Lax641446.ProgramBank
open Lax641446.MatrixEncoding Lax641446.KeyWriters
open Lax641446Proofs.ArrayWriters
noncomputable section
open scoped Classical
variable {I : Type} {b : Formula → ℕ} {k a : ℕ}

theorem counts (V : Menu I b k) (i : I) : Polytime encodeFormula unary (V.n i) := by
  apply Small.machine
  exact ⟨_,MatrixEncoding.unary_of_machine (V.reader i false).count_time,
    fun F => (V.read i false F).count⟩

def code (V : Menu I b k) (i : I) : Lax641446.FiniteIndex.Code (fun F => Fin (V.n i F)) :=
  ⟨V.n i,counts V i,fun _ => Equiv.refl _⟩

/--
---
conclusion: Lax641446.ProgramBank.build
---
Number the different mode seeds by the dependent product rule.
The copies are a fixed tuple. Each position either reads one
endpoint of the specified draw or is padding. Applying the pattern
reader to these same programs supplies the numerical index.
-/
theorem build [Fintype I] (V : Menu I b k) (J : Type) [Fintype J]
    (fit : Fintype.card (Slots J I × Fin k)≤a) :
    ∃ C, Read (experiment V J fit C) := by
  obtain ⟨B,block⟩ := Lax641446.ProductIndex.build I (fun i F => Fin (V.n i F)) (code V)
  obtain ⟨h,all⟩ := Lax641446.FiniteIndex.many J B
  refine ⟨Lax641446.FiniteIndex.tuple (I:=J) B h,?_⟩
  intro α c F src z hz
  have copy := (all c F src z).mp hz
  have input : Along c id (fun x => encodeFormula (F x)) := SpanIndex.along src
  have read (p : Slots J I) :
      Reads c (fun x => b (F x)) (fun x => programs V J (F x) (z x) p) := by
    obtain ⟨j,i,side⟩ := p
    have num := (block c F src (fun x => z x j)).mp (copy j) i
    exact ProgramPatterns.call (V.reader i side)
      (fun x t => V.draw i (F x) t side) (fun x => V.read i side (F x))
      input (fun x => z x j i) (small num)
  refine ⟨Lax641446.ProgramPatterns.machine c _ (fun x => programs V J (F x) (z x)) read,?_⟩
  intro side i
  change Polytime c unary (fun x => name (names (programs V J (F x) (z x)) fit i))
  by_cases lt : i.val<Fintype.card (Slots J I × Fin k)
  · let r := (Fintype.equivFin (Slots J I × Fin k)).symm ⟨i.val,lt⟩
    simp only [names,dif_pos lt]
    exact (read r.1).1 r.2
  · simp only [names,dif_neg lt]
    apply Small.machine
    apply FiniteIndex.change (Small.const 0)
    intro x
    rw [name,←finSuccEquiv_zero,Equiv.symm_apply_apply]
    rfl

/--
---
conclusion: Lax641446.ProgramBank.rows
---
Each query has a fixed slot in the combined list. Reading that
slot gives the same answer as the original program, including
when the name is absent.
-/
theorem rows {L : Type} [Fintype L] {d : ℕ} (v : L → Program d k)
    (fit : Fintype.card (L × Fin k)≤a) (w : Cube d) (p : L) (i : Fin k) :
    restrictBits (names v fit) w ((Fintype.equivFin _ (p,i)).castLE fit) =
      restrictBits (v p).names w i := by
  simp only [restrictBits,names,Fin.val_castLE,dif_pos (Fin.isLt _),Fin.eta,Equiv.symm_apply_apply]

end
end Lax641446Proofs.ProgramBank
