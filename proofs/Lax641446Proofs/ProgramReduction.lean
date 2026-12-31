import Lax641446.ProgramReduction
import Lax641446Proofs.LineWriters
import Lax641446Proofs.ScoreWriters

namespace Lax641446Proofs.ProgramReduction
open Lax641446.LineWriters Lax641446.ScoreWriters Lax641446.FreshWriters
open Lax641446.GapReduction Lax641446.TargetWriters Lax641446.DemandWriters
open Lax641446.FormulaSchedule Lax641446.FundedHistory Lax641446.CompiledInstances
open Lax641446.PrimitiveFamily Lax641446.RoundedScores Lax641446.ProgramReduction
open Lax641446.PrimitiveWriters
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {q : ℕ} {A : Calibration q} {mix : ℝ} {E : Tests A mix}

theorem matching (O : Ordinary E) :
    ∃ (P : Draws A.common.queries) (R : Modes O → Draws A.common.queries × Draws A.common.queries)
      (E' : Tests A mix), ∀ F, Public P R (E' F) ∧ (E' F).bits=(E F).bits ∧
        ∃ e : (E' F).D.count=O.n+1, ∀ i, ((E' F).D.test i).arity=O.ar (i.cast e) := by
  let line : Draws O.L.slots := O.first ▸ O.T 0
  obtain ⟨D,hD⟩ := Lax641446.LineWriters.project O.L line
  have all (F : Formula) : Inputs D O.T (E F).D (encodeFormula F) := by
    refine ⟨?_,O.tests F⟩
    apply hD _ (E F).D.walk.bit _ (O.field F)
    obtain ⟨e,h⟩ := O.tests F
    have zero : Sampled (O.T 0) (encodeFormula F) ((E F).D.test 0) := h 0
    have changeArity {k l b : ℕ} (u : Draws k) (x : BitString)
        (T : Lax641446.OrdinaryDecoding.Test b) (eq : k=l) (read : Sampled u x T) :
        Sampled (eq ▸ u : Draws l) x T := by subst l; exact read
    exact changeArity _ _ _ O.first zero
  obtain ⟨P,R,E',h⟩ := FreshWriters.retaining D O.T O.room O.pos O.fit O.length E all
  refine ⟨P,R,E',fun F => ⟨(h F).1,(h F).2.1,?_⟩⟩
  obtain ⟨e,samplers⟩ := (h F).2.2.tests
  exact ⟨e,fun i => (samplers i).choose⟩

/--
---
conclusion: Lax641446.ProgramReduction.samplers
---
Project the parity questions from the first ordinary test. This
supplies the sole additional input to the primitive readers. Apply
the construction of the primary and replacement program laws to
every formula with the same list of algorithms.
-/
theorem samplers (O : Ordinary E) :
    ∃ (P : Draws A.common.queries) (R : Modes O → Draws A.common.queries × Draws A.common.queries)
      (E' : Tests A mix), ∀ F, Public P R (E' F) ∧ (E' F).bits=(E F).bits := by
  obtain ⟨P,R,E',h⟩ := matching O
  exact ⟨P,R,E',fun F => ⟨(h F).1,(h F).2.1⟩⟩

/--
---
conclusion: Lax641446.ProgramReduction.reduction
---
Apply the comparison reader to the constructed public programs.
The demand uses the primary reader from exactly that presentation.
The common grid and the score estimates then give the polynomial-time
output, the uniform comparison mass bound and the two cut cases at
the requested gap.
-/
theorem reduction (hq : 0<q) (O : Ordinary E) (comp : Comparisons hq O) :
    ∃ (W : ℚ) (X : Formula → Source), Writers (fun F => (X F).tables.core q) ∧
      (∀ F, (X F).comparison.average (fun _ _ => 1) ≤ (W:ℝ)) ∧
      (∀ F, Satisfiable F → Lax641446.TruthSlots.Positive (X F)) ∧
      (∀ F, ¬ Satisfiable F → Lax641446.AnalyticSoundness.Negative (X F) q) := by
  obtain ⟨P,R,E',publicRead⟩ := Lax641446.ProgramReduction.samplers O
  obtain ⟨H,V,S,pairs⟩ := comp P R E' publicRead
  have reads (F : Formula) : Reads P (encodeFormula F) (E' F).publicSeeds.primary := by
    obtain ⟨_,_,_,h,_⟩ := (publicRead F).1
    exact h
  obtain ⟨X,writer,mass,yes,no⟩ := Lax641446.ScoreWriters.assemble V ⟨P,S,reads,pairs⟩
  exact ⟨V.W,X,writer,by simpa only [Rat.cast_natCast] using mass,yes,no⟩

end
end Lax641446Proofs.ProgramReduction
